#!/usr/bin/env python3
"""Reconstruct the archive in a private directory, replace its target calculus, and build."""
from pathlib import Path
import argparse, os, re, shutil, subprocess, sys, tempfile
sys.dont_write_bytecode = True
from source_bridge import make_source_bridge, replay_proofs

here = Path(__file__).resolve().parent
codex = here.parent.parent
audit = codex / 'ScratchAudit'
revive = codex.parent.parent

def put(src, dst):
    shutil.copy2(src, dst)

def build(build_dir, erasure=False, kernel_check=False, payload=False):
    r = build_dir / 'Revive'
    p = r / 'FreshParam'
    (r/'gen').mkdir(parents=True)
    (p/'gen').mkdir(parents=True)
    for n in ['core','unscoped']:
        put(revive/'gen'/f'{n}.v',r/'gen')
    for n in ['Syntax','Typing','OpSem','Safety','Derived','CtxEquiv','OblTests','Translate']:
        put(revive/'FreshParam'/f'{n}.v',p)
    root = Path(os.getenv('FROZENSTORAGE', Path.home()/'dev/umich/research/FROZENSTORAGE'))
    old = root/'fresh-param-steps1-7'
    binary = root/'fresh-param-binary'
    for n in ['PLLogic','PLRules','FPLLogic','FPLRules','TrSubst']:
        put(binary/f'{n}.v',p)
    for f in [*binary.glob('H*.v'), *old.glob('Obl*.v')]:
        put(f,p)
    put(old/'FP.sig',p)
    put(here/'Eliminator.v',p/'Probe.v')
    env = os.environ.copy()
    if not shutil.which('rocq'):
        env['PATH'] = str(Path.home()/'.opam/rocq-9.1/bin')+':'+env['PATH']
    def run(cmd,cwd=build_dir):
        subprocess.run(cmd,cwd=cwd,env=env,check=True)
    run([os.getenv('AUTOSUBST',str(Path.home()/'.local/bin/autosubst')),'FP.sig','-o','gen/FP_syntax.v','-s','ucoq','-v','ge813','-f','-no-static'],p)
    syntax = p/'gen/FP_syntax.v'
    lines = syntax.read_text().replace('Require Import core unscoped.', 'Require Import Revive.gen.core Revive.gen.unscoped.').splitlines(True)
    syntax.write_text(''.join(re.sub(r'%([a-zA-Z])',r'%_\1',l) if l.startswith('Arguments') else l for l in lines))
    for patch in ['restricted','strict']:
        run(['patch','--silent','-p1','-i',str(audit/f'{patch}.patch')],p)
    target = p/'FPLLogic.v'
    cal = target.read_text().replace('Definition linear_probes := false.', 'Definition linear_probes := true.\n'+(here/'Action.v.in').read_text())
    start = cal.index('| F_Adm2Comp')
    end = cal.index('| F_Adm2Swap')
    cal = cal[:start]+(here/'PullRules.v.in').read_text()+cal[end:]
    start = cal.index('(* allocation: a case')
    end = cal.index('(* pairs are injective *)',start)
    cal = cal[:start]+cal[end:]
    # The binary translation needs only syntactic utilities from the unary
    # archive. Remove its import of the unary fundamental theorem entirely.
    rel = p/'HRel.v'
    rel.write_text(rel.read_text().replace('Require Export OblTerm.', 'Require Export OblTSubst.'))
    conversions = p/'OblTSubst.v'
    conversions.write_text(conversions.read_text().replace('Require Export OblCond.', 'Require Export OblResp.'))
    helpers = p/'FPLRules.v'
    helpers.write_text(helpers.read_text().replace('  - apply F_AdmImp, IHfderiv. apply incl_cons; [left; reflexivity | apply incl_tl, Hi].\n',''))
    cal += '\n'+(here/'PullDerived.v.in').read_text()
    if erasure:
        put(here/'TypeIrrelevance.v',p)
        cal=cal.replace('Inductive fderiv :','From Revive.FreshParam Require Import TypeIrrelevance.\nInductive fderiv :')
        cal=cal.replace('| F_AdmEq Γ', "| F_Annotation Γ Δ Φ B M N :\n    Γ ⊢Fc M:B -> Γ ⊢Fc N:B -> alikeC M N ->\n    Γ ⨾ Δ ⨾ Φ ⊩F PEqC B M N\n| F_AdmEq Γ")
    if payload:
        cal=cal.replace('Inductive fderiv :','From Revive.FreshParam Require Import PayloadSyntax.\nInductive fderiv :')
        cal=cal.replace('| F_AdmEq Γ',"""| F_FreshPayload Γ Δ Φ f B A C v w :
    Γ ⊢Fc f:PayloadSyntax.consumer B -> Γ ⊢Fv v:A -> Γ ⊢Fv w:C ->
    Γ ⨾ Δ ⨾ Φ ⊩F PEqC B (PayloadSyntax.consume f A v) (PayloadSyntax.consume f C w)
| F_AdmEq Γ""")
    target.write_text(cal)
    for name in ['GoodImport', 'PolymorphicBoundary', 'WrapperActions', 'SimpleEquality', 'InputTypes', 'Positive', 'OpenLogical', 'CodeModel', 'MarkerSub', 'MarkerTyping', 'MarkerLifts', 'MarkerActions', 'MarkerRules']:
        put(here/f'{name}.v.in',p/f'{name}.v')
    if erasure:
        # This judgement has the additional native annotation rule. The
        # marker independence result belongs to the original target only.
        (p/'MarkerRules.v').unlink()
        put(here/'ErasedInterfaces.v.in',p/'ErasedInterfaces.v')
        put(here/'KeyedInputs.v.in',p/'InputTypes.v')
        put(here/'PayloadSyntax.v',p)
        text=(here/'DeepPayload.v.in').read_text()
        if payload:
            text+='\n'+(here/'PayloadExtension.v.in').read_text()
        (p/'DeepPayload.v').write_text(text)
        simple=p/'SimpleEquality.v'
        law=(here/'ErasedCollapse.v.in').read_text()
        text=simple.read_text().replace('Inductive simpleV :',law+'\nInductive simpleV :')
        text=text.replace('| simple_obs : simpleC TObs', '| simple_phantom B : simpleC B -> simpleC (unused_universal B)\n| simple_obs : simpleC TObs')
        text=text.replace(' - intros T _ IH. exact IH.', ' - intros T _ IH. exact IH.\n - intros B _ HB. apply collapse_unused_universal,HB.')
        simple.write_text(text)

    raw = (revive/'FreshParam/PLLogic.v').read_text()
    old_pl = (p/'PLLogic.v').read_text()
    (p/'TypedSource.v').write_text(make_source_bridge(raw,old_pl)+replay_proofs(raw,(here/'TypedSource.v.in').read_text()))
    sources = [str(f.relative_to(build_dir)) for f in sorted(r.rglob('*.v'))]
    run(['rocq','makefile','-Q','Revive','Revive','-arg','-w','-arg','-notation-overridden',*sources,'-o','Makefile'])
    endpoints=['HMain','GoodImport','TypedSource','OpenLogical']
    endpoints+=['ErasedInterfaces','DeepPayload'] if erasure else ['MarkerRules']
    run(['make','-s','-j'+os.getenv('JOBS','2'),*[f'Revive/FreshParam/{n}.vo' for n in endpoints]])
    if kernel_check:
        run(['rocq','check','-silent','-o','-Q','Revive','Revive',
             *[f'Revive.FreshParam.{n}' for n in endpoints]])

if __name__=='__main__':
    arg=argparse.ArgumentParser()
    arg.add_argument('--build-dir',type=Path)
    arg.add_argument('--erasure', action='store_true', help='build the target with the typed annotation-irrelevance rule')
    arg.add_argument('--kernel-check',action='store_true',help='check the endpoint proof objects and their dependencies')
    arg.add_argument('--payload',action='store_true',help='also register the separately proved native payload law (implies --erasure)')
    args=arg.parse_args()
    if args.build_dir:
        args.build_dir.mkdir(parents=True,exist_ok=True)
        build(args.build_dir.resolve(), args.erasure or args.payload, args.kernel_check, args.payload)
    else:
        with tempfile.TemporaryDirectory(prefix='codexv2-target-') as tmp:
            build(Path(tmp), args.erasure or args.payload, args.kernel_check, args.payload)
