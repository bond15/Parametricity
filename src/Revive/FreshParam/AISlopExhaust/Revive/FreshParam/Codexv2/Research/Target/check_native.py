#!/usr/bin/env python3
"""Build the native lemmas from copied sources, without writing to dependencies."""
from pathlib import Path
import os, shutil, subprocess, tempfile

here=Path(__file__).resolve().parent
codex=here.parent.parent
fresh=codex.parent
environment=os.environ.copy()
if not shutil.which('rocq'):
    environment['PATH']=str(Path.home()/'.opam/rocq-9.1/bin')+':'+environment['PATH']
with tempfile.TemporaryDirectory(prefix='codexv2-admissibility-') as tmp:
    tmp=Path(tmp)
    rev=tmp/'Revive'
    native=rev/'FreshParam'
    target=native/'Codexv2/Research/Target'
    target.mkdir(parents=True)
    def copy(src,dest):
        dest.parent.mkdir(parents=True,exist_ok=True)
        shutil.copy2(src,dest)
    for name in ['core','unscoped']:
        copy(fresh.parent/'gen'/f'{name}.v',rev/'gen'/f'{name}.v')
    for f in [*fresh.glob('*.v'),*fresh.joinpath('gen').glob('*.v')]:
        copy(f,native/f.relative_to(fresh))
    for f in codex.rglob('*.v'):
        if f.relative_to(codex).parts[0]!='Research':
            copy(f,native/'Codex'/f.relative_to(codex))
    for f in here.glob('*.v'):
        copy(f,target/f.name)
    source_files=[str(f.relative_to(tmp)) for f in sorted(rev.rglob('*.v'))]
    subprocess.run(['rocq','makefile','-Q','Revive','Revive','-arg','-w','-arg','-notation-overridden',*source_files,'-o','Makefile'],cwd=tmp,env=environment,check=True)
    targets=[str(f.relative_to(tmp).with_suffix('.vo')) for f in sorted(target.glob('*.v'))]
    subprocess.run(['make','-s','-j'+os.getenv('JOBS','3'),*targets],cwd=tmp,env=environment,check=True)
