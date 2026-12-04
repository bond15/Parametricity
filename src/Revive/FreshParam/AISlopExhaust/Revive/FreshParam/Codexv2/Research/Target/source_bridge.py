"""Derive a typed presentation verbatim from the current PL rule declarations."""
import re

def make_source_bridge(current, old):
    marker = 'Reserved Notation "Γ ⨾ Δ ⨾ Φ ⊩ φ"'
    pre, rules = current.split(marker)
    if pre != old.split(marker)[0]:
        raise ValueError("Formation or formula syntax differs; re-audit the import.")
    raw = marker+rules
    # Raw and checked presentations live in separate modules. All formations,
    # conversions, and parametricity formulas are the common definitions.
    checked = raw.replace('⊩','⊩ₜ').replace('Inductive deriv :','Inductive formed :').replace('(deriv Γ Δ Φ φ)', '(formed Γ Δ Φ φ)').replace('| D_', '| F_')
    pieces = re.split(r'(?m)(?=^\| F_)',checked)
    judgement = 'Γ ⨾ Δ ⨾ Φ ⊩ₜ '
    for i in range(1,len(pieces)):
        rule, sep, suffix = pieces[i].partition('\nwhere ')
        at = rule.rindex(judgement)
        tail = rule[at+len(judgement):]
        q = tail.splitlines()[0]
        if '->' in q: raise ValueError('Unexpected final premise in '+q)
        evidence = 'Forall (fun A=>plV A=true) Γ -> ltyped Γ Δ ('+q+') LProp ->\n    '
        pieces[i] = rule[:at]+evidence+rule[at:]+sep+suffix
    checked=''.join(pieces)
    return '''From Stdlib Require Import List Bool.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLLogic Safety.
Import ListNotations.
Open Scope prop_scope.
Module Raw.
'''+raw+'\nEnd Raw.\n'+checked

def replay_proofs(rules,proofs):
    names = re.findall(r'(?m)^\| (D_\w+) ', rules)
    def script(module,tactic):
        return 'induction 1.\n'+'\n'.join(' - '+tactic.format(module+'.'+n) for n in names)
    return (proofs
        .replace('(* replay raw *)',script('Raw','eapply {};eassumption.'))
        .replace('(* replay typed *)',script('PLLogic','first [solve [eapply {0};eassumption] | recover_types;eapply {0};eauto using value_pl,comp_pl].').replace('eapply PLLogic.D_Subst;', 'eapply (PLLogic.D_Subst Γ Δ Φ A V W φ);')))
