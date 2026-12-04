"""Rebuild the closed FPL counterexample with only the native rules in its proof."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
SOUND = HERE.parents[1]
FRESH = SOUND.parent
ARCHIVE = Path(os.environ.get("FROZENSTORAGE", Path.home() / "dev/umich/research/FROZENSTORAGE")) / "fresh-param-steps1-7"
COMMON = {
    "F_Hyp", "F_Conv", "F_ImpI", "F_ImpE", "F_AllVI", "F_AllVE", "F_AllLE", "F_AllTVE",
    "F_Refl", "F_Subst", "F_BetaU", "F_BetaLam", "F_BetaTV", "F_CongApp",
    "F_CongTAppV", "F_BetaOSum", "F_IdExtV",
}


def subset(original, keep):
    start = original.index("| F_Hyp")
    end = original.index('where "Γ', start)
    fragments = re.split(r"(?m)^\| (F_\w+)\b", original[start:end])
    rules = dict(zip(fragments[1::2], fragments[2::2]))
    assert keep <= rules.keys()
    return original[:start] + "".join("| " + n + r for n, r in rules.items() if n in keep) + original[end:]


def helpers(original):
    # All equality reasoning is by the original proofs using typed Leibniz.
    prefix = original[:original.index("Lemma feq_cong")]
    prefix = re.sub(r"(?m)^  - apply F_AdmImp.*\n", "", prefix)
    start = original.index("Lemma F_IffE2 ")
    end = original.index("Qed.", start) + 4
    return prefix + original[start:end] + "\n" + original[original.index("Lemma F_NfE "):]


def build(root, mode):
    env = os.environ.copy()
    if not shutil.which("rocq"):
        env["PATH"] = str(Path.home() / ".opam/rocq-9.1/bin") + os.pathsep + env["PATH"]
    fresh = root / "Revive/FreshParam"
    gen = root / "Revive/gen"
    (fresh / "gen").mkdir(parents=True)
    gen.mkdir(parents=True)
    for n in ("core.v", "unscoped.v"):
        shutil.copyfile(FRESH.parent / "gen" / n, gen / n)
    for n in ("Syntax", "Typing", "OpSem", "Safety", "Derived", "CtxEquiv", "OblTests", "PLLogic"):
        shutil.copyfile(FRESH / (n + ".v"), fresh / (n + ".v"))
    for n in ("FP.sig", "PLRules.v"):
        shutil.copyfile(ARCHIVE / n, fresh / n)
    if mode == "verbatim":
        for n in ("FPLLogic.v", "FPLRules.v"):
            shutil.copyfile(ARCHIVE / n, fresh / n)
    else:
        rules = COMMON
        if mode == "hypotheses":
            rules = COMMON - {"F_IdExtV"}
        if mode == "restricted":
            rules = COMMON | {"F_NewDrop", "F_XiNew"}
        print(f"{mode}: retaining {len(rules)} native rules: " + ", ".join(sorted(rules)), flush=True)
        (fresh / "FPLLogic.v").write_text(subset((ARCHIVE / "FPLLogic.v").read_text(), rules))
        (fresh / "FPLRules.v").write_text(helpers((ARCHIVE / "FPLRules.v").read_text()))
    # Take just the terms and derived beta/transitivity tactic from the earlier
    # experiment. The old conditional counterexample is never a dependency.
    case = (SOUND / "Names/CasePayload.v.in").read_text()
    (fresh / "CasePayload.v").write_text(case[:case.index("Lemma call_result ")])
    shutil.copyfile(HERE / "ReaderRule.v.in", fresh / "ReaderRule.v")
    shutil.copyfile(HERE.parent / "Relations/GeneratorRule.v.in", fresh / "GeneratorRule.v")
    if mode == "hypotheses":
        names = ["Assumptions"]
        shutil.copyfile(HERE.parent / "Assumptions.v.in", fresh / "Assumptions.v")
    else:
        allocation = (HERE.parent / "Relations/Allocation.v.in").read_text()
        if mode == "no-allocation-laws":
            allocation = allocation[:allocation.index("Lemma allocation_returns ")]
        (fresh / "Allocation.v").write_text(allocation)
        names = ["OperationalGap"]
        if mode != "no-allocation-laws":
            names.append("GroundContradiction")
        for n in ["KeyCollapse", *names]:
            shutil.copyfile(HERE / (n + ".v.in"), fresh / (n + ".v"))
    autosubst = env.get("AUTOSUBST", str(Path.home() / ".local/bin/autosubst"))
    subprocess.run([autosubst, "FP.sig", "-o", "gen/FP_syntax.v", "-s", "ucoq", "-v", "ge813",
                    "-f", "-no-static"], cwd=fresh, env=env, check=True)
    generated = fresh / "gen/FP_syntax.v"
    body = generated.read_text().replace("Require Import core unscoped.",
                                         "Require Import Revive.gen.core Revive.gen.unscoped.")
    generated.write_text(re.sub(r"(?m)^Arguments.*$", lambda m: re.sub(r"%([a-zA-Z])", r"%_\1", m[0]), body))
    sources = sorted(str(p.relative_to(root)) for p in root.rglob("*.v"))

    def run(*cmd):
        subprocess.run(cmd, cwd=root, env=env, check=True)

    run("rocq", "makefile", "-Q", "Revive", "Revive", "-arg", "-w", "-arg", "-notation-overridden",
        *sources, "-o", "Makefile")
    run("make", "-s", "-j" + env.get("JOBS", "4"), *("Revive/FreshParam/" + n + ".vo" for n in names))
    run("rocq", "check", "-silent", "-o", "-Q", "Revive", "Revive", *("Revive.FreshParam." + n for n in names))
    print(f"Kernel verified {mode}: " + ", ".join(names), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    options = ["hypotheses", "no-allocation-laws", "restricted", "verbatim"]
    parser.add_argument("--mode", choices=["all", *options], default="all")
    args = parser.parse_args()
    modes = options if args.mode == "all" else [args.mode]
    for mode in modes:
        with tempfile.TemporaryDirectory(prefix="fpl-repaired-" + mode + "-") as tmp:
            build(Path(tmp), mode)
