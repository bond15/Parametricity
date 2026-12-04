"""Recheck the Case payload implication with just the native rules it uses."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
FRESH = HERE.parents[1]
ARCHIVE = Path(os.environ.get("FROZENSTORAGE", Path.home() / "dev/umich/research/FROZENSTORAGE")) / "fresh-param-steps1-7"
RULES = {
    "F_Hyp", "F_Conv", "F_ImpI", "F_ImpE", "F_AllVI", "F_AllVE", "F_AllLI",
    "F_AllLE", "F_AllTVI", "F_AllTVE", "F_IndB",
    "F_Refl", "F_Subst", "F_BetaU", "F_BetaLam", "F_BetaTV", "F_CongApp",
    "F_CongTAppV", "F_BetaOSum", "F_NewDrop", "F_XiNew", "F_IdExtV", "F_IdExtC",
}


def restricted_logic(source):
    start = source.index("| F_Hyp")
    end = source.index('where "Γ', start)
    parts = re.split(r"(?m)^\| (F_\w+)\b", source[start:end])
    by_name = dict(zip(parts[1::2], parts[2::2]))
    assert RULES <= by_name.keys()
    return source[:start] + "".join("| " + name + rule for name, rule in by_name.items()
                                     if name in RULES) + source[end:]


def restricted_lemmas(source):
    # Retain the archive's proofs of equality, reverse implication from
    # iff, normalization, and the decidable formation and typing rules.
    first = source[:source.index("Lemma feq_cong")]
    first = re.sub(r"(?m)^  - apply F_AdmImp.*\n", "", first)
    lemmas = []
    for name in ("F_FalseE", "F_AndE1", "F_OrI1", "F_OrI2", "F_ExVE", "F_IffE2"):
        start = source.index("Lemma " + name + " ")
        lemmas.append(source[start:source.index("Qed.", start) + 4])
    return first + "\n".join(lemmas) + "\n" + source[source.index("Lemma F_NfE"):]


def build(tree):
    fp = tree / "Revive/FreshParam"
    core = tree / "Revive/gen"
    (fp / "gen").mkdir(parents=True)
    core.mkdir(parents=True)
    for name in ("core.v", "unscoped.v"):
        shutil.copyfile(FRESH.parent / "gen" / name, core / name)
    for name in ("Syntax", "Typing", "OpSem", "Safety", "Derived", "CtxEquiv", "OblTests", "PLLogic"):
        shutil.copyfile(FRESH / (name + ".v"), fp / (name + ".v"))
    for name in ("FP.sig", "PLRules.v"):
        shutil.copyfile(ARCHIVE / name, fp / name)
    (fp / "FPLLogic.v").write_text(restricted_logic((ARCHIVE / "FPLLogic.v").read_text()))
    (fp / "FPLRules.v").write_text(restricted_lemmas((ARCHIVE / "FPLRules.v").read_text()))
    shutil.copyfile(HERE / "CasePayload.v.in", fp / "CasePayload.v")
    shutil.copyfile(HERE / "ObservationClosure.v", fp / "ObservationClosure.v")
    shutil.copyfile(HERE / "Apart.v", fp / "Apart.v")
    subprocess.run([sys.executable, "-B", str(HERE.parent / "native_instance.py"), str(fp / "PrintedNative.v")],
                   check=True)
    env = os.environ.copy()
    if shutil.which("rocq") is None:
        env["PATH"] = str(Path.home() / ".opam/rocq-9.1/bin") + os.pathsep + env["PATH"]
    autosubst = env.get("AUTOSUBST", str(Path.home() / ".local/bin/autosubst"))
    subprocess.run([autosubst, "FP.sig", "-o", "gen/FP_syntax.v", "-s", "ucoq", "-v", "ge813",
                    "-f", "-no-static"], cwd=fp, env=env, check=True)
    signature = fp / "gen/FP_syntax.v"
    generated = signature.read_text().replace("Require Import core unscoped.",
                                               "Require Import Revive.gen.core Revive.gen.unscoped.")
    signature.write_text(re.sub(r"(?m)^Arguments.*$", lambda m: re.sub(r"%([a-zA-Z])", r"%_\1", m[0]), generated))
    sources = sorted(str(p.relative_to(tree)) for p in tree.rglob("*.v"))
    subprocess.run(["rocq", "makefile", "-Q", "Revive", "Revive", "-arg", "-w", "-arg",
                    "-notation-overridden", *sources, "-o", "Makefile"], cwd=tree, env=env, check=True)
    names = ("Apart", "CasePayload", "ObservationClosure", "PrintedNative")
    targets = ["Revive/FreshParam/" + name + ".vo" for name in names]
    subprocess.run(["make", "-s", "-j" + env.get("JOBS", "2"), *targets],
                   cwd=tree, env=env, check=True)
    subprocess.run(["rocq", "check", "-silent", "-o", "-Q", "Revive", "Revive",
                    *["Revive.FreshParam." + name for name in names]],
                   cwd=tree, env=env, check=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="fpl-case-payload-") as directory:
        build(Path(directory))
