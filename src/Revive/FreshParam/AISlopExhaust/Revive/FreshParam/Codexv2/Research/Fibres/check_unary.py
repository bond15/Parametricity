"""Rebuild the exact unary archive, and kernel-check its false ground equality."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
FRESH = HERE.parents[2]
ARCHIVE = Path(os.environ.get("FROZENSTORAGE", Path.home() / "dev/umich/research/FROZENSTORAGE")) / "fresh-param-steps1-7"


def check(destination):
    fp = destination / "Revive/FreshParam"
    core = destination / "Revive/gen"
    (fp / "gen").mkdir(parents=True)
    core.mkdir(parents=True)
    for name in ("core", "unscoped"):
        shutil.copyfile(FRESH.parent / "gen" / (name + ".v"), core / (name + ".v"))
    # The archive supplies the native layer and the PL derived rules.
    # FPLLogic.v, FPLRules.v, PLRules.v, and the current PLLogic.v are copied verbatim.
    for name in ("FP.sig", "FPLLogic.v", "FPLRules.v", "PLRules.v"):
        shutil.copyfile(ARCHIVE / name, fp / name)
    for name in ("Syntax", "Typing", "OpSem", "Safety", "Derived", "CtxEquiv", "OblTests", "PLLogic"):
        shutil.copyfile(FRESH / (name + ".v"), fp / (name + ".v"))
    shutil.copyfile(HERE / "UnaryArchive.v.in", fp / "UnaryArchive.v")
    env = os.environ.copy()
    if shutil.which("rocq") is None:
        env["PATH"] = str(Path.home() / ".opam/rocq-9.1/bin") + os.pathsep + env["PATH"]
    autosubst = env.get("AUTOSUBST", str(Path.home() / ".local/bin/autosubst"))
    subprocess.run([autosubst, "FP.sig", "-o", "gen/FP_syntax.v", "-s", "ucoq", "-v", "ge813",
                    "-f", "-no-static"], cwd=fp, env=env, check=True)
    generated = fp / "gen/FP_syntax.v"
    content = generated.read_text().replace("Require Import core unscoped.",
                                            "Require Import Revive.gen.core Revive.gen.unscoped.")
    generated.write_text(re.sub(r"(?m)^Arguments.*$", lambda m: re.sub(r"%([a-zA-Z])", r"%_\1", m[0]), content))
    print("Unary FPLLogic.v SHA256", hashlib.sha256((fp / "FPLLogic.v").read_bytes()).hexdigest(), flush=True)
    sources = sorted(str(p.relative_to(destination)) for p in destination.rglob("*.v"))
    for command in (["rocq", "makefile", "-Q", "Revive", "Revive", "-arg", "-w", "-arg",
                     "-notation-overridden", *sources, "-o", "Makefile"],
                    ["make", "-s", "-j" + env.get("JOBS", "2"), "Revive/FreshParam/UnaryArchive.vo"],
                    ["rocq", "check", "-silent", "-o", "-Q", "Revive", "Revive", "Revive.FreshParam.UnaryArchive"]):
        subprocess.run(command, cwd=destination, env=env, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build-dir", type=Path, help="use an empty directory and retain the checked sources and objects")
    args = parser.parse_args()
    if args.build_dir is not None:
        target = args.build_dir.resolve()
        target.mkdir(parents=True, exist_ok=True)
        if any(target.iterdir()):
            parser.error("--build-dir must be empty")
        check(target)
    else:
        with tempfile.TemporaryDirectory(prefix="fresh-unary-") as target:
            check(Path(target))
