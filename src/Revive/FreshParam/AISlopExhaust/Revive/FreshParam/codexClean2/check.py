#!/usr/bin/env python3
"""Rebuild the selected Rocq modules from source and run the standalone kernel checker."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
SRC = HERE.parents[2]


def check(build, targets, jobs):
    # Resolve using the same load path as compilation. Only source files
    # enter the temporary build, including for dependencies in the parent.
    flags = ["-Q", "Revive", "Revive"]
    sources = set()
    pending = set(targets)
    while pending:
        deps = subprocess.check_output(
            ["rocq", "dep", *flags, *sorted(pending)], cwd=SRC, text=True
        )
        sources.update(pending)
        pending = {
            Path(dep).with_suffix(".v")
            for line in deps.splitlines()
            for dep in line.partition(":")[2].split()
            if dep.startswith("Revive/") and dep.endswith(".vo")
        } - sources

    for rel in sources:
        dest = build / rel
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(SRC / rel, dest)

    def run(*args):
        subprocess.run(args, cwd=build, check=True)

    print(f"Rebuilding {len(sources)} source files with {jobs} parallel jobs.", flush=True)
    run("rocq", "makefile", *flags, "-arg", "-w", "-arg", "-notation-overridden,-rewrite-rw",
        *sorted(sources), "-o", "Makefile")
    run("make", "-s", f"-j{jobs}", *(p.with_suffix(".vo") for p in targets))
    run("rocq", "check", "-silent", "-o", *flags,
        *(".".join(p.with_suffix("").parts) for p in targets))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("modules", nargs="*", help="module paths within codexClean2")
    parser.add_argument("-j", type=int, default=4, help="parallel compilation jobs")
    args = parser.parse_args()
    if args.j < 1:
        parser.error("-j must be positive")
    if not shutil.which("rocq"):
        os.environ["PATH"] = str(Path.home() / ".opam/rocq-9.1/bin") + os.pathsep + os.environ["PATH"]
    if not shutil.which("rocq"):
        parser.error("rocq is required on PATH (the project uses the rocq-9.1 opam switch)")
    targets = ([(HERE / name).with_suffix(".v").resolve() for name in args.modules]
               if args.modules else sorted(HERE.rglob("*.v")))
    if not all(p.is_file() and p.is_relative_to(HERE) for p in targets):
        parser.error("specify .v modules inside codexClean2")
    with tempfile.TemporaryDirectory(prefix="codexClean2-") as temp:
        check(Path(temp), [p.relative_to(SRC) for p in targets], args.j)


if __name__ == "__main__":
    main()
