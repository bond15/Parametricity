#!/usr/bin/env python3
"""Rebuild the world semantics and its counterexamples in a temporary directory."""
import argparse
import os
from pathlib import Path
from shutil import copy2, which
import subprocess
import tempfile


parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--kernel-check", action="store_true")
args = parser.parse_args()
worlds = Path(__file__).resolve().parent
revive = worlds.parents[3]
environment = os.environ.copy()
if not which("rocq"):
    environment["PATH"] = str(Path.home() / ".opam/rocq-9.1/bin") + ":" + environment["PATH"]

with tempfile.TemporaryDirectory(prefix="fresh-param-worlds-") as temporary:
    build = Path(temporary)
    fresh = revive / "FreshParam"
    sources = [
        revive / "gen/core.v",
        revive / "gen/unscoped.v",
        *fresh.glob("*.v"),
        *(fresh / "gen").glob("*.v"),
        *(fresh / "Codex").rglob("*.v"),
        *worlds.glob("*.v"),
    ]
    local_files = []
    for source in sorted(sources):
        local = Path("Revive") / source.relative_to(revive)
        (build / local.parent).mkdir(parents=True, exist_ok=True)
        copy2(source, build / local)
        local_files.append(str(local))

    def run(command):
        subprocess.run(command, cwd=build, env=environment, check=True)

    run(["rocq", "makefile", "-Q", "Revive", "Revive", "-arg", "-w", "-arg",
         "-notation-overridden,-rewrite-rw,-notation-for-abbreviation,-clear-no-such-hyp",
         *local_files, "-o", "Makefile"])
    own_files = sorted(worlds.glob("*.v"))
    run(["make", "-s", "-j" + os.getenv("JOBS", "3"),
         *(str((Path("Revive") / f.relative_to(revive)).with_suffix(".vo")) for f in own_files)])
    if args.kernel_check:
        run(["rocq", "check", "-silent", "-Q", "Revive", "Revive",
             *("Revive." + ".".join(f.relative_to(revive).with_suffix("").parts) for f in own_files)])
