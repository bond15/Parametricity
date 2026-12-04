#!/usr/bin/env python3
"""Compile the clean development from Rocq sources and replay the kernel checks."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
SRC = HERE.parents[2]
PACKAGE = HERE.relative_to(SRC)


def dependencies(goals):
    """Find the local import closure. The build tree receives only those sources."""
    seen = set()
    pending = set(goals)
    while pending:
        output = subprocess.check_output(
            ["rocq", "dep", "-Q", "Revive", "Revive", *sorted(pending)],
            cwd=SRC, text=True,
        )
        seen.update(pending)
        pending = {
            Path(name).with_suffix(".v")
            for line in output.splitlines()
            for name in line.partition(":")[2].split()
            if name.startswith("Revive/") and name.endswith(".vo")
        } - seen
    return sorted(seen)


def check(directory, goals):
    sources = dependencies(goals)
    for name in sources:
        source = SRC / name
        destination = directory / name
        destination.parent.mkdir(parents=True, exist_ok=True)
        if not destination.exists() or source.read_bytes() != destination.read_bytes():
            shutil.copyfile(source, destination)
    print(f"Checking {len(goals)} targets from {len(sources)} Rocq sources.", flush=True)
    def run(*args):
        subprocess.run(args, cwd=directory, check=True)

    run("rocq", "makefile", "-Q", "Revive", "Revive", "-arg", "-w", "-arg",
        "-notation-overridden,-rewrite-rw", *sources, "-o", "Makefile")
    run("make", "-s", "-j" + os.environ.get("JOBS", "4"),
        *(goal.with_suffix(".vo") for goal in goals))
    run("rocq", "check", "-silent", "-o", "-Q", "Revive", "Revive",
        *(".".join(goal.with_suffix("").parts) for goal in goals))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build-dir", type=Path,
                        help="retain sources and proof objects for incremental checks")
    parser.add_argument("modules", nargs="*", help="module paths relative to codexClean")
    args = parser.parse_args()
    if not shutil.which("rocq"):
        os.environ["PATH"] = str(Path.home() / ".opam/rocq-9.1/bin") + os.pathsep + os.environ["PATH"]
    goals = [PACKAGE / Path(m).with_suffix(".v") for m in args.modules] if args.modules else [
        p.relative_to(SRC) for p in sorted(HERE.rglob("*.v"))
    ]
    if not all((SRC / goal).is_file() and (SRC / goal).resolve().is_relative_to(HERE) for goal in goals):
        parser.error("the requested modules must be .v sources inside codexClean")
    if args.build_dir is None:
        with tempfile.TemporaryDirectory(prefix="fresh-param-clean-") as tmp:
            check(Path(tmp), goals)
        return

    work = args.build_dir.resolve()
    if work.is_relative_to(SRC):
        parser.error("choose a build directory outside the Rocq source tree")
    work.mkdir(parents=True, exist_ok=True)
    marker = work / ".codexClean-build"
    if any(work.iterdir()) and not marker.is_file():
        parser.error("choose an empty directory or an existing codexClean build")
    marker.touch()
    check(work, goals)


if __name__ == "__main__":
    main()
