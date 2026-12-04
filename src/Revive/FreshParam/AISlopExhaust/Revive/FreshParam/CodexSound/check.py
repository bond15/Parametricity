"""Clean build and kernel verification of the FPL soundness investigation."""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
SRC = HERE.parents[2]


def local_sources(goals, env):
    ready = set()
    pending = set(goals)
    while pending:
        output = subprocess.check_output(
            ["rocq", "dep", "-Q", "Revive", "Revive", *sorted(pending)],
            cwd=SRC, env=env, text=True,
        )
        ready.update(pending)
        pending = {
            Path(dep).with_suffix(".v")
            for line in output.splitlines()
            for dep in line.partition(":")[2].split()
            if dep.startswith("Revive/") and dep.endswith(".vo")
        } - ready
    return sorted(ready)


def main():
    env = os.environ.copy()
    if not shutil.which("rocq"):
        env["PATH"] = str(Path.home() / ".opam/rocq-9.1/bin") + os.pathsep + env["PATH"]
    goals = sorted(path.relative_to(SRC) for path in HERE.rglob("*.v"))
    sources = local_sources(goals, env)
    with tempfile.TemporaryDirectory(prefix="fpl-sound-") as work:
        root = Path(work)
        for path in sources:
            (root / path).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(SRC / path, root / path)
        print(f"Checking {len(goals)} modules from {len(sources)} Rocq sources.", flush=True)
        def run(*args):
            subprocess.run(args, cwd=root, env=env, check=True)
        run("rocq", "makefile", "-Q", "Revive", "Revive", "-arg", "-w", "-arg",
            "-notation-overridden,-rewrite-rw", *sources, "-o", "Makefile")
        run("make", "-s", "-j" + env.get("JOBS", "4"), *(p.with_suffix(".vo") for p in goals))
        run("rocq", "check", "-silent", "-o", "-Q", "Revive", "Revive",
            *(".".join(p.with_suffix("").parts) for p in goals))
    subprocess.run([sys.executable, "-B", HERE / "Names/check_payload.py"], env=env, check=True)


if __name__ == "__main__":
    main()
