"""Check the fibre results from their original sources and ordinary FPL semantics."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
SRC = HERE.parents[4]


def build(check_kernel):
    env = os.environ.copy()
    if shutil.which("rocq") is None:
        env["PATH"] = str(Path.home() / ".opam/rocq-9.1/bin") + os.pathsep + env["PATH"]
    goals = sorted(p.relative_to(SRC) for p in HERE.glob("*.v"))
    required = set()
    pending = set(goals)
    while pending:
        result = subprocess.run(["rocq", "dep", "-Q", "Revive", "Revive", *sorted(pending)],
                                cwd=SRC, env=env, check=True, text=True, stdout=subprocess.PIPE)
        required.update(pending)
        dependencies = {Path(p).with_suffix(".v") for line in result.stdout.splitlines()
                        for p in line.partition(":")[2].split()
                        if p.startswith("Revive/") and p.endswith(".vo")}
        pending = dependencies - required
    print(f"Building {len(goals)} theorem modules and their local dependencies "
          f"from {len(required)} Rocq sources.", flush=True)
    with tempfile.TemporaryDirectory(prefix="native-fibres-") as directory:
        root = Path(directory)
        for src in sorted(required):
            (root / src).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(SRC / src, root / src)
        def run(command):
            subprocess.run(command, cwd=root, env=env, check=True)
        run(["rocq", "makefile", "-Q", "Revive", "Revive", "-arg", "-w", "-arg",
             "-notation-overridden,-rewrite-rw,-notation-for-abbreviation", *sorted(required), "-o", "Makefile"])
        run(["make", "-s", "-j" + env.get("JOBS", "2"), *(p.with_suffix(".vo") for p in goals)])
        if check_kernel:
            run(["rocq", "check", "-silent", "-o", "-Q", "Revive", "Revive",
                 *(".".join(p.with_suffix("").parts) for p in goals)])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kernel-check", action="store_true", help="independently recheck every compiled theorem")
    build(parser.parse_args().kernel_check)
