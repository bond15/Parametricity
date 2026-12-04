"""Build actual PL, the native assertion grammar and their common FPL programs."""
import argparse
import importlib.util
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from namespace import FRESH, HERE, NATIVE, install
from Retraction.install import install_retraction


def prepare_joint(directory):
    driver = HERE.parents[1] / "Abstraction/Conservativity/check.py"
    spec = importlib.util.spec_from_file_location("conservativity_driver", driver)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    module.prepare(directory)


def generate_assertions(directory, archive, env):
    syntax = directory / "FP_syntax.v"
    shutil.copy2(archive / "FP.sig", directory)
    autosubst = os.environ.get("AUTOSUBST", str(Path.home() / ".local/bin/autosubst"))
    subprocess.run([autosubst, "FP.sig", "-o", syntax.name, "-s", "ucoq", "-v", "ge813",
                    "-f", "-no-static"], cwd=directory, env=env, check=True)
    body = syntax.read_text().replace("Require Import core unscoped.",
                                      "Require Import Revive.gen.core Revive.gen.unscoped.")
    return re.sub(r"(?m)^Arguments.*$", lambda m: re.sub(r"%([a-zA-Z])", r"%_\1", m.group()), body)


def source_identity_rules(body):
    """Require a PL type and PL typing derivations for the two IdExt operands."""
    for sort, type_name, operands in [("V", "A", ("V", "W")), ("C", "B", ("M", "N"))]:
        native_typing = " -> ".join(f"Γ ⊢F{sort.lower()} {m} : {type_name}" for m in operands)
        before = f"| F_IdExt{sort} Γ Δ Φ {type_name} {' '.join(operands)} :\n    osfree{sort} {type_name} = true ->\n    {native_typing} ->"
        after = before.replace(f"osfree{sort}", f"pl{sort}").replace("⊢F", "⊢PL")
        if body.count(before) != 1:
            raise ValueError(f"Could not identify the archived F_IdExt{sort} premises")
        body = body.replace(before, after)
    return body


def install_shared_rules(native, source_identity=False):
    """Keep shared constructors, optionally restricting the IdExt instances."""
    shared = native.with_name("SourceIdentity" if source_identity else "Shared")
    shared.mkdir(exist_ok=True)
    for src in native.glob("*.v"):
        body = src.read_text().replace(NATIVE, NATIVE.rsplit(".", 1)[0] + "." + shared.name)
        if src.name == "FPLLogic.v":
            # These contiguous constructors are the native nominal laws and
            # the archive's auxiliary unary admissibility rules.
            lo = body.index("| F_BetaOSum ")
            hi = body.index("| F_IdExtV ", lo)
            body = body[:lo] + body[hi:]
            if source_identity:
                body = source_identity_rules(body)
        (shared / src.name).write_text(body)
    return shared


def build(directory, kernel_check, all_research, shared_rules=False, source_identity=False):
    prepare_joint(directory)
    env = os.environ.copy()
    if shutil.which("rocq") is None:
        env["PATH"] = str(Path.home() / ".opam/rocq-9.1/bin") + os.pathsep + env["PATH"]
    archive = Path(os.environ.get("FROZENSTORAGE", Path.home() / "dev/umich/research/FROZENSTORAGE")) / "fresh-param-steps1-7"
    generated = generate_assertions(directory, archive, env)
    dest = install(directory, generated, archive)
    for src in HERE.glob("*.v.joint"):
        shutil.copy2(src, dest / src.name.removesuffix(".joint"))
    if shared_rules or source_identity:
        dest = install_shared_rules(dest, source_identity)
        install_retraction(dest)
    research = directory / "Revive/FreshParam/Codexv2/Research"
    sources = sorted(str(p.relative_to(directory)) for p in (directory / "Revive").rglob("*.v"))
    targets = sorted(p.relative_to(directory).with_suffix("") for p in
                     (research.rglob("*.v") if all_research else dest.glob("*.v")))
    def run(args):
        subprocess.run(args, cwd=directory, env=env, check=True)
    run(["rocq", "makefile", "-Q", "Revive", "Revive", "-arg", "-w", "-arg",
         "-notation-overridden,-rewrite-rw", *sources, "-o", "Makefile"])
    run(["make", "-s", "-j" + env.get("JOBS", "2"), *(str(t) + ".vo" for t in targets)])
    if kernel_check:
        run(["rocq", "check", "-silent", "-o", "-Q", "Revive", "Revive",
             *(str(t).replace("/", ".") for t in targets)])
        print(f"Standalone kernel verification passed for {len(targets)} modules.", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-research", action="store_true", help="also build the other research modules")
    parser.add_argument("--kernel-check", action="store_true")
    parser.add_argument("--shared-rules", action="store_true",
                        help="recheck with all native-only program and unary admissibility rules removed")
    parser.add_argument("--source-identity", action="store_true",
                        help="use shared rules and permit identity extension only at PL types on PL-typed operands")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="codexv2-native-proof-") as scratch:
        build(Path(scratch), args.kernel_check, args.all_research, args.shared_rules, args.source_identity)
