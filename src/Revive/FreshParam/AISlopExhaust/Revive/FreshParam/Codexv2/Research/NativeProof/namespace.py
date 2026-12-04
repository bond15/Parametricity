"""Instantiate the archived assertion grammar over the repository's actual program grammar."""
from pathlib import Path
import re

NATIVE = "Revive.FreshParam.Codexv2.Research.NativeProof.Archive"
HERE = Path(__file__).resolve().parent
FRESH = HERE.parents[2]


def scoped(text, modules):
    def imports(match):
        action, names = match.groups()
        common = [n for n in names.split() if n not in modules]
        local = [n for n in names.split() if n in modules]
        lines = []
        if common:
            lines.append(f"From Revive.FreshParam Require {action} {' '.join(common)}.")
        if local:
            lines.append(f"From {NATIVE} Require {action} {' '.join(local)}.")
        return "\n".join(lines)
    return re.sub(r"From Revive\.FreshParam Require (Import|Export) ([\w. ]*?)\.", imports, text)


def install(build, generated, archive):
    dest = build.joinpath(*NATIVE.split("."))
    dest.mkdir(parents=True, exist_ok=True)
    # Both signatures agree on program sorts and higher-order predicate kinds.
    # Only the native proposition grammar has the additional PRCase constructor.
    marker = "Inductive ltm : Type :="
    prefix, body = generated.split(marker)
    current = (FRESH / "gen/FP_syntax.v").read_text().split(marker)[0]
    if prefix.split("Inductive vty :", 1)[1] != current.split("Inductive vty :", 1)[1]:
        raise ValueError("The generated program sorts or logical kinds differ.")
    (dest / "Signature.v").write_text(
        "From Revive.FreshParam Require Export Typing.\n" +
        prefix.split("Inductive vty :", 1)[0] + marker + body)
    pl = (FRESH / "PLLogic.v").read_text()
    pl = pl.replace("From Revive.FreshParam Require Export Typing.",
                    f"From {NATIVE} Require Export Signature.")
    (dest / "PLLogic.v").write_text(pl)
    ordinary = sorted(HERE.glob("*.v.in"))
    modules = {"FPLLogic", "PLLogic", *(p.name.removesuffix(".v.in") for p in ordinary)}
    (dest / "FPLLogic.v").write_text(scoped((archive / "FPLLogic.v").read_text(), modules))
    for p in ordinary:
        (dest / p.name.removesuffix(".in")).write_text(scoped(p.read_text(), modules))
    return dest
