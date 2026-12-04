"""Check the identical printed rule instance in the native FPL deduction judgment."""
from pathlib import Path
import re
import sys


def write_native(destination):
    source = Path(__file__).with_name("PrintedObs.v").read_text()
    source = source.replace("Import PLRules CtxEquiv", "Import FPLRules CtxEquiv")
    source = source.replace("⊩", "⊩F").replace("⊢ₗ", "⊢ₗF")
    source = re.sub(r"\bD_(?=[A-Z])", "F_", source)
    source = re.sub(r"\b(ltc|tc)\b", r"\1F", source)
    Path(destination).write_text(source)


if __name__ == "__main__":
    write_native(sys.argv[1])
