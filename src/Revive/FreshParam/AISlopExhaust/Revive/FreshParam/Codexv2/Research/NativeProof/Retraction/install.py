"""Install the syntactic conservativity proof beside its selected fragment."""
from pathlib import Path


SHARED = "Revive.FreshParam.Codexv2.Research.NativeProof.Shared"


def install_retraction(fragment_dir):
    if fragment_dir.name not in {"Shared", "SourceIdentity"}:
        raise ValueError("The retraction requires a fragment omitting the nominal program laws.")
    namespace = SHARED.rsplit(".", 1)[0] + "." + fragment_dir.name
    for template in sorted(Path(__file__).parent.glob("*.v.in")):
        source = template.read_text().replace(SHARED, namespace)
        fragment_dir.joinpath(template.name.removesuffix(".in")).write_text(source)
