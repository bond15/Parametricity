#!/usr/bin/env bash
# Stage the generated baseline and all current sources in an isolated build.
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd)
copy_dir=$(cd "$here/../.." && pwd)
case "${1:-}" in
  "") options=() ;;
  --kernel-check) options=(--kernel-check) ;;
  *) echo "Usage: $0 [--kernel-check]" >&2; exit 2 ;;
esac
mapfile -t targets < <(cd "$here" && find . -name '*.v' -printf '%f\n' | LC_ALL=C sort |
  sed -e 's|^|Revive/FreshParam/Codexv2/Research/Boundary/|' -e 's/\.v$/.vo/')
python3 -B "$copy_dir/Abstraction/Conservativity/check.py" "${options[@]}" "${targets[@]}"
