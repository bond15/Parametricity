#!/usr/bin/env bash
# Build the native and represented calculi from source. Both drivers generate
# the required Rocq namespaces in temporary trees. --kernel-check also
# replays the compiled joint modules and their transitive dependencies.
set -euo pipefail
research=$(cd -- "$(dirname -- "$0")" && pwd)
case "${1:-}" in
  "") options=() ;;
  --kernel-check) options=(--kernel-check) ;;
  *) echo "Usage: $0 [--kernel-check]" >&2; exit 2 ;;
esac
python3 -B "$research/NativeProof/check.py" --all-research --shared-rules "${options[@]}"
python3 -B "$research/Target/check_binary.py" "${options[@]}"
python3 -B "$research/Target/check_binary.py" --erasure "${options[@]}"
python3 -B "$research/Fibres/check_unary.py"
