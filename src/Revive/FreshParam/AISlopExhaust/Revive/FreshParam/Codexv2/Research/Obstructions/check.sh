#!/usr/bin/env bash
# Check the new sources and their original dependencies in a fresh build tree.
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd)
revive=$(cd -- "$here/../../../.." && pwd)
build_dir=$(mktemp -d)
trap 'rm -rf -- "$build_dir"' EXIT
if ! command -v rocq >/dev/null && [[ -x "$HOME/.opam/rocq-9.1/bin/rocq" ]]; then
  export PATH="$HOME/.opam/rocq-9.1/bin:$PATH"
fi
mkdir -p "$build_dir/Revive/gen" "$build_dir/Revive/FreshParam"/{gen,Codex,Codexv2/Research/Obstructions/Generator,Codexv2/Research/Parametric,Codexv2/Research/Consequence,Codexv2/Research/Boundary,Codexv2/Research/Target}
cp "$revive"/gen/{core,unscoped}.v "$build_dir/Revive/gen/"
cp "$revive"/FreshParam/*.v "$build_dir/Revive/FreshParam/"
cp "$revive"/FreshParam/gen/*.v "$build_dir/Revive/FreshParam/gen/"
(cd "$here/../.."; find . -path './Research' -prune -o -name '*.v' -print0 | tar --null -T - -cf -) |
  (cd "$build_dir/Revive/FreshParam/Codex"; tar -xf -)
cp "$here/../Consequence/LocalEquations.v" "$build_dir/Revive/FreshParam/Codexv2/Research/Consequence/"
cp "$here/../Target/GeneratorLaws.v" "$build_dir/Revive/FreshParam/Codexv2/Research/Target/"
cp "$here/../Boundary"/*.v "$build_dir/Revive/FreshParam/Codexv2/Research/Boundary/"
cp "$here/../Parametric"/{NativeHOL,Local,LocalPrograms,LocalSubstitution,Garbage}.v "$build_dir/Revive/FreshParam/Codexv2/Research/Parametric/"
cp "$here"/*.v "$build_dir/Revive/FreshParam/Codexv2/Research/Obstructions/"
cp "$here"/Generator/*.v "$build_dir/Revive/FreshParam/Codexv2/Research/Obstructions/Generator/"
cd "$build_dir"
mapfile -t sources < <(find Revive -name '*.v' | sort)
rocq makefile -Q Revive Revive -arg -w -arg -notation-overridden "${sources[@]}" -o Makefile
mapfile -t targets < <(find Revive/FreshParam/Codexv2/Research/Obstructions -name '*.v' | sort | sed 's/\.v$/.vo/')
make -s -j"${JOBS:-2}" "${targets[@]}"
