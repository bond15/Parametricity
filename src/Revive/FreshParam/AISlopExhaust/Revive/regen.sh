#!/bin/sh
# Regenerate gen/PL_syntax.v from PL.sig and apply the Rocq 9.3 fixes.
# gen/core.v and gen/unscoped.v are Autosubst's static support files, kept as checked in (-no-static).
set -e
cd "$(dirname "$0")"
~/.local/bin/autosubst PL.sig -o gen/PL_syntax.v -s ucoq -v ge813 -f -no-static
sed -i 's/^Require Import core unscoped\.$/Require Import Revive.gen.core Revive.gen.unscoped./' gen/PL_syntax.v
sed -i -E '/^Arguments/ s/%([a-zA-Z])/%_\1/g' gen/PL_syntax.v
echo "regenerated gen/PL_syntax.v"
