#!/usr/bin/env bash
# Build, forbid unsafe constructs, audit axioms, re-check every module with the kernel.
set -euo pipefail
cd "$(dirname "$0")"; export PATH="$HOME/.elan/bin:$PATH"
if grep -rnE '^\s*(sorry|admit)\b|\bsorry\b|native_decide|^\s*axiom\s' ToposIA ToposIA.lean; then
  echo "FORBIDDEN CONSTRUCT"; exit 1; fi
lake build --wfail
out=$(lake env lean Axioms.lean)
echo "$out"
if echo "$out" | grep 'depends on axioms' | grep -vE '\[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then
  echo "NON-STANDARD AXIOM"; exit 1; fi
for m in $(find ToposIA -name '*.lean' | sed 's|/|.|g; s|\.lean$||' | sort); do lake env leanchecker "$m" >/dev/null; done
python3 scripts/check_names.py
echo "OK: build (Mathlib linters, warnings are errors), no sorry/axioms, standard axioms only, leanchecker on $(find ToposIA -name '*.lean' | wc -l) modules"
