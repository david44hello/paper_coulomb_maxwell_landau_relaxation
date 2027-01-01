#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. See LICENSE.
set -euo pipefail
cd -- "$(dirname -- "$0")/.."
if [[ ${1:-} == --test ]]; then
  exec python3 -B scripts/audit.py --test
fi
if (( $# != 0 )); then
  echo "Usage: scripts/check.sh [--test]" >&2
  exit 2
fi
(cd .. && sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS)
python3 -B scripts/audit.py --scan
if [[ ! -s .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Tactic.olean ]]; then
  if [[ -L .lake/packages || -L .lake/packages/mathlib ]]; then
    echo "Incomplete linked Mathlib cache" >&2
    exit 1
  fi
  lake exe cache get
fi
lake --no-cache build RegistrySolution
python3 -B scripts/audit.py
echo 'PASS Lean library and axiom audit.'
