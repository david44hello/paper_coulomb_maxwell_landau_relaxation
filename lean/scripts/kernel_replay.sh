#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. See LICENSE.
set -euo pipefail
cd -- "$(dirname -- "$0")/.."
if [[ ${1:-} == --test ]]; then
  exec bash scripts/check.sh --test
fi
if (( $# != 0 )); then
  echo "Usage: scripts/kernel_replay.sh [--test]" >&2
  exit 2
fi
LEAN_NUM_THREADS=1 lake env leanchecker Landau
lake --no-cache comparator
lake --no-cache comparator --paranoid
echo 'PASS Library replay and both comparisons.'
