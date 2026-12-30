#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if ! command -v lake >/dev/null; then
  echo 'Install elan or Lean 4.36.0 with Lake, then run this script again.' >&2
  exit 1
fi
if [[ ! -d .lake/packages/mathlib/.lake/build/lib/lean/Mathlib ]]; then
  mapfile -t modules < <(awk '$1=="import" && $2 ~ /^Mathlib\./ {print $2}' Nilpotent/*.lean | sort -u)
  MATHLIB_NO_CACHE_ON_UPDATE=1 lake exe cache get "${modules[@]}"
fi
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
python3 Nilpotent/check.py
