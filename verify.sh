#!/usr/bin/env bash
# Run in the repository root with lake env bash verify.sh after fetching the cache.
set -euo pipefail
cd "$(dirname "$0")"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$work:${LEAN_PATH:-}"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-5}"
lean --version
for module in Solution StatementCheck; do
  echo "Elaborating $module.lean"
  lean -o "$work/$module.olean" "$module.lean" 2>&1 | tee "$work/$module.log"
  if grep -Eq 'warning:|error:|sorryAx' "$work/$module.log"; then
    echo "Unexpected diagnostic in $module" >&2
    exit 1
  fi
  leanchecker --verbose "$module"
  echo "Kernel replay succeeded for $module"
done
names=(
  Kaplansky.kaplansky
  Kaplansky.spectral_isometry
  Kaplansky.spectrum_preserver
  Kaplansky.proposition_5_2
  Kaplansky.kaplansky_normalized
  Kaplansky.kaplansky_weighted
  Kaplansky.spectral_inclusion
  StatementCheck.theorem_1_1
  StatementCheck.invertibility_preserver
)
{
  echo 'import StatementCheck'
  for name in "${names[@]}"; do echo "#print axioms $name"; done
} > "$work/Audit.lean"
lean "$work/Audit.lean" 2>&1 | tee "$work/audit.log"
for name in "${names[@]}"; do
  grep -Fqx "'$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$work/audit.log" || {
    echo "Missing or unexpected axiom report for $name" >&2
    exit 1
  }
done
echo "Verified both modules and all ${#names[@]} axiom reports."
