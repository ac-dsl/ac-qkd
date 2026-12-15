#!/bin/sh
# Build and show only diagnostics; exits with lake's status. Fails if any file switches the
# heartbeat limit off: a proof that needs that is a performance bug, not a proof.
cd "$(dirname "$0")" || exit 1
if grep -rsnE "set_option +maxHeartbeats +0" --include='*.lean' ACQKD ACQKD.lean; then
  echo "build.sh: \`maxHeartbeats 0\` is not allowed"; exit 1
fi
pkgs=.lake/packages
grep -q '^packagesDir = "\.\./ac-core/\.lake/packages"' lakefile.toml && pkgs=../ac-core/.lake/packages
if [ ! -f "$pkgs/mathlib/.lake/build/lib/lean/Mathlib.olean" ]; then
  lake exe cache get || echo "build.sh: warning: could not fetch Mathlib cache; building from source" >&2
fi
out=$(timeout 1800 lake build "$@" 2>&1); status=$?
printf '%s\n' "$out" | grep -v "^✔\|^⣿\|^trace:\|Building\|^info: \[\|^ *\[apply\]\|^Hint\|^Note: This linter\|^$" |
  grep -v "^warning: \(PhysLean\|QuantumInfo\|ForMathlib\|ToMathlib\|PolyFun\)/\|Replayed" | head -"${LINES_MAX:-80}"
exit $status
