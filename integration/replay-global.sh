#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
command -v lake
W=$(mktemp -d)
echo "Replay workspace: $W"
git clone https://github.com/lsernau/grh-lean.git "$W/grh"
git -C "$W/grh" checkout --detach 72fead102f663d5c7a407964a13dc0cf9d977207
git clone https://github.com/ShantiDraconis/clay-riemann-proof.git "$W/mcore"
git -C "$W/mcore" checkout --detach ef45a1dfaa82da36a427b6c2837f0a11c3fc0b85
git clone https://github.com/ShantiDraconis/clay-riemann-statement.git "$W/statement"
git -C "$W/statement" checkout --detach 47fe26ac0fce1c611a8d26b6959dc108e4268092
cd "$W/grh/grh-compact"
cp -r "$W/mcore/ClayRiemannProof" src/
cp -r "$W/statement/ClayRiemann" src/
cp "$W/statement/ClayRiemann.lean" src/
cp "$W/mcore/integration/GlobalClosureCandidate.lean" src/GlobalClosureCandidate.lean
cat >> lakefile.toml <<'EOF'

[[lean_lib]]
name = "ClayRiemann"

[[lean_lib]]
name = "ClayRiemannProof"
roots = ["ClayRiemannProof.BaezDuarteGap"]

[[lean_lib]]
name = "GlobalClosureCandidate"
EOF
for t in externalRH externalGap externalDNLimit; do
printf "\n/-- info: 'ClayRiemannProof.%s' depends on axioms: [propext, Classical.choice, Quot.sound] -/\n#guard_msgs in\n#print axioms ClayRiemannProof.%s\n" "$t" "$t" >> src/GlobalClosureCandidate.lean
done
lake env lean --version | tee "$W/version.log"
lake exe cache get 2>&1 | tee "$W/cache.log"
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 56a005855ea17e0b0958f73ec801ae140b0a1679
lake build GlobalClosureCandidate 2>&1 | tee "$W/build.log"
lake env lean src/GlobalClosureCandidate.lean 2>&1 | tee "$W/axioms.log"
cp lake-manifest.json "$W/manifest.json"
sha256sum "$W/"*.log "$W/manifest.json" src/GlobalClosureCandidate.lean > "$W/SHA256SUMS"
echo "Integrated build and guards passed; independent replay still required."
