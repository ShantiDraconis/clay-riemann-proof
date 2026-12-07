#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
command -v lake >/dev/null
ROOT=$(git -C "$(dirname "$0")" rev-parse --show-toplevel)
WORK=$(mktemp -d)
echo "Workspace: $WORK"
git clone https://github.com/lsernau/grh-lean.git "$WORK/grh"
git -C "$WORK/grh" checkout --detach 72fead102f663d5c7a407964a13dc0cf9d977207
git clone https://github.com/ShantiDraconis/clay-riemann-statement.git "$WORK/statement"
git -C "$WORK/statement" checkout --detach 47fe26ac0fce1c611a8d26b6959dc108e4268092
cd "$WORK/grh/grh-compact"
mkdir -p certificates
git rev-parse HEAD > certificates/external.commit
git -C "$ROOT" rev-parse HEAD > certificates/mcore.commit
git -C "$WORK/statement" rev-parse HEAD > certificates/statement.commit
cp -r "$ROOT/ClayRiemannProof" src/
cp -r "$WORK/statement/ClayRiemann" src/
cp "$WORK/statement/ClayRiemann.lean" src/
cp "$ROOT/integration/GlobalClosureCandidate.lean" src/GlobalClosureCandidate.lean
cat >> lakefile.toml <<'EOF'

[[lean_lib]]
name = "ClayRiemann"
roots = ["ClayRiemann"]

[[lean_lib]]
name = "ClayRiemannProof"
roots = ["ClayRiemannProof.BaezDuarteGap"]

[[lean_lib]]
name = "GlobalClosureCandidate"
EOF
lean --version | tee certificates/lean-version.txt
cp lake-manifest.json lean-toolchain lakefile.toml certificates/
lake exe cache get 2>&1 | tee certificates/cache.log
lake build GlobalClosureCandidate 2>&1 | tee certificates/build.log
lake env lean src/GlobalClosureCandidate.lean 2>&1 | tee certificates/axioms.log
python3 - <<'PY'
import re
from pathlib import Path
s=Path("certificates/axioms.log").read_text()
for n in ["externalRH","externalGap","externalDNLimit"]:
    m=re.search(r"'ClayRiemannProof\."+n+r"' depends on axioms: \[([^\]]*)\]",s)
    assert m, n
    assert set(x.strip() for x in m[1].split(",")) <= {"propext","Classical.choice","Quot.sound"}, n
PY
sha256sum certificates/* > SHA256SUMS
echo "LOCAL_BUILD_AND_AXIOM_CHECK_PASSED"
echo "Independent replay still required: $WORK"
