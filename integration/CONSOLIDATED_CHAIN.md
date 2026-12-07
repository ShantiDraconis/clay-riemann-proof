# Consolidated evidence chain — 2026-12-07

Status: integration not certified. External proof attribution: Levent Alpöge with Claude; compact edition Luke Sernau and Anthropic. External source pin: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact

Historical M-Core numerical campaign: https://github.com/ShantiDraconis/clay-riemann-proof/commit/1b6b25297ae759c4a4a64eaf3aaabc2e81d29516 ; https://github.com/ShantiDraconis/clay-riemann-proof/actions/runs/43401888535 (build success reported by API; no downloadable artifacts returned). Finite results with named hypotheses do not prove RH.

Fixed statement: clay-riemann-statement@47fe26ac0fce1c611a8d26b6959dc108e4268092. Adapter: debf70e3f1032ad7c89f4d6ad133f81760170882. Candidate: ef45a1dfaa82da36a427b6c2837f0a11c3fc0b85. Replay: 8fd0a39a5b37824750fb679da930849a4b02b249.

Logical chain: external riemannHypothesis -> Target -> gap_of_target -> Gap (inf DN = 0) -> gap_iff_tendsto -> Tendsto DN atTop (nhds 0). Exact target identity and nontrivial-zero exclusion must be checked in the unified kernel. Approximation quantifier follows from convergence. Finite positivity is separate.

Remaining gates: unify pinned dependencies; resolve API incompatibilities; check exact statement; compile integrated closure; audit transitive axioms; certify Gap; certify convergence; certify nontrivial-zero exclusion; hash source and logs; independent replay. All remain unverified for the integrated environment. External verification leads: https://mrubinst.github.io/grh-lean-verification/ and https://math.mit.edu/~drew/shortgrh/ (not independently rechecked in this consolidation).

Do not infer an independent M-Core proof from external transfer. No global closure promotion until actual evidence. OPEN_MATH=true; CLOSED_MATH=false; OPEN_BRIDGE=true; CLOSED_BRIDGE=false. FAIL_CLOSED=true and FAIL_OPEN=false are required policies, not independently tested implementation properties.
