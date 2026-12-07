# Analytic log-log transfer — 2026-12-07

Sources:
- L. Báez-Duarte, https://arxiv.org/abs/math/0205003 (2002), conditional explicit Möbius approximation in L2.
- Lean FRO and Mathlib Initiative, 2026-11-21, https://leanprover-community.github.io/blog/posts/riemann-hypothesis/ (external RH statement and proof verification).
- Existing M-Core bridge: ClayRiemannProof/BaezDuarteGap.lean.

Let rho_k(t)=fract(1/(kt)), chi=1_(0,1], and DN be the infimum of the squared L2 residual. The cited Báez-Duarte result under RH supplies c>0 and an L2 residual of order (log log N)^(-1/3) using coefficients -mu(k) exp(-c log(k)/log log N). Consequently, for sufficiently large N, 0 <= DN <= K/(log log N)^(2/3) for some finite K>0. The denominator diverges, so squeeze gives DN -> 0 and inf_N DN = 0. This is an exact limit, not numerical rounding. The exponent 2/3 is obtained by squaring the norm bound.

The derivation is a literature-based consequence of externally verified RH, not an independent proof of RH, not a proof of the stronger uniform 1/log N estimate, and not an integrated Lean replay. No gate is promoted by this document. The constants are existential, not computed. No new terminal certificate or claim about other Millennium problems follows.
