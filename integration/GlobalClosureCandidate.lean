import Main
import ClayRiemannProof.BaezDuarteGap

/- External transfer candidate, NOT compiled. Main must resolve to grh-compact
   at 72fead102f663d5c7a407964a13dc0cf9d977207 in a unified Mathlib environment.
   Credit: Levent Alpöge with Claude; compact rewriting by Luke Sernau and Anthropic.
   Do not import Challenge.lean. -/
namespace ClayRiemannProof
open Filter Topology

theorem externalRH : Target := _root_.riemannHypothesis

theorem externalGap : Gap := gap_of_target externalRH

theorem externalDNLimit : Tendsto BaezDuarte.DN atTop (𝓝 0) :=
  gap_iff_tendsto.mp externalGap

#print axioms externalRH
#print axioms externalGap
#print axioms externalDNLimit
end ClayRiemannProof
