import Main
import ClayRiemannProof.BaezDuarteGap

/- Candidate for isolated unified Lean 4.35.0 workspace only.
External RH: Levent Alpöge with Claude; compact edition Luke Sernau and Anthropic.
External pin 72fead102f663d5c7a407964a13dc0cf9d977207.
Not compiled here. Do not import Challenge.lean. -/
namespace ClayRiemannProof
open Filter Topology

theorem transferredStatementIdentity : Target ↔ RiemannHypothesis := Iff.rfl

theorem transferredMain : ClayRiemann.Statement := _root_.riemannHypothesis

theorem transferredGap : Gap := gap_of_target transferredMain

theorem transferredInfimum : (⨅ N : ℕ, BaezDuarte.DN N) = 0 :=
  transferredGap

theorem transferredLimit : Tendsto BaezDuarte.DN atTop (𝓝 0) :=
  gap_iff_tendsto.mp transferredGap

theorem transferredClosure :
    Target ∧ Gap ∧ Tendsto BaezDuarte.DN atTop (𝓝 0) :=
  ⟨transferredMain, transferredGap, transferredLimit⟩

#print axioms transferredStatementIdentity
#print axioms transferredMain
#print axioms transferredGap
#print axioms transferredInfimum
#print axioms transferredLimit
#print axioms transferredClosure
end ClayRiemannProof
