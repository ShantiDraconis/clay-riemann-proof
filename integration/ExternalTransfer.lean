import ClayRiemannProof.BaezDuarteGap

/- Conditional adapter only. External proof not imported; no global closure claimed. -/
namespace ClayRiemannProof
open Filter Topology

theorem externalTransfer (h : Target) :
    Gap ∧ Tendsto BaezDuarte.DN atTop (𝓝 0) :=
  ⟨gap_of_target h, gap_iff_tendsto.mp (gap_of_target h)⟩

#print axioms externalTransfer
end ClayRiemannProof
