import ClayRiemannProof.CertifiedZeros.LargerBall

/-!
# Optimized Cauchy radii and nearly unit contraction for the same certified zero.
SOURCE-ONLY CANDIDATE. No Lean replay has been performed in this round.
The original source proves existence near z0. Here only the enclosure of
uniqueness and simplicity is enlarged, without new numerical zeta values.
This is not a proof that this is the lowest zero, nor of RH.
-/

open Complex Metric Set
namespace ClayRiemannProof.CertifiedZeros.LargerBall
open ClayRiemannProof.Cert.Interval ClayRiemannProof.EulerMaclaurin.General
  ClayRiemannProof.CertifiedZeros.EulerMaclaurinData ClayRiemannProof.CertifiedZeros.CrudeBound
  ClayRiemannProof.CertifiedZeros.Evaluation ClayRiemannProof.CertifiedZeros.Rectangle
  ClayRiemannProof.CertifiedZeros.UpperBound ClayRiemannProof.CertifiedZeros.FirstZero
  ClayRiemannProof.Zeta.Symmetry

/-- For fixed sum the product is maximized at equal radii. -/
theorem equal_radii_product_optimal {r1 r2 : ℝ} :
    r1 * r2 ≤ ((r1 + r2) / 2)^2 := by
  nlinarith [sq_nonneg (r1 - r2)]

/-- Exact specialization of the original half-contraction guard. -/
theorem cond_half_014458 :
    CondicaoGeral 1 (192771/1000000) (192771/1000000) (7229/500000) := by
  unfold CondicaoGeral
  norm_num [FirstZero.dl]

/-- Slight enlargement using the unchanged original half-contraction consumer. -/
theorem zero_na_bola_014458 :
    ∃ ρ ∈ Z, ρ.re = 1 / 2 ∧ ρ ∈ closedBall z0 (7229/500000) ∧
      (∀ w ∈ closedBall z0 (7229/500000), riemannZeta w = 0 → w = ρ) ∧
      ∀ w ∈ closedBall z0 (7229/500000), deriv riemannZeta w ≠ 0 :=
  zero_na_bola_geral (B := 1) (r1 := 192771/1000000) (r2 := 192771/1000000)
    (fun w hw => by simpa using cota_disco_quadrado hw)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [FirstZero.rr]) (by norm_num [FirstZero.dl]) cond_half_014458

/-- Generalization of the historical half-contraction estimate to nonnegative q. -/
theorem norm_deriv_g_q {B r1 r2 R q : ℝ}
    (hB : ∀ w ∈ closedBall z0 (2 / 5), ‖riemannZeta w‖ ≤ B)
    (hr1 : 0 < r1) (hr2 : 0 < r2) (hsum : R + r1 + r2 ≤ 2 / 5)
    (hdl : ((dl : ℚ) : ℝ) ≤ R) (hq : 0 ≤ q)
    (hcond : (23 / 10 ^ 9 : ℝ) / ((dl : ℚ) : ℝ) + B / r1 / r2 * (((dl : ℚ) : ℝ) + R) ≤ (78329 / 100000 : ℝ) * q)
    {z : ℂ} (hz : z ∈ closedBall z0 R) : ‖deriv g z‖ ≤ q := by
  have hz' : z ∈ closedBall z0 (2 / 5) := closedBall_subset_closedBall (by linarith) hz
  rw [(hasDerivAt_g hz').deriv]
  have hq1 : (78329 / 100000 : ℝ) ≤ ((cQ.1 : ℚ) : ℝ) := by
    have h' : ((78329 / 100000 : ℚ) : ℝ) ≤ ((cQ.1 : ℚ) : ℝ) := by exact_mod_cast cQ1_ge
    push_cast at h'
    exact h'
  have hrad : (radC J0 : ℝ) + (radC J1 : ℝ) ≤ 23 / 10 ^ 9 := by
    have h' : ((radC J0 + radC J1 : ℚ) : ℝ) ≤ ((23 / 10 ^ 9 : ℚ) : ℝ) := by exact_mod_cast radC_soma_le
    push_cast at h'
    exact h'
  have hrad' : ((radC J0 : ℝ) + (radC J1 : ℝ)) / ((dl : ℚ) : ℝ) ≤ (23 / 10 ^ 9 : ℝ) / ((dl : ℚ) : ℝ) :=
    div_le_div_of_nonneg_right hrad dl_pos.le
  have e : 1 - deriv riemannZeta z / cC = (cC - deriv riemannZeta z) / cC := by field_simp [cC_ne]
  rw [e, norm_div]
  have hcn := cC_norm_ge
  have hcpos : 0 < ‖cC‖ := lt_of_lt_of_le cQ1_pos hcn
  rw [div_le_iff₀ hcpos]
  have hz0 : z0 ∈ closedBall z0 R := mem_closedBall_self (le_trans dl_pos.le hdl)
  have hl := lip_deriv_geral hB hr1 hr2 hsum hz0 hz
  have hzr : ‖z - z0‖ ≤ R := by rwa [mem_closedBall, dist_eq_norm] at hz
  have hF : 0 ≤ B / r1 / r2 := div_nonneg (div_nonneg (B_nonneg hB) hr1.le) hr2.le
  have hdz := deriv_menos_c_geral hB hr1 hr2 hsum hdl
  have htri : ‖cC - deriv riemannZeta z‖ ≤ ‖deriv riemannZeta z - deriv riemannZeta z0‖ + ‖deriv riemannZeta z0 - cC‖ := by
    rw [norm_sub_rev cC]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  have h4 : ‖deriv riemannZeta z - deriv riemannZeta z0‖ ≤ B / r1 / r2 * R :=
    hl.trans (mul_le_mul_of_nonneg_left hzr hF)
  calc
    ‖cC - deriv riemannZeta z‖ ≤ ‖deriv riemannZeta z - deriv riemannZeta z0‖ + ‖deriv riemannZeta z0 - cC‖ := htri
    _ ≤ B / r1 / r2 * R + (B / r1 / r2 * ((dl : ℚ) : ℝ) + ((radC J0 : ℝ) + (radC J1 : ℝ)) / ((dl : ℚ) : ℝ)) := add_le_add h4 hdz
    _ ≤ B / r1 / r2 * R + (B / r1 / r2 * ((dl : ℚ) : ℝ) + (23 / 10 ^ 9 : ℝ) / ((dl : ℚ) : ℝ)) := add_le_add_left (add_le_add_left hrad' _) _
    _ = (23 / 10 ^ 9 : ℝ) / ((dl : ℚ) : ℝ) + B / r1 / r2 * (((dl : ℚ) : ℝ) + R) := by ring
    _ ≤ (78329 / 100000 : ℝ) * q := hcond
    _ ≤ q * ‖cC‖ := by
      rw [mul_comm (78329 / 100000 : ℝ) q]
      exact mul_le_mul_of_nonneg_left (le_trans hq1 hcn) hq

theorem norm_deriv_g_0268 {z : ℂ} (hz : z ∈ closedBall z0 (67 / 2500)) :
    ‖deriv g z‖ ≤ (99 / 100 : ℝ) :=
  norm_deriv_g_q (B := 1) (r1 := 933/5000) (r2 := 933/5000) (R := 67/2500)
    (fun w hw => by simpa using cota_disco_quadrado hw)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [FirstZero.dl]) (by norm_num) (by norm_num [FirstZero.dl]) hz

theorem lip_g_0268 : LipschitzOnWith (99 / 100 : NNReal) g (closedBall z0 (67 / 2500)) := by
  apply (convex_closedBall _ _).lipschitzOnWith_of_nnnorm_deriv_le
  · intro u hu
    exact (hasDerivAt_g (closedBall_subset_closedBall (by norm_num) hu)).differentiableAt
  · intro u hu
    rw [← NNReal.coe_le_coe, coe_nnnorm]
    simpa using norm_deriv_g_0268 hu

/-- 86.11% wider uniqueness/simple-zero radius; no new numerical zeta evaluations.
Existence is inherited from the original small ball, not a new fixed point theorem. -/
theorem unico_ate_0_0268 :
    ∃ ρ ∈ Z, ρ.re = 1/2 ∧ ρ ∈ closedBall z0 ((rr : ℚ) : ℝ) ∧
      (∀ w ∈ closedBall z0 (67/2500), riemannZeta w = 0 → w = ρ) ∧
      ∀ w ∈ closedBall z0 (67/2500), deriv riemannZeta w ≠ 0 := by
  obtain ⟨ρ,hρ,hre,hsmall,-⟩ := zero_na_linha
  have hR : ρ ∈ closedBall z0 (67/2500) := closedBall_subset_closedBall (by norm_num [FirstZero.rr]) hsmall
  refine ⟨ρ,hρ,hre,hsmall,?_,?_⟩
  · intro w hw hw0
    have hfixw := (fixo_iff w).mpr hw0
    have hfixρ := (fixo_iff ρ).mpr hρ.1
    have hd := lip_g_0268.dist_le_mul w hw ρ hR
    rw [hfixw,hfixρ] at hd
    have hdist : dist w ρ = 0 := by
      push_cast at hd
      linarith [dist_nonneg (x := w) (y := ρ)]
    exact dist_eq_zero.mp hdist
  · intro w hw h0
    have hd := norm_deriv_g_0268 hw
    rw [(hasDerivAt_g (closedBall_subset_closedBall (by norm_num) hw)).deriv, h0, zero_div, sub_zero, norm_one] at hd
    norm_num at hd

end ClayRiemannProof.CertifiedZeros.LargerBall

#print axioms ClayRiemannProof.CertifiedZeros.LargerBall.equal_radii_product_optimal
#print axioms ClayRiemannProof.CertifiedZeros.LargerBall.cond_half_014458
#print axioms ClayRiemannProof.CertifiedZeros.LargerBall.zero_na_bola_014458
#print axioms ClayRiemannProof.CertifiedZeros.LargerBall.norm_deriv_g_q
#print axioms ClayRiemannProof.CertifiedZeros.LargerBall.norm_deriv_g_0268
#print axioms ClayRiemannProof.CertifiedZeros.LargerBall.lip_g_0268
#print axioms ClayRiemannProof.CertifiedZeros.LargerBall.unico_ate_0_0268
