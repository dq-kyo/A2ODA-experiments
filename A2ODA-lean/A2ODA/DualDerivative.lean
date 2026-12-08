import A2ODA.Differentiable

/-!
# Fréchet derivative of the dual regularizer
-/

open Asymptotics
open scoped ENNReal Topology

namespace A2ODA

/-- For finite `q > 1`, the paper's dual map is the gradient of the
squared dual norm, including at the origin. -/
theorem hasFDerivAt_dualPotential {n : ℕ} {q : ℝ≥0∞}
    (hq : 1 < q.toReal) (u : Vec n) :
    HasFDerivAt (dualPotential q) (gradientFunctional (dualMap q u)) u := by
  have hq₀ : 0 < q.toReal := zero_lt_one.trans hq
  have hfinite : q ≠ ⊤ := (ENNReal.toReal_pos_iff.mp hq₀).2.ne
  have hq₁ : 1 ≤ q :=
    (ENNReal.toReal_le_toReal ENNReal.one_ne_top hfinite).mp (by simpa using hq.le)
  by_cases hu : u = 0
  · subst u
    have hgrad : gradientFunctional (dualMap q (0 : Vec n)) = 0 := by
      ext v
      simp [gradientFunctional, pairingLinear_apply, dualMap_zero, pairing_zero_left]
    rw [hgrad, hasFDerivAt_iff_isLittleO_nhds_zero]
    letI : Fact (1 ≤ q) := ⟨hq₁⟩
    let e := (PiLp.continuousLinearEquiv q ℝ (fun _ : Fin n => ℝ)).symm
    have he : Filter.Tendsto e (𝓝 0) (𝓝 0) := by
      simpa only [map_zero] using e.continuous.continuousAt (x := (0 : Vec n))
    have hp : (fun x : PiLp q (fun _ : Fin n => ℝ) => ‖x‖ ^ 2) =o[𝓝 0] fun x => x :=
      isLittleO_norm_pow_id (by decide)
    have hb := e.toContinuousLinearMap.isBoundedLinearMap.isBigO_id (𝓝 (0 : Vec n))
    have h := (hp.comp_tendsto he).trans_isBigO hb
    have h0 : dualPotential q (0 : Vec n) = 0 := by
      change ‖e (0 : Vec n)‖ ^ 2 / 2 = 0
      simp
    simp only [zero_add, h0, sub_zero, ContinuousLinearMap.zero_apply]
    change (fun x : Vec n => ‖e x‖ ^ 2 / 2) =o[𝓝 0] fun x => x
    simpa only [Function.comp_def, div_eq_mul_inv, mul_comm _ (2 : ℝ)⁻¹] using
      h.const_mul_left ((2 : ℝ)⁻¹)
  let S (x : Vec n) := ∑ i, |x i| ^ q.toReal
  have hS (x : Vec n) : S x = lpnorm q x ^ q.toReal := (lpnorm_rpow_eq_sum hq₀ _).symm
  have hdiff : DifferentiableAt ℝ S u := by
    apply DifferentiableAt.sum
    intro i _
    let proj : Vec n →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have hproj : HasFDerivAt proj proj u := proj.hasFDerivAt
    exact ((hasDerivAt_abs_rpow (proj u) hq).comp_hasFDerivAt u hproj).differentiableAt
  have hSu : S u ≠ 0 := by
    rw [hS]
    exact (Real.rpow_pos_of_pos (lpnorm_pos hq₁ hu) _).ne'
  have heq : dualPotential q = fun x : Vec n => (S x) ^ (2 / q.toReal) / 2 := by
    funext x
    rw [hS, ← Real.rpow_mul (lpnorm_nonneg hq₁ _),
      show q.toReal * (2 / q.toReal) = 2 by field_simp [hq₀.ne'], Real.rpow_two, dualPotential]
  have hd : DifferentiableAt ℝ (dualPotential q) u := by
    rw [heq]
    have hp : DifferentiableAt ℝ (fun x => (S x) ^ (2 / q.toReal)) u :=
      hdiff.rpow_const (Or.inl hSu)
    simpa only [div_eq_mul_inv] using hp.mul_const ((2 : ℝ)⁻¹)
  convert hd.hasFDerivAt using 1
  ext v
  have hv : HasDerivAt (fun t : ℝ => u + t • v) v 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u
  have hline := hasDerivAt_dualPotential_line hq u v 0
  have hfromFDeriv := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hv (by simp)
  simpa only [Function.comp_def, zero_smul, add_zero, gradientFunctional,
    LinearMap.coe_toContinuousLinearMap', pairingLinear_apply] using hline.unique hfromFDeriv

end A2ODA
