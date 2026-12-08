import A2ODA.Paper

/-!
# Explicit coefficients in the paper's rate
-/

open scoped ENNReal

namespace A2ODA

private theorem inv_weightLowerConstant_le {m : ℝ} (hm : 2 ≤ m) :
    (weightLowerConstant m)⁻¹ ≤ m ^ m := by
  have hm' : 0 < m := by linarith
  have hp := Real.rpow_le_rpow (show 0 ≤ m - 1 by linarith)
    (sub_le_self m zero_le_one) (show 0 ≤ m - 1 by linarith)
  rw [weightLowerConstant, inv_inv]
  calc
    _ ≤ m * m ^ (m - 1) := mul_le_mul_of_nonneg_left hp hm'.le
    _ = _ := by rw [mul_comm, ← Real.rpow_add_one hm'.ne', sub_add_cancel]

private theorem rescale_gap_coefficient {B c m ν Γ H C F : ℝ}
    (hB : 0 ≤ B) (hc : 0 < c) (hν : 0 ≤ ν) (hν₁ : ν < 1)
    (hΓ : 0 ≤ Γ) (hH : 0 ≤ H) (hC : 0 ≤ C) (hF : 0 ≤ F) :
    B / c * (2 * Γ * H * B ^ ν * ((2 : ℝ) ^ (m - 1) / c *
        ((2 : ℝ) ^ m / c) ^ ν * (C * F))) ^ (1 / (1 - ν)) =
      (((2 : ℝ) ^ (m * (1 + ν)) * Γ * H * C * B / c ^ 2) * F) ^ (1 / (1 - ν)) := by
  let r := 1 / (1 - ν)
  let K := 2 * Γ * H * B ^ ν * ((2 : ℝ) ^ (m - 1) / c *
        ((2 : ℝ) ^ m / c) ^ ν * (C * F))
  change B / c * K ^ r =
    (((2 : ℝ) ^ (m * (1 + ν)) * Γ * H * C * B / c ^ 2) * F) ^ r
  have hc' : c ≠ 0 := hc.ne'
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hbc : 0 ≤ B / c := by positivity
  have hs : 0 < 1 - ν := by linarith
  have hroot : ((B / c) ^ (1 - ν)) ^ r = B / c := by
    unfold r
    rw [one_div, Real.rpow_rpow_inv hbc hs.ne']
  rw [← hroot, ← Real.mul_rpow (by positivity) hK]
  congr 1
  have hBpow : B ^ (1 - ν) * B ^ ν = B := by
    rw [← Real.rpow_add_of_nonneg hB hs.le hν, sub_add_cancel, Real.rpow_one]
  have hcpow : c ^ (1 - ν) * c ^ ν = c := by
    rw [← Real.rpow_add hc, sub_add_cancel, Real.rpow_one]
  have h2pow : 2 * (2 : ℝ) ^ (m - 1) * ((2 : ℝ) ^ m) ^ ν =
      (2 : ℝ) ^ (m * (1 + ν)) := by
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    nth_rw 1 [← Real.rpow_one (2 : ℝ)]
    rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1
    ring
  unfold K
  rw [Real.div_rpow hB hc.le, Real.div_rpow (by positivity) hc.le]
  calc
    _ = (2 * (2 : ℝ) ^ (m - 1) * ((2 : ℝ) ^ m) ^ ν) * Γ * H * C *
        (B ^ (1 - ν) * B ^ ν) / (c * (c ^ (1 - ν) * c ^ ν)) * F := by ring
    _ = _ := by rw [h2pow, hBpow, hcpow, pow_two]

/-- Convert the explicit weight-constant bound into the coefficients and the
three-case time dependence used in the paper's convergence theorem. -/
theorem exact_paper_rate_of_weight_bound {m q ν B Γ₀ Γ₁ L H δ : ℝ} {T : ℕ}
    (hm : 2 ≤ m) (hB : 0 ≤ B) (hΓ₀ : 0 ≤ Γ₀) (hΓ₁ : 0 ≤ Γ₁) (hL : 0 ≤ L)
    (hH : 0 ≤ H) (hν : 0 ≤ ν) (hν₁ : ν < 1) (hT : 1 ≤ T)
    (h : δ ≤ B / (weightLowerConstant m * (T : ℝ) ^ m) *
      (2 * Γ₀ + 2 * Γ₁ * L * (normalizedWeightUpperConstant m * (T : ℝ) ^ (m - 2 + rateShift q)) +
        (2 * Γ₁ * H * B ^ ν * ((normalizedWeightUpperConstant m *
          ((2 : ℝ) ^ m / weightLowerConstant m) ^ ν) *
          (powerTailConstant q (m * (1 - ν) - 2) * powerTailFactor q (m * (1 - ν) - 2) T))) ^
          (1 / (1 - ν)))) :
    δ ≤ 2 * m ^ m * Γ₀ * B / (T : ℝ) ^ m +
      (2 : ℝ) ^ m * m ^ (2 * m) * Γ₁ * L * B / (T : ℝ) ^ rateDecay q +
      ((2 : ℝ) ^ (m * (1 + ν)) * m ^ (2 * m) * Γ₁ * H *
        powerTailConstant q (m * (1 - ν) - 2) * B) ^ (1 / (1 - ν)) *
          enhancedRate m ν q T := by
  let c := weightLowerConstant m
  let C := powerTailConstant q (m * (1 - ν) - 2)
  let F := powerTailFactor q (m * (1 - ν) - 2) T
  let r := 1 / (1 - ν)
  let t : ℝ := T
  have hm' : 0 < m := by linarith
  have ht : 0 < t := by
    change (0 : ℝ) < T
    exact_mod_cast (show 0 < T by omega)
  have hc : 0 < c := weightLowerConstant_pos hm
  have hC : 0 ≤ C := by
    unfold C powerTailConstant
    split
    · norm_num
    · exact Real.rpow_nonneg (zero_le_one.trans (le_max_left _ _)) _
  have hF : 0 ≤ F := by
    have ht' : (1 : ℝ) ≤ T := by exact_mod_cast hT
    have hlog := Real.log_nonneg ht'
    unfold F powerTailFactor
    split
    · norm_num
    · split <;> positivity
  have hr : 0 ≤ r := by
    have : 0 < 1 - ν := by linarith
    positivity
  have h1 : c⁻¹ ≤ m ^ m := inv_weightLowerConstant_le hm
  have h2 : (c ^ 2)⁻¹ ≤ m ^ (2 * m) := by
    rw [← inv_pow, show 2 * m = m + m by ring, Real.rpow_add hm', ← pow_two]
    exact (sq_le_sq₀ (by positivity) (by positivity)).2 h1
  have hK : 0 ≤ (2 : ℝ) ^ (m * (1 + ν)) * Γ₁ * H * C * B := by positivity
  have hB₂ := mul_le_mul_of_nonneg_left h2 hK
  have htwo : 2 * (2 : ℝ) ^ (m - 1) = (2 : ℝ) ^ m := by
    rw [mul_comm, ← Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0), sub_add_cancel]
  have ht₁ : (t ^ (m - 2 + rateShift q)) / t ^ m = 1 / t ^ (rateDecay q) := by
    rw [← Real.rpow_sub ht, one_div, ← Real.rpow_neg ht.le, rateDecay_eq]
    congr 1
    ring
  have hterm₀ : B * (2 * Γ₀) / (c * t ^ m) ≤ 2 * m ^ m * Γ₀ * B / t ^ m := by
    rw [← div_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    simpa only [div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm] using
      mul_le_mul_of_nonneg_left h1 (show 0 ≤ B * (2 * Γ₀) by positivity)
  have hterm₁ : B / (c * t ^ m) * (2 * Γ₁ * L *
      ((2 : ℝ) ^ (m - 1) / c * t ^ (m - 2 + rateShift q))) ≤
      (2 : ℝ) ^ m * m ^ (2 * m) * Γ₁ * L * B / t ^ rateDecay q := by
    calc
      _ = ((2 * (2 : ℝ) ^ (m - 1)) * Γ₁ * L * B) * (c ^ 2)⁻¹ *
          (t ^ (m - 2 + rateShift q) / t ^ m) := by ring
      _ ≤ ((2 * (2 : ℝ) ^ (m - 1)) * Γ₁ * L * B) * m ^ (2 * m) *
          (t ^ (m - 2 + rateShift q) / t ^ m) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity)
      _ = _ := by rw [htwo, ht₁]; ring
  have hterm₂ : B / (c * t ^ m) *
        (2 * Γ₁ * H * B ^ ν * ((2 : ℝ) ^ (m - 1) / c * ((2 : ℝ) ^ m / c) ^ ν * (C * F))) ^ r ≤
      ((2 : ℝ) ^ (m * (1 + ν)) * m ^ (2 * m) * Γ₁ * H * C * B) ^ r * enhancedRate m ν q T := by
    calc
      _ = (B / c *
          (2 * Γ₁ * H * B ^ ν * ((2 : ℝ) ^ (m - 1) / c * ((2 : ℝ) ^ m / c) ^ ν * (C * F))) ^ r) *
            (t ^ m)⁻¹ := by ring
      _ = ((((2 : ℝ) ^ (m * (1 + ν)) * Γ₁ * H * C * B / c ^ 2) * F) ^ r) *
            (t ^ m)⁻¹ := by rw [rescale_gap_coefficient hB hc hν hν₁ hΓ₁ hH hC hF]
      _ ≤ (((2 : ℝ) ^ (m * (1 + ν)) * m ^ (2 * m) * Γ₁ * H * C * B * F) ^ r) *
            (t ^ m)⁻¹ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply Real.rpow_le_rpow (by positivity) _ hr
          simpa only [div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm] using
            mul_le_mul_of_nonneg_right hB₂ hF
      _ = _ := by
        unfold enhancedRate
        change _ = _ * (t ^ (-m) * F ^ r)
        rw [Real.rpow_neg ht.le, Real.mul_rpow (by positivity) hF]
        ring
  apply h.trans
  change B / (c * t ^ m) *
    (2 * Γ₀ + 2 * Γ₁ * L * (((2 : ℝ) ^ (m - 1) / c) * t ^ (m - 2 + rateShift q)) +
      (2 * Γ₁ * H * B ^ ν * (((2 : ℝ) ^ (m - 1) / c * ((2 : ℝ) ^ m / c) ^ ν) * (C * F))) ^ r) ≤ _
  rw [mul_add, mul_add]
  have hterm₀' : B / (c * t ^ m) * (2 * Γ₀) ≤ 2 * m ^ m * Γ₀ * B / t ^ m := by
    rw [div_mul_eq_mul_div]
    exact hterm₀
  exact add_le_add (add_le_add hterm₀' hterm₁) hterm₂

end A2ODA
