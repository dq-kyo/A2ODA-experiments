import A2ODA.CalibrationBound

/-!
# Initial-scale dependence in the convergence bound
-/

namespace A2ODA
namespace Input

variable {E D : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup D] [Module ℝ D]
variable (I : Input E D)

theorem initial_gap_le_scale (hI : I.Valid) (hconv : I.Supporting) (xstar : E) :
    I.gap xstar I.x0 ≤ I.α * I.gamma1 * I.gapFactor xstar := by
  let R := I.distance xstar
  let ρ := I.rho 1
  let ρbar := I.radiusBound xstar
  let g := I.geom.qNorm (I.g I.x0)
  have hr : 0 ≤ ρ := I.rho_nonneg _
  have hR : 0 ≤ R := I.geom.pNorm_nonneg _
  have hγ := hI.gamma1_pos
  have hα := I.alpha_pos hI
  have hg : g = I.α * I.gamma1 * ρ := by
    have h := (eq_div_iff (by positivity : I.α * I.gamma1 ≠ 0)).1 (I.rho_one hI)
    exact h.symm.trans (by ring)
  have hΔ : I.gap xstar I.x0 ≤ g * R := by
    have h := hconv I.x0 xstar
    have hpair := I.pair_distance_lower (I.g I.x0) xstar
    change I.f I.x0 - I.f xstar ≤ g * R
    change -(g * R) ≤ I.geom.pair (I.g I.x0) (xstar - I.x0) at hpair
    linarith only [h, hpair]
  have hrbar : ρ ≤ ρbar := by rw [show ρ = _ from I.rho_one hI]; exact le_max_left _ _
  have hsq := (sq_le_sq₀ hr ((I.rho_nonneg _).trans hrbar)).2 hrbar
  have hm : ρ * R ≤ R ^ 2 / 2 + ρbar ^ 2 := by
    nlinarith only [sq_nonneg (ρ - R), sq_nonneg ρ, hsq]
  calc
    _ ≤ g * R := hΔ
    _ = (I.α * I.gamma1) * (ρ * R) := by rw [hg]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)

/-- The uncalibrated estimate isolates the dependence on the starting scale. -/
theorem initial_product_bound (hI : I.Valid) (hconv : I.Supporting)
    {xstar : E} (hmin : I.Minimizer xstar) {L H ν : ℝ} (hL : 0 ≤ L) (hH : 0 ≤ H)
    (hν : 0 ≤ ν) (hν₁ : ν < 1)
    (hLip : I.GapLipschitzOn xstar L H ν (I.ball xstar)) :
    I.initialScale * I.gapFactor xstar ≤
      2 * (I.α / Real.sqrt 2 * I.gamma1 + (I.α ^ 2 + I.α / Real.sqrt 2) * L) * I.gapFactor xstar +
      (2 * I.α ^ ν * (I.α ^ 2 + I.α / Real.sqrt 2) * H * I.gapFactor xstar) ^
        (1 / (1 - ν)) := by
  let B := I.gapFactor xstar
  let Γ := I.initialScale
  let α := I.α
  let C := α ^ 2 + α / Real.sqrt 2
  let M := L + H * (max (I.gap xstar I.x0) (I.gap xstar (I.x 1))) ^ ν
  have hB : 0 ≤ B := by unfold B gapFactor; positivity
  have hΓ : 0 ≤ Γ := (I.gamma_pos hI 0).le.trans (le_max_left _ _)
  have hα := I.alpha_pos hI
  have hγ := hI.gamma1_pos
  have hα₁ : 1 ≤ α := by
    have hS : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
    have h := mul_le_mul_of_nonneg_left
      (show 1 ≤ radiusConstant I.m I.θ by linarith [I.radiusConstant_gt_two hI]) (Real.sqrt_nonneg 2)
    rw [mul_one] at h
    exact hS.trans (h.trans hI.alpha_gt.le)
  have hbound := I.boundedIterates hI hconv hmin
  have hM : 0 ≤ M := add_nonneg hL (mul_nonneg hH (Real.rpow_nonneg
    ((I.gap_nonneg hmin I.x0).trans (le_max_left _ _)) _))
  have hLip₁ := hLip (I.x 1) (hbound.x_mem 1) I.x0 (by simpa only [I.x_zero] using hbound.x_mem 0)
  rw [max_comm (I.gap xstar (I.x 1)) (I.gap xstar I.x0)] at hLip₁
  have hf := I.first_scale_bound hI hM hLip₁
  have hscale : I.gamma 2 ≤ Γ := le_max_right _ _
  have hgap1 := I.finite_gap hI hconv hmin 0 hscale
  have hA1 : I.A 1 = 1 := by rw [I.A_succ 0, I.A_zero, I.weight_one, zero_add]
  rw [hA1, div_one] at hgap1
  have hgap0 := I.initial_gap_le_scale hI hconv xstar
  have hΓγ : I.gamma1 ≤ Γ := by simpa only [initialScale, I.gamma_one] using
    (le_max_left (I.gamma 1) (I.gamma 2))
  have hmax : max (I.gap xstar I.x0) (I.gap xstar (I.x 1)) ≤ α * (Γ * B) := by
    apply max_le
    · refine hgap0.trans ?_
      nlinarith only [mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hΓγ hα.le) hB]
    · have h := (mul_le_mul_of_nonneg_right hα₁ (mul_nonneg hΓ hB))
      change I.gap xstar (I.x 1) ≤ α * (Γ * B)
      exact (show I.gap xstar (I.x 1) ≤ B * Γ from hgap1).trans
        ((mul_comm B Γ).le.trans (by simpa only [one_mul] using h))
  have hM' : M ≤ L + H * (α ^ ν * (Γ * B) ^ ν) := by
    have hp := Real.rpow_le_rpow ((I.gap_nonneg hmin I.x0).trans (le_max_left _ _)) hmax hν
    rw [Real.mul_rpow hα.le (mul_nonneg hΓ hB)] at hp
    exact add_le_add_left (mul_le_mul_of_nonneg_left hp hH) _
  let b := (α / Real.sqrt 2 * I.gamma1 + C * L) * B
  let c := α ^ ν * C * H * B
  have hc : 0 ≤ C := by dsimp [C]; positivity
  have hself : Γ * B ≤ b + c * (Γ * B) ^ ν := by
    have hf' : Γ ≤ α / Real.sqrt 2 * I.gamma1 + C * M := by
      exact hf.trans_eq (by dsimp [α, C]; ring)
    calc
      _ ≤ (α / Real.sqrt 2 * I.gamma1 + C * M) * B := mul_le_mul_of_nonneg_right hf' hB
      _ ≤ (α / Real.sqrt 2 * I.gamma1 + C * (L + H * (α ^ ν * (Γ * B) ^ ν))) * B :=
        mul_le_mul_of_nonneg_right (add_le_add_left (mul_le_mul_of_nonneg_left hM' hc) _) hB
      _ = _ := by dsimp [b, c]; ring
  have hb₀ : 0 ≤ b := by dsimp [b]; positivity
  have hc₀ : 0 ≤ c := by dsimp [c]; positivity
  have hresult := scalarGronwall (mul_nonneg hΓ hB) hb₀ hc₀ hν hν₁ hself
  exact hresult.trans_eq (by
    change 2 * b + (2 * c) ^ (1 / (1 - ν)) =
      2 * (α / Real.sqrt 2 * I.gamma1 + C * L) * B +
      (2 * α ^ ν * C * H * B) ^ (1 / (1 - ν))
    have heq : 2 * c = 2 * α ^ ν * C * H * B := by dsimp [c]; ring
    rw [heq]
    dsimp [b]
    ring)

private theorem gapFactor_of_first_radius {xstar : E} (hI : I.Valid) {a : ℝ} (ha : 0 ≤ a)
    (hfirst : I.geom.qNorm (I.g I.x0) / (I.α * I.gamma1) ≤ a * I.distance xstar) :
    I.gapFactor xstar ≤ (1 / 2 + max (a ^ 2)
      ((2 * I.α * radiusConstant I.m I.θ) ^ 2 /
        (I.α ^ 2 - 2 * radiusConstant I.m I.θ ^ 2) ^ 2)) * I.distance xstar ^ 2 := by
  let R := I.distance xstar
  let C := radiusConstant I.m I.θ
  let b := 2 * I.α * C / (I.α ^ 2 - 2 * C ^ 2)
  have hR : 0 ≤ R := I.geom.pNorm_nonneg _
  have hC : 0 ≤ C := by linarith [I.radiusConstant_gt_two hI]
  have hα := I.alpha_pos hI
  have hb : 0 ≤ b := div_nonneg (by positivity) (I.radius_denom_pos hI).le
  have hsecond : 2 * I.α * C * R / (I.α ^ 2 - 2 * C ^ 2) = b * R := by dsimp [b]; ring
  have hbound : I.radiusBound xstar ≤ max a b * R := by
    unfold radiusBound
    apply max_le
    · exact hfirst.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hR)
    · exact hsecond.le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hR)
  have hbar : 0 ≤ I.radiusBound xstar := (div_nonneg (I.geom.qNorm_nonneg _)
    (mul_nonneg hα.le hI.gamma1_pos.le)).trans (le_max_left _ _)
  have hsq := (sq_le_sq₀ hbar (mul_nonneg (ha.trans (le_max_left _ _)) hR)).2 hbound
  have hmax : max a b ^ 2 = max (a ^ 2) (b ^ 2) := by
    rcases le_total a b with h | h
    · rw [max_eq_right h, max_eq_right ((sq_le_sq₀ ha hb).2 h)]
    · rw [max_eq_left h, max_eq_left ((sq_le_sq₀ hb ha).2 h)]
  rw [mul_pow, hmax] at hsq
  unfold gapFactor
  change R ^ 2 / 2 + I.radiusBound xstar ^ 2 ≤
    (1 / 2 + max (a ^ 2) ((2 * I.α * C) ^ 2 / (I.α ^ 2 - 2 * C ^ 2) ^ 2)) * R ^ 2
  have hb' : b ^ 2 = (2 * I.α * C) ^ 2 / (I.α ^ 2 - 2 * C ^ 2) ^ 2 := by
    simp only [b, div_pow]
  rw [← hb']
  exact (add_le_add_left hsq _).trans_eq (by ring)

noncomputable def uncalibratedGapFactor (xstar : E) (L H ν : ℝ) : ℝ :=
  1 / 2 + max (((L + H * I.gap xstar I.x0 ^ ν) / (I.α * I.gamma1)) ^ 2)
    ((2 * I.α * radiusConstant I.m I.θ) ^ 2 /
      (I.α ^ 2 - 2 * radiusConstant I.m I.θ ^ 2) ^ 2)

/-- The radius estimate for an arbitrary positive initial scale. -/
theorem uncalibrated_gap_factor_bound (hI : I.Valid) (hline : I.LineSmooth)
    (hconv : I.Supporting) {xstar : E} (hmin : I.Minimizer xstar) {L H ν : ℝ}
    (hL : 0 ≤ L) (hH : 0 ≤ H) (hLip : I.GapLipschitzOn xstar L H ν (I.ball xstar)) :
    I.gapFactor xstar ≤ I.uncalibratedGapFactor xstar L H ν * I.distance xstar ^ 2 := by
  let M := L + H * I.gap xstar I.x0 ^ ν
  have hM : 0 ≤ M := add_nonneg hL (mul_nonneg hH
    (Real.rpow_nonneg (I.gap_nonneg hmin I.x0) _))
  have hΓ := hI.gamma1_pos
  have hα := I.alpha_pos hI
  have h := I.boundedIterates hI hconv hmin
  have hx0 : I.x0 ∈ I.ball xstar := by simpa only [I.x_zero] using h.x_mem 0
  have hV := hLip I.x0 hx0 xstar h.star_mem
  rw [I.gradient_zero_at_minimizer hline hmin, sub_zero, show I.gap xstar xstar = 0 by simp [gap],
    max_eq_left (I.gap_nonneg hmin _)] at hV
  change I.geom.qNorm (I.g I.x0) ≤ M * I.distance xstar at hV
  change I.gapFactor xstar ≤ (1 / 2 + max ((M / (I.α * I.gamma1)) ^ 2)
    ((2 * I.α * radiusConstant I.m I.θ) ^ 2 /
      (I.α ^ 2 - 2 * radiusConstant I.m I.θ ^ 2) ^ 2)) * I.distance xstar ^ 2
  apply I.gapFactor_of_first_radius hI (div_nonneg hM (mul_nonneg hα.le hΓ.le))
  exact (div_le_div_of_nonneg_right hV (mul_nonneg hα.le hΓ.le)).trans_eq (by ring)

noncomputable def calibratedGapFactor : ℝ :=
  1 / 2 + max (4 / I.α ^ 2)
    ((2 * I.α * radiusConstant I.m I.θ) ^ 2 /
      (I.α ^ 2 - 2 * radiusConstant I.m I.θ ^ 2) ^ 2)

theorem calibratedGapFactor_nonneg : 0 ≤ I.calibratedGapFactor := by
  unfold calibratedGapFactor
  exact add_nonneg (by norm_num) ((by positivity : 0 ≤ 4 / I.α ^ 2).trans (le_max_left _ _))

private theorem initial_gap_le_gradient_distance (hconv : I.Supporting) (xstar : E) :
    I.gap xstar I.x0 ≤ I.geom.qNorm (I.g I.x0) * I.distance xstar := by
  have h := hconv I.x0 xstar
  have hp := I.pair_distance_lower (I.g I.x0) xstar
  change I.f I.x0 - I.f xstar ≤ _
  change -(I.geom.qNorm (I.g I.x0) * I.distance xstar) ≤
    I.geom.pair (I.g I.x0) (xstar - I.x0) at hp
  linarith only [h, hp]

theorem calibrated_gap_factor_bound (hI : I.Valid) (hline : I.LineSmooth)
    (hconv : I.Supporting) {xstar : E} (hmin : I.Minimizer xstar) {L H ν : ℝ}
    (hL : 0 ≤ L) (hH : 0 ≤ H) (hν : 0 ≤ ν)
    (hLip : I.GapLipschitzOn xstar L H ν (I.ball xstar))
    (hyes : I.Accepts I.gamma1) (hno : ¬ I.Accepts (I.gamma1 / 2)) :
    I.gapFactor xstar ≤ I.calibratedGapFactor * I.distance xstar ^ 2 := by
  let Δ := I.gap xstar I.x0
  let R := I.distance xstar
  let g := I.geom.qNorm (I.g I.x0)
  let α := I.α
  have hγ := hI.gamma1_pos
  have hg : 0 < g := lt_of_le_of_ne (I.geom.qNorm_nonneg _) (fun h =>
    hI.g0_ne ((I.geom.qNorm_zero_iff _).1 h.symm))
  have hα := I.alpha_pos hI
  have hα' : 0 < α := hα
  have hΔ : 0 ≤ Δ := I.gap_nonneg hmin _
  have hΓ := I.calibration_scale_bounds hI hline hconv hmin hL hH hν hLip hyes hno
  have hΔg : Δ ≤ g * R := I.initial_gap_le_gradient_distance hconv xstar
  have hΔp : 0 < Δ := by
    by_contra! h
    have he : Δ = 0 := le_antisymm h hΔ
    have hmin₀ : I.Minimizer I.x0 := by
      intro x
      change I.f I.x0 - I.f xstar = 0 at he
      linarith only [he, hmin x]
    exact hI.g0_ne (I.gradient_zero_at_minimizer hline hmin₀)
  have hρ : g / (α * I.gamma1) ≤ (2 / α) * R := by
    have hg2 := (div_le_iff₀ (show 0 < 2 * Δ by positivity)).1 hΓ.1
    have h := mul_le_mul_of_nonneg_left hΔg (show 0 ≤ 2 * I.gamma1 by positivity)
    have h' : g * g ≤ g * (2 * I.gamma1 * R) := by nlinarith only [hg2, h]
    have hf := le_of_mul_le_mul_left h' hg
    apply (div_le_iff₀ (by positivity)).2
    exact hf.trans_eq (by field_simp [hα.ne']; ring)
  have h := I.gapFactor_of_first_radius hI (show 0 ≤ 2 / α by positivity) hρ
  unfold calibratedGapFactor
  simpa only [div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using h

/-- Calibration removes the starting scale from the bound on the product. -/
theorem calibrated_initial_product_bound (hI : I.Valid) (hline : I.LineSmooth)
    (hconv : I.Supporting) {xstar : E} (hmin : I.Minimizer xstar) {L H ν : ℝ}
    (hL : 0 ≤ L) (hH : 0 ≤ H) (hν : 0 ≤ ν) (hν₁ : ν < 1)
    (hLip : I.GapLipschitzOn xstar L H ν (I.ball xstar))
    (hyes : I.Accepts I.gamma1) (hno : ¬ I.Accepts (I.gamma1 / 2)) :
    I.initialScale * I.gapFactor xstar ≤
      (I.α ^ 2 + 3 * I.α / Real.sqrt 2) * I.calibratedGapFactor *
        (2 * L * I.distance xstar ^ 2 +
          (2 * H * I.distance xstar ^ 2) ^ (1 / (1 - ν))) := by
  let Δ := I.gap xstar I.x0
  let M := L + H * Δ ^ ν
  let R := I.distance xstar
  let g := I.geom.qNorm (I.g I.x0)
  let α := I.α
  have hγ := hI.gamma1_pos
  have hα : 0 < α := I.alpha_pos hI
  have hR : 0 ≤ R := I.geom.pNorm_nonneg _
  have hΔ : 0 ≤ Δ := I.gap_nonneg hmin _
  have hM : 0 ≤ M := add_nonneg hL (mul_nonneg hH (Real.rpow_nonneg hΔ _))
  have hΓ := I.calibration_scale_bounds hI hline hconv hmin hL hH hν hLip hyes hno
  have hγlt : I.gamma1 < 2 * M := hΓ.2
  have hΔg : Δ ≤ g * R := I.initial_gap_le_gradient_distance hconv xstar
  have hB := I.calibrated_gap_factor_bound hI hline hconv hmin hL hH hν hLip hyes hno
  have hbound := I.boundedIterates hI hconv hmin
  have hx0 : I.x0 ∈ I.ball xstar := by simpa only [I.x_zero] using hbound.x_mem 0
  have htrial : I.calibrationTrial I.gamma1 = I.x 1 := by rw [I.x_one, I.y_one]; rfl
  have hgap1 : I.gap xstar (I.x 1) ≤ Δ := by
    have h : I.f (I.calibrationTrial I.gamma1) ≤ I.f I.x0 - g ^ 2 / (2 * I.gamma1) := hyes
    rw [htrial] at h
    have hdiv : 0 ≤ g ^ 2 / (2 * I.gamma1) := by have := hI.gamma1_pos; positivity
    change I.f (I.x 1) - I.f xstar ≤ I.f I.x0 - I.f xstar
    linarith only [h, hdiv]
  have hLip₁ := hLip (I.x 1) (hbound.x_mem 1) I.x0 hx0
  rw [max_eq_right hgap1] at hLip₁
  have hΓ' : I.initialScale ≤ (α ^ 2 + 3 * α / Real.sqrt 2) * M := by
    refine (I.first_scale_bound hI hM hLip₁).trans ?_
    have hn : α * (I.gamma1 + M) ≤ α * (3 * M) := mul_le_mul_of_nonneg_left
      (by linarith only [hγlt]) hα.le
    have hd := div_le_div_of_nonneg_right hn (Real.sqrt_nonneg 2)
    exact (add_le_add_left hd _).trans_eq (by ring)
  have hgLip := hLip I.x0 hx0 xstar hbound.star_mem
  rw [I.gradient_zero_at_minimizer hline hmin, sub_zero, show I.gap xstar xstar = 0 by simp [gap],
    max_eq_left hΔ] at hgLip
  change g ≤ M * R at hgLip
  have hΔM : Δ ≤ M * R ^ 2 := hΔg.trans ((mul_le_mul_of_nonneg_right hgLip hR).trans_eq (by ring))
  have hh : M * R ^ 2 ≤ L * R ^ 2 + (H * R ^ 2) * (M * R ^ 2) ^ ν := by
    have hp := Real.rpow_le_rpow hΔ hΔM hν
    calc
      _ = L * R ^ 2 + (H * R ^ 2) * Δ ^ ν := by unfold M; ring
      _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left hp (by positivity)) _
  have hMbound := scalarGronwall (show 0 ≤ M * R ^ 2 by positivity)
    (show 0 ≤ L * R ^ 2 by positivity) (show 0 ≤ H * R ^ 2 by positivity) hν hν₁ hh
  have hK := I.calibratedGapFactor_nonneg
  calc
    _ ≤ ((α ^ 2 + 3 * α / Real.sqrt 2) * M) * (I.calibratedGapFactor * R ^ 2) :=
      mul_le_mul hΓ' hB (by unfold gapFactor; positivity) (by positivity)
    _ = ((α ^ 2 + 3 * α / Real.sqrt 2) * I.calibratedGapFactor) * (M * R ^ 2) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hMbound (by positivity)).trans_eq (by
      change (α ^ 2 + 3 * α / Real.sqrt 2) * I.calibratedGapFactor *
          (2 * (L * R ^ 2) + (2 * (H * R ^ 2)) ^ (1 / (1 - ν))) =
        (α ^ 2 + 3 * α / Real.sqrt 2) * I.calibratedGapFactor *
          (2 * L * R ^ 2 + (2 * H * R ^ 2) ^ (1 / (1 - ν)))
      simp only [mul_assoc])

end Input
end A2ODA
