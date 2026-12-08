import A2ODA.Calibration
import A2ODA.LocalSmoothness

/-!
# Bounds on the calibrated initial regularization parameter
-/

open Set

namespace A2ODA
namespace Input

variable {E D : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup D] [Module ℝ D]
variable (I : Input E D)

noncomputable def calibrationTrial (γ : ℝ) : E :=
  I.x0 + (1 / γ) • I.geom.J (-I.g I.x0)

def Accepts (γ : ℝ) : Prop :=
  I.f (I.calibrationTrial γ) ≤ I.f I.x0 - I.geom.qNorm (I.g I.x0) ^ 2 / (2 * γ)

/-- The accepted trial and its rejected half give the two bounds from the paper. -/
theorem calibration_scale_bounds (hI : I.Valid) (hline : I.LineSmooth)
    (hconv : I.Supporting) {xstar : E} (hmin : I.Minimizer xstar) {L H ν : ℝ}
    (hL : 0 ≤ L) (hH : 0 ≤ H) (hν : 0 ≤ ν)
    (hLip : I.GapLipschitzOn xstar L H ν (I.ball xstar))
    (hyes : I.Accepts I.gamma1) (hno : ¬ I.Accepts (I.gamma1 / 2)) :
    I.geom.qNorm (I.g I.x0) ^ 2 / (2 * I.gap xstar I.x0) ≤ I.gamma1 ∧
      I.gamma1 < 2 * (L + H * I.gap xstar I.x0 ^ ν) := by
  classical
  let g := I.geom.qNorm (I.g I.x0)
  let Δ := I.gap xstar I.x0
  let γ := I.gamma1 / 2
  let M := L + H * Δ ^ ν
  let R := I.distance xstar
  have hg : 0 < g := lt_of_le_of_ne (I.geom.qNorm_nonneg _) (fun h =>
    hI.g0_ne ((I.geom.qNorm_zero_iff _).1 h.symm))
  have hγ : 0 < γ := by
    change 0 < I.gamma1 / 2
    exact div_pos hI.gamma1_pos (by norm_num)
  have hAcc : I.gap xstar (I.calibrationTrial I.gamma1) ≤ Δ - g ^ 2 / (2 * I.gamma1) := by
    change I.f (I.calibrationTrial I.gamma1) ≤ I.f I.x0 - g ^ 2 / (2 * I.gamma1) at hyes
    change I.f (I.calibrationTrial I.gamma1) - I.f xstar ≤
      I.f I.x0 - I.f xstar - g ^ 2 / (2 * I.gamma1)
    linarith only [hyes]
  obtain ⟨hΔ, hlower⟩ := calibration_lower_bound hI.gamma1_pos hg
    (I.gap_nonneg hmin _) hAcc
  refine ⟨hlower, ?_⟩
  change I.gamma1 < 2 * M
  by_contra! hlarge
  have hMγ : M ≤ γ := (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    (by simpa only [mul_comm M 2] using hlarge)
  have hM : 0 ≤ M := add_nonneg hL (mul_nonneg hH (Real.rpow_nonneg hΔ.le _))
  let v : E := -((1 / g) • I.geom.J (-I.g I.x0))
  have hv : I.geom.pNorm v = 1 := by
    unfold v
    rw [I.geom.pNorm_neg, I.geom.pNorm_smul, I.geom.J_norm, I.geom.qNorm_neg]
    change |1 / g| * g = 1
    rw [abs_of_pos (by positivity)]
    field_simp
  have hp : I.geom.pair (I.g I.x0) v = g := by
    have h := I.geom.J_pair (-I.g I.x0)
    simp only [map_neg, LinearMap.neg_apply, I.geom.qNorm_neg] at h
    change -I.geom.pair (I.g I.x0) (I.geom.J (-I.g I.x0)) = g ^ 2 at h
    unfold v
    rw [map_neg, map_smul, smul_eq_mul, ← mul_neg, h]
    field_simp
    <;> ring
  have hgapR : Δ ≤ g * R := by
    have h := hconv I.x0 xstar
    have hpair := I.pair_distance_lower (I.g I.x0) xstar
    dsimp [Δ, gap]
    linarith only [h, hpair]
  let T := g / γ
  have hT : 0 < T := by positivity
  have hlen : T ≤ 4 * R := by
    have hfirst : T ≤ 4 * Δ / g := by
      apply (le_div_iff₀ hg).2
      change g / γ * g ≤ 4 * Δ
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ hγ).2
      have h := (div_le_iff₀ (show 0 < 2 * Δ by positivity)).1 hlower
      dsimp [γ]
      nlinarith only [h]
    exact hfirst.trans ((div_le_iff₀ hg).2 (by nlinarith only [hgapR]))
  have hmem {t : ℝ} (ht : t ∈ Icc 0 T) : I.x0 - t • v ∈ I.ball xstar := by
    change I.geom.pNorm (I.x0 - t • v - I.x0) ≤ I.α * I.radiusBound xstar
    rw [show I.x0 - t • v - I.x0 = -(t • v) by abel,
      I.geom.pNorm_neg, I.geom.pNorm_smul, abs_of_nonneg ht.1, hv, mul_one]
    exact ht.2.trans (hlen.trans (I.four_distance_le_radius hI xstar))
  have hstep : M * T ≤ g := by
    calc
      _ ≤ γ * T := mul_le_mul_of_nonneg_right hMγ hT.le
      _ = _ := by dsimp [T]; field_simp
  have hinitial : -(I.geom.pair (I.g (I.x0 - (0 : ℝ) • v)) v) = -g := by
    simpa only [zero_smul, sub_zero, hp]
  have hloc : ∀ t ∈ Icc 0 T, I.gap xstar (I.x0 - t • v) ≤
      I.gap xstar (I.x0 - (0 : ℝ) • v) →
      -(I.geom.pair (I.g (I.x0 - t • v)) v) ≤ -g + M * t := by
    intro t ht hlevel
    have hbase : I.x0 ∈ I.ball xstar := (I.boundedIterates hI hconv hmin).x_mem 0
    have h := I.gap_ray_estimate hLip hH hν hΔ.le hbase (hmem ht)
      hv ht.1 (le_refl Δ) (by simpa only [zero_smul, sub_zero] using hlevel) hmin
    rw [hp] at h
    exact h
  have hdesc := localized_descent hg hM hT hstep (I.gap_ray_derivative_cont hline I.x0 v)
    (I.gap_ray_derivative hline I.x0 v xstar) hinitial hloc T ⟨hT.le, le_rfl⟩
  have htrial : I.calibrationTrial γ = I.x0 - T • v := by
    unfold calibrationTrial v
    rw [smul_neg, sub_neg_eq_add, smul_smul]
    have h : T * (1 / g) = 1 / γ := by dsimp [T]; field_simp; ring
    rw [h]
  have hsq : M * T ^ 2 ≤ g * T := by
    nlinarith only [mul_le_mul_of_nonneg_right hstep hT.le]
  have hprod : g * T = g ^ 2 / γ := by dsimp [T]; ring
  apply hno
  change I.f (I.calibrationTrial γ) ≤ I.f I.x0 - g ^ 2 / (2 * γ)
  rw [htrial]
  simp only [gap, zero_smul, sub_zero] at hdesc
  have hfinal : I.f (I.x0 - T • v) ≤ I.f I.x0 - (g * T) / 2 := by
    apply (sub_le_sub_iff_right (I.f xstar)).1
    refine hdesc.trans ?_
    calc
      _ ≤ I.f I.x0 - I.f xstar - g * T + g * T / 2 :=
        add_le_add_left (div_le_div_of_nonneg_right hsq (by norm_num)) _
      _ = _ := by ring
  rw [hprod, div_div, mul_comm γ 2] at hfinal
  exact hfinal

/-- The sufficient-decrease test is eventually accepted on the doubling
grid and eventually rejected on the halving grid. -/
theorem calibration_search_terminates (hline : I.LineSmooth)
    {xstar : E} (hmin : I.Minimizer xstar) (hg0 : I.g I.x0 ≠ 0)
    {initial : ℝ} (hinit : 0 < initial) :
    ∃ γ, Calibrates I.Accepts initial γ ∧ 0 < γ ∧ I.Accepts γ ∧ ¬ I.Accepts (γ / 2) := by
  let g := I.geom.qNorm (I.g I.x0)
  let Δ := I.gap xstar I.x0
  let v := I.geom.J (-I.g I.x0)
  have hg : 0 < g := lt_of_le_of_ne (I.geom.qNorm_nonneg _) (fun h =>
    hg0 ((I.geom.qNorm_zero_iff _).1 h.symm))
  have hΔ : 0 ≤ Δ := I.gap_nonneg hmin _
  let f (t : ℝ) := I.f (I.x0 + t • v) + (g ^ 2 / 2) * t
  let d (t : ℝ) := I.geom.pair (I.g (I.x0 + t • v)) v + g ^ 2 / 2
  have hd (t : ℝ) : HasDerivAt f (d t) t := by
    have h := (hline.hasDeriv I.x0 v t).add ((hasDerivAt_id t).const_mul (g ^ 2 / 2))
    simpa only [f, d, id_eq, mul_one] using h
  have hc : Continuous d := (hline.continuous I.x0 v).add continuous_const
  have hpair := I.geom.J_pair (-I.g I.x0)
  simp only [map_neg, LinearMap.neg_apply, I.geom.qNorm_neg, ← show g = _ by rfl] at hpair
  have hd0 : d 0 < 0 := by
    change -(I.geom.pair (I.g I.x0) v) = g ^ 2 at hpair
    simp only [d, zero_smul, add_zero]
    have hp : 0 < g ^ 2 := by positivity
    linarith only [hpair, hp]
  obtain ⟨ε, hε, hsmall⟩ := initial_strict_descent zero_lt_one hc hd0 hd
  let lo := g ^ 2 / (2 * (Δ + 1))
  have hlo : 0 < lo := by positivity
  refine calibration_terminates (lo := lo) (hi := 1 / ε) hinit hlo ?_ ?_
  · intro γ hγ hsmallγ hacc
    have h := hmin (I.calibrationTrial γ)
    change I.f (I.calibrationTrial γ) ≤ I.f I.x0 - g ^ 2 / (2 * γ) at hacc
    have hLe : g ^ 2 / (2 * γ) ≤ Δ := by
      change g ^ 2 / (2 * γ) ≤ I.f I.x0 - I.f xstar
      linarith only [hacc, h]
    have hBad : Δ + 1 < g ^ 2 / (2 * γ) := by
      have h := (lt_div_iff₀ (show 0 < 2 * (Δ + 1) by positivity)).1 hsmallγ
      exact (lt_div_iff₀ (show 0 < 2 * γ by positivity)).2 (by nlinarith only [h])
    linarith only [hLe, hBad]
  · intro γ hγε
    have hγ : 0 < γ := (div_pos (show (0 : ℝ) < 1 by norm_num) hε.1).trans_le hγε
    have hlen : 1 / γ ≤ ε := by
      have h := (div_le_iff₀ hε.1).1 hγε
      exact (div_le_iff₀ hγ).2 (by simpa only [mul_comm γ ε] using h)
    have hf := hsmall (1 / γ) ⟨by positivity, hlen⟩
    simp only [f, zero_smul, add_zero, mul_zero] at hf
    change I.f (I.x0 + (1 / γ) • v) ≤ I.f I.x0 - g ^ 2 / (2 * γ)
    rw [show g ^ 2 / (2 * γ) = g ^ 2 / 2 * (1 / γ) by ring]
    linarith only [hf]

end Input
end A2ODA
