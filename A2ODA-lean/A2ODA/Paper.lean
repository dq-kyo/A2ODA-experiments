import A2ODA.Descent
import A2ODA.Model
import A2ODA.RateConvergence
import A2ODA.ScaleBounds

/-!
# Convergence theorem for Algorithm 1

The local constants are taken on the invariant ball from the boundedness
theorem. The results are stated for every positive integer horizon.
-/

open scoped ENNReal

namespace A2ODA
namespace Input

variable {E D : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup D] [Module ℝ D]
variable (I : Input E D)

def CocoerciveOn (xstar : E) (L H ν : ℝ) (s : Set E) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, I.geom.qNorm (I.g y - I.g x) ^ 2 ≤
    2 * (L + H * (max (I.gap xstar x) (I.gap xstar y)) ^ ν) * I.bregman x y

noncomputable def initialScale : ℝ := max (I.gamma 1) (I.gamma 2)

noncomputable def largeScaleFactor (q ra : ℝ) : ℝ :=
  (4 + 1 / descentThreshold q ra) * (1 + I.α) ^ 2

noncomputable def scaleFactor (q ra : ℝ) : ℝ := max ra (I.largeScaleFactor q ra)

noncomputable def gapFactor (xstar : E) : ℝ := I.distance xstar ^ 2 / 2 + I.radiusBound xstar ^ 2

theorem hweight_eq (k : ℕ) : I.hweight k = normalizedWeight I.m k := by
  unfold hweight normalizedWeight weight
  rw [I.A_eq_cumulativeWeight]

/-- The finite-time bound in the convergence theorem, for a geometry with the
two dual-potential expansions. -/
theorem finite_time_bound (hI : I.Valid) (hconv : I.Supporting)
    {xstar : E} (hmin : I.Minimizer xstar) {q ra L H ν : ℝ} (hq : 1 ≤ q) (hra : 8 < ra)
    (hL : 0 ≤ L) (hH : 0 ≤ H) (hco : I.CocoerciveOn xstar L H ν (I.ball xstar))
    (hSmooth : 2 ≤ q → ∀ u v, I.dualEnergy (u + v) ≤
      I.dualEnergy u + I.geom.pair v (I.geom.J u) + (q - 1) * I.dualEnergy v)
    (hRelaxed : q < 2 → ∀ u v c, 0 < c → c < 1 → c * I.dualEnergy (u + v) ≤
      I.dualEnergy u + I.geom.pair v (I.geom.J u) +
        (1 + (2 : ℝ) ^ (2 / rateExponent q) * c /
          (1 - c ^ rateExponent q) ^ (1 / rateExponent q)) * I.dualEnergy v)
    {T : ℕ} (hT : 1 ≤ T) :
    I.gap xstar (I.x T) ≤ I.gapFactor xstar *
      regularizationEnvelope I.m q L H ν I.initialScale (I.scaleFactor q ra)
        (fun k => I.gap xstar (I.x k)) T / I.A T := by
  let gap (k : ℕ) := I.gap xstar (I.x k)
  let M := objectiveGapCurvature L H ν gap
  let u (k : ℕ) := normalizedWeight I.m k * M k
  have hM (k : ℕ) : 0 ≤ M k :=
    add_nonneg hL (mul_nonneg hH (Real.rpow_nonneg
      ((I.gap_nonneg hmin _).trans (le_max_left _ _)) _))
  have hu (k : ℕ) : 0 ≤ u k := mul_nonneg (normalizedWeight_nonneg hI.m_ge _) (hM k)
  have hra' : 0 < ra := by linarith
  have hΓ₀ : 0 ≤ I.initialScale := (I.gamma_pos hI 0).le.trans (le_max_left _ _)
  have hΓ₁ : 0 ≤ I.scaleFactor q ra := hra'.le.trans (le_max_left _ _)
  have hbase : I.gamma 2 ≤ I.initialScale := le_max_right _ _
  have ha := descentThreshold_pos hq hra
  have hbound := I.boundedIterates hI hconv hmin
  apply I.finite_gap_of_step_bounds hI hconv hmin hq hΓ₀ hΓ₁ hu hbase _ hT
  intro k hk
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j + 1 := ⟨k - 1, by omega⟩
  have hj : j ≠ 0 := by omega
  have hxy := hco (I.x j) (hbound.x_mem j) (I.x (j + 1)) (hbound.x_mem (j + 1))
  have hyx := hco (I.x (j + 1)) (hbound.x_mem (j + 1)) (I.x j) (hbound.x_mem j)
  have hxy' : I.geom.qNorm (I.g (I.x (j + 1)) - I.g (I.x j)) ^ 2 ≤
      2 * M (j + 1) * I.bregman (I.x j) (I.x (j + 1)) := by
    simpa only [M, objectiveGapCurvature, Nat.add_sub_cancel, gap] using hxy
  have hyx' : I.geom.qNorm (I.g (I.x j) - I.g (I.x (j + 1))) ^ 2 ≤
      2 * M (j + 1) * I.bregman (I.x (j + 1)) (I.x j) := by
    simpa only [M, objectiveGapCurvature, Nat.add_sub_cancel, gap,
      max_comm (I.gap xstar (I.x j))] using hyx
  have hLap := I.lipschitz_of_cocoercive _ _ (hM (j + 1)) hxy' hyx'
  by_cases hsmall : I.localCurvature (j + 1) ≤ descentThreshold q ra * I.gamma (j + 1)
  · left
    refine (I.scale_le_of_small_curvature hI hconv hq hra j hj hxy' hsmall hSmooth hRelaxed).trans ?_
    apply pairRateNorm_mono_nonneg hq (I.gamma_pos hI j).le
      (mul_nonneg hra'.le (I.localCurvature_nonneg hI j)) le_rfl
    have hcurv : I.localCurvature (j + 1) ≤ u (j + 1) := by
      simpa only [u, ← I.hweight_eq] using I.localCurvature_le hI j (hM (j + 1)) hxy'
    exact mul_le_mul (le_max_left _ _) hcurv (I.localCurvature_nonneg hI j) hΓ₁
  · right
    have h := I.scale_le_of_large_curvature hI hconv j hj ha (hM (j + 1)) hxy' hLap
      (lt_of_not_ge hsmall)
    have h' : I.gamma (j + 2) ≤ I.largeScaleFactor q ra * u (j + 1) := by
      simpa only [largeScaleFactor, u, ← I.hweight_eq] using h
    exact h'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hu (j + 1)))

end Input

/-- The finite-time convergence theorem for actual finite-dimensional
`p`-norm geometry, including the case `p = ∞`. -/
theorem coordinate_finite_time_bound {n : ℕ} {p q : ℝ≥0∞}
    (hpq : p.HolderConjugate q) (hqFinite : q ≠ ⊤)
    (I : Input (Vec n) (Vec n)) (hgeom : I.geom = coordinateGeometry n hpq hqFinite)
    (hI : I.Valid) (hconv : I.Supporting) {xstar : Vec n} (hmin : I.Minimizer xstar)
    {ra L H ν : ℝ} (hra : 8 < ra) (hL : 0 ≤ L) (hH : 0 ≤ H)
    (hco : I.CocoerciveOn xstar L H ν (I.ball xstar)) {T : ℕ} (hT : 1 ≤ T) :
    I.gap xstar (I.x T) ≤ I.gapFactor xstar *
      regularizationEnvelope I.m q.toReal L H ν I.initialScale (I.scaleFactor q.toReal ra)
        (fun k => I.gap xstar (I.x k)) T / I.A T := by
  letI : p.HolderConjugate q := hpq
  have hq : 1 ≤ q := ENNReal.HolderConjugate.one_le q p
  have hqr : (1 : ℝ) ≤ q.toReal := by
    simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hqFinite).2 hq
  apply I.finite_time_bound hI hconv hmin hqr hra hL hH hco _ _ hT
  · intro hq₂ u v
    simpa only [Input.dualEnergy, hgeom, coordinateGeometry, pairingLinear_apply, pairing_comm v] using
      dualPotential_smooth hq₂ u v
  · intro hq₂ u v c hc0 hc1
    have hpos : 1 ≤ q.toReal := hqr
    rcases eq_or_lt_of_le hpos with heq | hlt
    · have hq1 : q = 1 := (ENNReal.toReal_eq_toReal hqFinite ENNReal.one_ne_top).1
        (by simpa using heq.symm)
      subst q
      have h := dualPotential_one_expansion u v hc0.le hc1
      norm_num [Input.dualEnergy, hgeom, coordinateGeometry, pairingLinear_apply, pairing_comm v,
        dualPotential, rateExponent, Real.rpow_two] at h ⊢
      exact h
    · simpa only [Input.dualEnergy, hgeom, coordinateGeometry, pairingLinear_apply, pairing_comm v,
        dualPotential, rateExponent] using dualPotential_relaxed_of_one_lt hlt hq₂ u v hc0 hc1

/-- Substituting the explicit power-sum estimates into the finite-time
bound, with the constants in terms of the weight lemma. -/
theorem coordinate_explicit_time_bound {n : ℕ} {p q : ℝ≥0∞}
    (hpq : p.HolderConjugate q) (hqFinite : q ≠ ⊤)
    (I : Input (Vec n) (Vec n)) (hgeom : I.geom = coordinateGeometry n hpq hqFinite)
    (hI : I.Valid) (hconv : I.Supporting) {xstar : Vec n} (hmin : I.Minimizer xstar)
    {ra L H ν : ℝ} (hra : 8 < ra) (hL : 0 ≤ L) (hH : 0 ≤ H) (hν : 0 ≤ ν) (hν₁ : ν < 1)
    (hco : I.CocoerciveOn xstar L H ν (I.ball xstar)) {T : ℕ} (hT : 1 ≤ T) :
    I.gap xstar (I.x T) ≤
      I.gapFactor xstar / (weightLowerConstant I.m * (T : ℝ) ^ I.m) *
      (2 * I.initialScale +
        2 * I.scaleFactor q.toReal ra * L *
          (normalizedWeightUpperConstant I.m * (T : ℝ) ^ (I.m - 2 + rateShift q.toReal)) +
        (2 * I.scaleFactor q.toReal ra * H * I.gapFactor xstar ^ ν *
          ((normalizedWeightUpperConstant I.m * ((2 : ℝ) ^ I.m / weightLowerConstant I.m) ^ ν) *
            (powerTailConstant q.toReal (I.m * (1 - ν) - 2) *
              powerTailFactor q.toReal (I.m * (1 - ν) - 2) T))) ^ (1 / (1 - ν))) := by
  letI : p.HolderConjugate q := hpq
  have hq : 1 ≤ q := ENNReal.HolderConjugate.one_le q p
  have hqr : (1 : ℝ) ≤ q.toReal := by
    simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hqFinite).2 hq
  have hΓ₀ : 0 ≤ I.initialScale := (I.gamma_pos hI 0).le.trans (le_max_left _ _)
  have hr : 0 ≤ ra := by linarith
  have hΓ₁ : 0 ≤ I.scaleFactor q.toReal ra := hr.trans (le_max_left _ _)
  have hB : 0 ≤ I.gapFactor xstar := by unfold Input.gapFactor; positivity
  let G := regularizationEnvelope I.m q.toReal L H ν I.initialScale (I.scaleFactor q.toReal ra)
    (fun k => I.gap xstar (I.x k))
  have hG₀ : 0 ≤ G T := regularizationEnvelope_nonneg hΓ₀ hΓ₁ _ _
  have hfinite (k : ℕ) (hk : 1 ≤ k) :
      I.gap xstar (I.x k) ≤ I.gapFactor xstar * G k / I.A k :=
    coordinate_finite_time_bound hpq hqFinite I hgeom hI hconv hmin hra hL hH hco hk
  have hbound := regularizationEnvelope_explicit hI.m_ge hqr hL hH hν hν₁
    hΓ₀ hΓ₁ hB (fun k => I.gap_nonneg hmin (I.x k)) (fun k hk => by
      rw [← I.A_eq_cumulativeWeight]; exact hfinite k hk) hT
  have hdenom : 0 < weightLowerConstant I.m * (T : ℝ) ^ I.m := by
    have hpos := weightLowerConstant_pos hI.m_ge
    have hT' : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
    positivity
  have hA := (cumulativeWeight_compare hI.m_ge T).1
  rw [← I.A_eq_cumulativeWeight] at hA
  apply (hfinite T hT).trans
  apply (div_le_div_of_nonneg_left (mul_nonneg hB hG₀) hdenom hA).trans
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_left hbound (div_nonneg hB hdenom.le)

end A2ODA
