import A2ODA.Differentiable
import A2ODA.ExactRates
import A2ODA.InitialEstimates

/-!
# A²ODA convergence under the paper's assumptions
-/

open Set
open scoped ENNReal

namespace A2ODA

structure ObjectiveAssumptions {n : ℕ} (I : Input (Vec n) (Vec n)) (xstar : Vec n) (ν : ℝ) : Prop where
  convex : ConvexOn ℝ univ I.f
  derivative : ∀ x, HasFDerivAt I.f (gradientFunctional (I.g x)) x
  continuousGradient : Continuous I.g
  minimum : I.Minimizer xstar
  exponent_nonneg : 0 ≤ ν
  exponent_lt_one : ν < 1
  localCocoercive : ∀ s : Set (Vec n), IsCompact s → Convex ℝ s →
    ∃ L H : ℝ, 0 ≤ L ∧ 0 ≤ H ∧ I.CocoerciveOn xstar L H ν s

noncomputable def paperRate {E D : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup D] [Module ℝ D] (I : Input E D) (xstar : E)
    (q ra L H ν : ℝ) (T : ℕ) : ℝ :=
  let B := I.gapFactor xstar
  let Γ₀ := I.initialScale
  let Γ₁ := I.scaleFactor q ra
  2 * I.m ^ I.m * Γ₀ * B / (T : ℝ) ^ I.m +
    (2 : ℝ) ^ I.m * I.m ^ (2 * I.m) * Γ₁ * L * B / (T : ℝ) ^ rateDecay q +
    ((2 : ℝ) ^ (I.m * (1 + ν)) * I.m ^ (2 * I.m) * Γ₁ * H *
      powerTailConstant q (I.m * (1 - ν) - 2) * B) ^ (1 / (1 - ν)) * enhancedRate I.m ν q T

/-- Algorithm 1 satisfies the finite-horizon envelope bound and the
explicit three-term rate for every horizon in the paper. -/
theorem a2oda_convergence {n : ℕ} {p q : ℝ≥0∞}
    (hpq : p.HolderConjugate q) (hqFinite : q ≠ ⊤)
    (I : Input (Vec n) (Vec n)) (hgeom : I.geom = coordinateGeometry n hpq hqFinite)
    (hI : I.Valid) {xstar : Vec n} {ν ra : ℝ} (hra : 8 < ra)
    (hObj : ObjectiveAssumptions I xstar ν) :
    ∃ L H : ℝ, 0 ≤ L ∧ 0 ≤ H ∧ I.CocoerciveOn xstar L H ν (I.ball xstar) ∧
      (∀ T : ℕ, 1 ≤ T → I.gap xstar (I.x T) ≤ I.gapFactor xstar *
        regularizationEnvelope I.m q.toReal L H ν I.initialScale (I.scaleFactor q.toReal ra)
          (fun k => I.gap xstar (I.x k)) T / I.A T) ∧
      ∀ T : ℕ, 2 ≤ T → I.gap xstar (I.x T) ≤ paperRate I xstar q.toReal ra L H ν T := by
  have hline := lineSmooth_of_fderiv hpq hqFinite I hgeom hObj.derivative hObj.continuousGradient
  have hconv := supporting_of_convex_line I hline hObj.convex
  obtain ⟨L, H, hL, hH, hco⟩ := hObj.localCocoercive (I.ball xstar)
    (coordinate_ball_compact hpq hqFinite I hgeom xstar) (coordinate_ball_convex hpq hqFinite I hgeom xstar)
  refine ⟨L, H, hL, hH, hco, ?_, ?_⟩
  · intro T hT
    exact coordinate_finite_time_bound hpq hqFinite I hgeom hI hconv hObj.minimum hra hL hH hco hT
  · intro T hT
    have hT' : 1 ≤ T := by omega
    have hΓ₀ : 0 ≤ I.initialScale := (I.gamma_pos hI 0).le.trans (le_max_left _ _)
    have hr : 0 ≤ ra := by linarith
    have hΓ₁ : 0 ≤ I.scaleFactor q.toReal ra := hr.trans (le_max_left _ _)
    have hB : 0 ≤ I.gapFactor xstar := by unfold Input.gapFactor; positivity
    exact exact_paper_rate_of_weight_bound hI.m_ge hB hΓ₀ hΓ₁ hL hH
      hObj.exponent_nonneg hObj.exponent_lt_one hT'
      (coordinate_explicit_time_bound hpq hqFinite I hgeom hI hconv hObj.minimum hra hL hH
        hObj.exponent_nonneg hObj.exponent_lt_one hco hT')

noncomputable def calibratedPaperRate {E D : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup D] [Module ℝ D] (I : Input E D) (xstar : E)
    (q ra L H ν : ℝ) (T : ℕ) : ℝ :=
  let R := I.distance xstar
  let B := I.calibratedGapFactor
  let Γ₁ := I.scaleFactor q ra
  2 * I.m ^ I.m / (T : ℝ) ^ I.m *
    (I.α ^ 2 + 3 * I.α / Real.sqrt 2) * B *
    (2 * L * R ^ 2 + (2 * H * R ^ 2) ^ (1 / (1 - ν))) +
    (2 : ℝ) ^ I.m * I.m ^ (2 * I.m) * Γ₁ / (T : ℝ) ^ rateDecay q * B * L * R ^ 2 +
    ((2 : ℝ) ^ (I.m * (1 + ν)) * I.m ^ (2 * I.m) * Γ₁ *
      powerTailConstant q (I.m * (1 - ν) - 2) * B) ^ (1 / (1 - ν)) *
    (H * R ^ 2) ^ (1 / (1 - ν)) * enhancedRate I.m ν q T

/-- The explicit rate after calibration, with no initial-scale factor. -/
theorem a2oda_calibrated_rate {n : ℕ} {p q : ℝ≥0∞}
    (hpq : p.HolderConjugate q) (hqFinite : q ≠ ⊤)
    (I : Input (Vec n) (Vec n)) (hgeom : I.geom = coordinateGeometry n hpq hqFinite)
    (hI : I.Valid) {xstar : Vec n} {ν ra : ℝ} (hra : 8 < ra)
    (hObj : ObjectiveAssumptions I xstar ν)
    (hyes : I.Accepts I.gamma1) (hno : ¬ I.Accepts (I.gamma1 / 2)) :
    ∃ L H : ℝ, 0 ≤ L ∧ 0 ≤ H ∧ I.CocoerciveOn xstar L H ν (I.ball xstar) ∧
      ∀ T : ℕ, 2 ≤ T → I.gap xstar (I.x T) ≤ calibratedPaperRate I xstar q.toReal ra L H ν T := by
  have hline := lineSmooth_of_fderiv hpq hqFinite I hgeom hObj.derivative hObj.continuousGradient
  have hconv := supporting_of_convex_line I hline hObj.convex
  obtain ⟨L, H, hL, hH, hc, _, hrate⟩ := a2oda_convergence hpq hqFinite I hgeom hI hra hObj
  have hLip := I.gapLipschitz_of_cocoercive hObj.minimum hL hH hc
  have hinit := I.calibrated_initial_product_bound hI hline hconv hObj.minimum hL hH
    hObj.exponent_nonneg hObj.exponent_lt_one hLip hyes hno
  have hB := I.calibrated_gap_factor_bound hI hline hconv hObj.minimum hL hH
    hObj.exponent_nonneg hLip hyes hno
  have hBgap : 0 ≤ I.gapFactor xstar := by unfold Input.gapFactor; positivity
  have hΓ : 0 ≤ I.scaleFactor q.toReal ra := (show 0 ≤ ra by linarith).trans (le_max_left _ _)
  have hm : 0 ≤ I.m := by linarith [hI.m_ge]
  have hs : 0 ≤ 1 / (1 - ν) := one_div_nonneg.mpr (sub_nonneg.mpr hObj.exponent_lt_one.le)
  refine ⟨L, H, hL, hH, hc, fun T hT => (hrate T hT).trans ?_⟩
  let Q := q.toReal
  let K := powerTailConstant Q (I.m * (1 - ν) - 2)
  have hK : 0 ≤ K := by unfold K powerTailConstant; split <;> positivity
  have hbase : 0 ≤ powerTailFactor Q (I.m * (1 - ν) - 2) T := by
    unfold powerTailFactor
    split
    · norm_num
    · split
      · exact Real.rpow_nonneg (Real.log_nonneg
          (by exact_mod_cast (show 1 ≤ T by omega))) _
      · positivity
  have htime : 0 ≤ enhancedRate I.m ν Q T :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hbase _)
  let a := 2 * I.m ^ I.m / (T : ℝ) ^ I.m
  let b := (2 : ℝ) ^ I.m * I.m ^ (2 * I.m) * I.scaleFactor Q ra / (T : ℝ) ^ rateDecay Q
  let c := (2 : ℝ) ^ (I.m * (1 + ν)) * I.m ^ (2 * I.m) * I.scaleFactor Q ra * K
  let B := I.gapFactor xstar
  let R := I.distance xstar
  let D := I.calibratedGapFactor
  let u := 1 / (1 - ν)
  let w := enhancedRate I.m ν Q T
  have hcp : 0 ≤ c := by dsimp [c]; positivity
  have hD : 0 ≤ D := I.calibratedGapFactor_nonneg
  have hfirst := mul_le_mul_of_nonneg_left hinit (show 0 ≤ a by dsimp [a]; positivity)
  have hsecond := mul_le_mul_of_nonneg_left hB (show 0 ≤ b * L by dsimp [b]; positivity)
  have hthird := mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (show 0 ≤ c * H * B by positivity)
      (mul_le_mul_of_nonneg_left hB (show 0 ≤ c * H by positivity)) hs) htime
  calc
    _ = a * (I.initialScale * B) + (b * L) * B + (c * H * B) ^ u * w := by
      unfold paperRate
      dsimp [a, b, c, B, K, Q, u, w]
      have heq : (2 : ℝ) ^ (I.m * (1 + ν)) * I.m ^ (2 * I.m) * I.scaleFactor q.toReal ra * H *
          powerTailConstant q.toReal (I.m * (1 - ν) - 2) * I.gapFactor xstar =
        (2 : ℝ) ^ (I.m * (1 + ν)) * I.m ^ (2 * I.m) * I.scaleFactor q.toReal ra *
          powerTailConstant q.toReal (I.m * (1 - ν) - 2) * H * I.gapFactor xstar := by ring
      rw [heq]
      ring
    _ ≤ _ := add_le_add (add_le_add hfirst hsecond) hthird
    _ = _ := by
      unfold calibratedPaperRate
      change a * _ + (b * L) * (D * R ^ 2) + (c * H * (D * R ^ 2)) ^ u * w =
        a * _ * D * _ + b * D * L * R ^ 2 + (c * D) ^ u * (H * R ^ 2) ^ u * w
      rw [show c * H * (D * R ^ 2) = (c * D) * (H * R ^ 2) by ring,
        Real.mul_rpow (by positivity : 0 ≤ c * D) (by positivity : 0 ≤ H * R ^ 2)]
      ring

end A2ODA
