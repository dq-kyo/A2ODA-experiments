import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scalar certificates in the convergence proof

These lemmas separate the algebra in the estimates from the geometry and the
definition of the iterates. We use the notation of the paper in their statements.
-/

namespace A2ODA

/-- The two orientations of the cocoercivity inequality imply the corresponding
Lipschitz bound when the sum of the two Bregman divergences is bounded by the
product of the dual and primal distances. -/
theorem lipschitz_of_two_cocoercive {g d M Dxy Dyx : ℝ}
    (hg : 0 ≤ g) (hM : 0 ≤ M)
    (hxy : g ^ 2 ≤ 2 * M * Dxy) (hyx : g ^ 2 ≤ 2 * M * Dyx)
    (hsum : Dxy + Dyx ≤ g * d) (hd : 0 ≤ d) :
    g ≤ M * d := by
  by_cases hz : g = 0
  · rw [hz]
    positivity
  · have hpos : 0 < g := lt_of_le_of_ne hg (Ne.symm hz)
    have hprod := mul_le_mul_of_nonneg_left hsum hM
    have hsq : g * g ≤ g * (M * d) := by nlinarith
    exact le_of_mul_le_mul_left hsq hpos

/-- The affine lower model, Young's inequality, and the Lyapunov certificate
give the finite-horizon objective-gap bound (paper, eq. (convex-adaptive-rate)). -/
theorem finite_gap_of_certificate {Δ A χ s R γ ρ ρbar G : ℝ}
    (hA : 0 < A) (hγ : 0 < γ) (hρ : 0 ≤ ρ) (hradius : ρ ≤ ρbar)
    (hscale : γ ≤ G)
    (hmodel : A * Δ ≤ χ + s * R)
    (hcertificate : χ + s ^ 2 / (2 * γ) ≤ ρ ^ 2 * γ) :
    Δ ≤ (R ^ 2 / 2 + ρbar ^ 2) * G / A := by
  have hsq : 0 ≤ (s - γ * R) ^ 2 := sq_nonneg _
  have hYoung : s * R ≤ s ^ 2 / (2 * γ) + γ * R ^ 2 / 2 := by
    calc
      s * R ≤ (s ^ 2 + γ ^ 2 * R ^ 2) / (2 * γ) :=
        (le_div_iff₀ (by positivity)).2 (by nlinarith)
      _ = s ^ 2 / (2 * γ) + γ * R ^ 2 / 2 := by
        field_simp
        ring
  have hradiusSq : ρ ^ 2 ≤ ρbar ^ 2 := by
    gcongr
  have hB : 0 ≤ R ^ 2 / 2 + ρbar ^ 2 := by positivity
  apply (le_div_iff₀ hA).2
  calc
    Δ * A = A * Δ := mul_comm _ _
    _ ≤ χ + s * R := hmodel
    _ ≤ χ + s ^ 2 / (2 * γ) + γ * R ^ 2 / 2 := by linarith
    _ ≤ ρ ^ 2 * γ + γ * R ^ 2 / 2 := by linarith
    _ ≤ ρbar ^ 2 * γ + γ * R ^ 2 / 2 :=
      add_le_add_right (mul_le_mul_of_nonneg_right hradiusSq hγ.le) _
    _ = (R ^ 2 / 2 + ρbar ^ 2) * γ := by ring
    _ ≤ (R ^ 2 / 2 + ρbar ^ 2) * G := mul_le_mul_of_nonneg_left hscale hB

/-- Algebra in the one-step Lyapunov identity. The two affine terms represent
the current and the prediction gradient paired with the displacement. -/
theorem lyapunov_increment {χ χprev Vprev Vpred Vcurr γ η dotCurrent dotPred
    lossF lossD : ℝ}
    (hmodel : χ - χprev = dotCurrent - lossF)
    (hprox : lossD = (Vprev - Vpred) / γ - dotPred) :
    (χ + Vcurr / η) - (χprev + Vprev / γ) =
      -Vpred / γ + (dotCurrent - dotPred) + Vcurr / η - lossF - lossD := by
  calc
    _ = (χ - χprev) + Vcurr / η - Vprev / γ := by ring
    _ = _ := by rw [hmodel, hprox, sub_div]; ring

/-- Descent for the smooth dual expansion. The two-point Bregman loss is
`S²/(4ℓ)`, and the threshold is exactly that used for branch A. -/
theorem smooth_reference_descent {Q P S ℓ γ q lossD : ℝ}
    (hγ : 0 < γ) (hℓ : 0 < ℓ) (hq : 2 ≤ q)
    (hsmall : ℓ ≤ γ / (2 * (q - 1))) (hD : 0 ≤ lossD)
    (hstep : Q - P ≤ (q - 1) / (2 * γ) * S ^ 2 - S ^ 2 / (4 * ℓ) - lossD) :
    Q ≤ P := by
  have hq1 : 0 < q - 1 := by linarith
  have hcross := (le_div_iff₀ (show 0 < 2 * (q - 1) by positivity)).1 hsmall
  have hcoeff : (q - 1) / (2 * γ) ≤ 1 / (4 * ℓ) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith only [hcross]
  have hres : (q - 1) / (2 * γ) * S ^ 2 ≤ S ^ 2 / (4 * ℓ) := by
    calc
      _ ≤ (1 / (4 * ℓ)) * S ^ 2 := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg S)
      _ = _ := by ring
  linarith

/-- Descent for the relaxed dual expansion. The term `b` in the threshold
represents `2^(2/r_q)/r_a`. -/
theorem relaxed_reference_descent {Q P S ℓ γ b lossD : ℝ}
    (hγ : 0 < γ) (hℓ : 0 < ℓ)
    (hsmall : ℓ ≤ (1 / 2 - b) * γ) (hD : 0 ≤ lossD)
    (hstep : Q - P ≤ (1 / (2 * γ) + b / (2 * ℓ)) * S ^ 2 -
      S ^ 2 / (4 * ℓ) - lossD) :
    Q ≤ P := by
  have hcoeff : 1 / (2 * γ) ≤ (1 / 2 - b) / (2 * ℓ) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith only [hsmall]
  have hzero : (1 / (2 * γ) + b / (2 * ℓ)) - 1 / (4 * ℓ) ≤ 0 := by
    have hid : (1 / 2 - b) / (2 * ℓ) = 1 / (4 * ℓ) - b / (2 * ℓ) := by
      field_simp
      ring
    rw [hid] at hcoeff
    linarith
  have hres : (1 / (2 * γ) + b / (2 * ℓ)) * S ^ 2 - S ^ 2 / (4 * ℓ) ≤ 0 := by
    calc
      _ = ((1 / (2 * γ) + b / (2 * ℓ)) - 1 / (4 * ℓ)) * S ^ 2 := by ring
      _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hzero (sq_nonneg S)
  linarith

/-- The accepted calibration trial gives the stated lower bound. -/
theorem calibration_lower_bound {γ g Δ trialGap : ℝ}
    (hγ : 0 < γ) (hg : 0 < g) (ht : 0 ≤ trialGap)
    (haccept : trialGap ≤ Δ - g ^ 2 / (2 * γ)) :
    0 < Δ ∧ g ^ 2 / (2 * Δ) ≤ γ := by
  have hpos : 0 < g ^ 2 / (2 * γ) := by positivity
  have hΔ : 0 < Δ := by linarith
  refine ⟨hΔ, (div_le_iff₀ (show 0 < 2 * Δ by positivity)).2 ?_⟩
  have haux : g ^ 2 / (2 * γ) ≤ Δ := by linarith
  have hmul := (div_le_iff₀ (show 0 < 2 * γ by positivity)).1 haux
  nlinarith only [hmul]

end A2ODA
