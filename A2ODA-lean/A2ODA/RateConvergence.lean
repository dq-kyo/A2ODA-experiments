import A2ODA.Algorithm
import A2ODA.Rates

/-!
# Combining the two regularization update estimates

The comparison used for the proof is a sequence inequality. The hypotheses
`hstep` are the two local estimates, with their respective constants.
-/

namespace A2ODA

theorem scale_envelope_of_step_bounds {q Γ₀ Γ₁ : ℝ} {γ u : ℕ → ℝ}
    (hq : 1 ≤ q) (hΓ₀ : 0 ≤ Γ₀) (hΓ₁ : 0 ≤ Γ₁)
    (hγ : ∀ k, 0 ≤ γ k) (hu : ∀ k, 0 ≤ u k) (hbase : γ 1 ≤ Γ₀)
    (hstep : ∀ k, 2 ≤ k →
      γ k ≤ pairRateNorm q (γ (k - 1)) (Γ₁ * u k) ∨ γ k ≤ Γ₁ * u k) :
    ∀ k, 1 ≤ k → γ k ≤ Γ₀ + Γ₁ * tailNorm q k u := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 0
    · subst k
      simpa only [tailNorm_one hq, mul_zero, add_zero, Nat.zero_add] using hbase
    have hk' : 1 ≤ k := by omega
    have hprevious := ih hk'
    have htail := tailNorm_nonneg q k u
    rcases hstep (k + 1) (by omega) with hA | hB
    · rw [Nat.add_sub_cancel] at hA
      calc
        γ (k + 1) ≤ pairRateNorm q (γ k) (Γ₁ * u (k + 1)) := hA
        _ ≤ pairRateNorm q (Γ₀ + Γ₁ * tailNorm q k u) (Γ₁ * u (k + 1)) :=
          pairRateNorm_mono_nonneg hq (hγ k) (mul_nonneg hΓ₁ (hu _)) hprevious le_rfl
        _ = pairRateNorm q (Γ₀ + Γ₁ * tailNorm q k u) (0 + Γ₁ * u (k + 1)) := by rw [zero_add]
        _ ≤ pairRateNorm q Γ₀ 0 + pairRateNorm q (Γ₁ * tailNorm q k u) (Γ₁ * u (k + 1)) :=
          pairRateNorm_add_le hq _ _ _ _
        _ = Γ₀ + Γ₁ * tailNorm q (k + 1) u := by
          rw [pairRateNorm_zero_right hq hΓ₀, pairRateNorm_scale hq hΓ₁, tailNorm_succ hq hk']
    · have hterm : u (k + 1) ≤ tailNorm q (k + 1) u := by
        have h := tailNorm_lower (u := u) hq (show 2 ≤ k + 1 by omega)
          (show k + 1 ≤ k + 1 by rfl)
        simpa only [abs_of_nonneg (hu (k + 1))] using h
      exact hB.trans ((mul_le_mul_of_nonneg_left hterm hΓ₁).trans (le_add_of_nonneg_left hΓ₀))

namespace Input

variable {E D : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup D] [Module ℝ D]

theorem finite_gap_of_step_bounds (I : Input E D) (hI : I.Valid)
    (hconv : I.Supporting) {xstar : E} (hmin : I.Minimizer xstar)
    {q Γ₀ Γ₁ : ℝ} {u : ℕ → ℝ} (hq : 1 ≤ q)
    (hΓ₀ : 0 ≤ Γ₀) (hΓ₁ : 0 ≤ Γ₁) (hu : ∀ k, 0 ≤ u k)
    (hbase : I.gamma 2 ≤ Γ₀)
    (hstep : ∀ k, 2 ≤ k →
      I.gamma (k + 1) ≤ pairRateNorm q (I.gamma k) (Γ₁ * u k) ∨
      I.gamma (k + 1) ≤ Γ₁ * u k) {T : ℕ} (hT : 1 ≤ T) :
    I.f (I.x T) - I.f xstar ≤
      (I.distance xstar ^ 2 / 2 + I.radiusBound xstar ^ 2) *
        (Γ₀ + Γ₁ * tailNorm q T u) / I.A T := by
  have hscale := scale_envelope_of_step_bounds (γ := fun k => I.gamma (k + 1))
    hq hΓ₀ hΓ₁ (fun k => (I.gamma_pos hI k).le) hu hbase (by
      intro k hk
      have h := hstep k hk
      have hpred : k - 1 + 1 = k := by omega
      simpa only [hpred] using h) T hT
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, T = k + 1 := ⟨T - 1, by omega⟩
  exact I.finite_gap hI hconv hmin k hscale

end Input
end A2ODA
