import A2ODA.LineEstimates

/-!
# Termination of the calibration search

The test is a predicate on the real-valued regularization parameter.
The first successful test in either branch is described by a least index.
-/

namespace A2ODA

/-- In the doubling branch the algorithm returns the first accepted trial.
In the halving branch it returns the trial just before the first rejection. -/
def Calibrates (accept : ℝ → Prop) (initial result : ℝ) : Prop :=
  (¬ accept initial ∧
    ∃ n : ℕ, result = initial * 2 ^ n ∧ accept result ∧
      ∀ k < n, ¬ accept (initial * 2 ^ k)) ∨
  (accept initial ∧
    ∃ n : ℕ, result = initial / 2 ^ n ∧ ¬ accept (result / 2) ∧
      ∀ k ≤ n, accept (initial / 2 ^ k))

/-- Eventual acceptance of large trials and rejection of small trials imply
termination with an accepted trial whose half is rejected. -/
theorem calibration_terminates {accept : ℝ → Prop} {initial lo hi : ℝ}
    (hinit : 0 < initial) (hlo : 0 < lo)
    (hsmall : ∀ γ, 0 < γ → γ < lo → ¬ accept γ)
    (hlarge : ∀ γ, hi ≤ γ → accept γ) :
    ∃ γ, Calibrates accept initial γ ∧ 0 < γ ∧ accept γ ∧ ¬ accept (γ / 2) := by
  classical
  by_cases hfirst : accept initial
  · have hrejected : ∃ n : ℕ, ¬ accept (initial / (2 : ℝ) ^ n) := by
      obtain ⟨n, hn⟩ := add_one_pow_unbounded_of_pos (initial / lo) (show (0 : ℝ) < 1 by norm_num)
      have hpow : initial / lo < (2 : ℝ) ^ n := by
        rwa [show (1 : ℝ) + 1 = 2 by norm_num] at hn
      have hle : initial / (2 : ℝ) ^ n < lo := by
        apply (div_lt_iff₀ (by positivity)).2
        have h := (div_lt_iff₀ hlo).1 hpow
        linarith only [h, mul_comm ((2 : ℝ) ^ n) lo]
      exact ⟨n, hsmall _ (by positivity) hle⟩
    let m := Nat.find hrejected
    have hreject : ¬ accept (initial / (2 : ℝ) ^ m) := Nat.find_spec hrejected
    have hn0 : m ≠ 0 := by
      intro hm
      rw [hm, pow_zero, div_one] at hreject
      exact hreject hfirst
    obtain ⟨n, hm⟩ : ∃ n : ℕ, m = n + 1 := ⟨m - 1, by omega⟩
    have hbefore (k : ℕ) (hk : k ≤ n) : accept (initial / (2 : ℝ) ^ k) := by
      exact Classical.not_not.mp (Nat.find_min hrejected (show k < m by omega))
    let γ := initial / (2 : ℝ) ^ n
    have hhalf : γ / 2 = initial / (2 : ℝ) ^ m := by
      rw [hm, pow_succ]
      exact div_div _ _ _
    have hhalf_reject : ¬ accept (γ / 2) := by rw [hhalf]; exact hreject
    exact ⟨γ, Or.inr ⟨hfirst, n, rfl, hhalf_reject, hbefore⟩, by positivity,
      hbefore n le_rfl, hhalf_reject⟩
  · have haccepted : ∃ n : ℕ, accept (initial * (2 : ℝ) ^ n) := by
      obtain ⟨n, hn⟩ := add_one_pow_unbounded_of_pos (hi / initial) (show (0 : ℝ) < 1 by norm_num)
      have hpow : hi / initial < (2 : ℝ) ^ n := by
        rwa [show (1 : ℝ) + 1 = 2 by norm_num] at hn
      have hh := (div_lt_iff₀ hinit).1 hpow
      exact ⟨n, hlarge _ (by linarith only [hh, mul_comm ((2 : ℝ) ^ n) initial])⟩
    let n := Nat.find haccepted
    let γ := initial * (2 : ℝ) ^ n
    have haccept : accept γ := Nat.find_spec haccepted
    have hn0 : n ≠ 0 := by
      intro hn
      apply hfirst
      simpa [γ, hn] using haccept
    obtain ⟨m, hn⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
    have hbefore (k : ℕ) (hk : k < n) : ¬ accept (initial * (2 : ℝ) ^ k) :=
      Nat.find_min haccepted hk
    have hhalf : γ / 2 = initial * (2 : ℝ) ^ m := by
      dsimp [γ]
      rw [hn, pow_succ]
      ring
    exact ⟨γ, Or.inl ⟨hfirst, n, rfl, haccept, hbefore⟩, by positivity,
      haccept, by rw [hhalf]; exact hbefore m (by omega)⟩

end A2ODA
