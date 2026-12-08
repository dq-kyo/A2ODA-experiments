import A2ODA.Algorithm

/-!
# One-step convergence estimates for A²ODA

This module uses the actual recursive state. The index `k + 1` denotes the
current iteration and `k` its predecessor.
-/

namespace A2ODA
namespace Input

variable {E D : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup D] [Module ℝ D]
variable (I : Input E D)

def gap (xstar x : E) : ℝ := I.f x - I.f xstar

def bregman (x y : E) : ℝ := I.f x - I.f y - I.geom.pair (I.g y) (x - y)

theorem bregman_nonneg (hconv : I.Supporting) (x y : E) : 0 ≤ I.bregman x y := by
  have h := hconv y x
  unfold bregman
  linarith

theorem gap_nonneg {xstar : E} (hmin : I.Minimizer xstar) (x : E) : 0 ≤ I.gap xstar x :=
  sub_nonneg.mpr (hmin x)

theorem lipschitz_of_cocoercive (x y : E) {M : ℝ} (hM : 0 ≤ M)
    (hxy : I.geom.qNorm (I.g y - I.g x) ^ 2 ≤ 2 * M * I.bregman x y)
    (hyx : I.geom.qNorm (I.g x - I.g y) ^ 2 ≤ 2 * M * I.bregman y x) :
    I.geom.qNorm (I.g y - I.g x) ≤ M * I.geom.pNorm (y - x) := by
  have heq : I.g x - I.g y = -(I.g y - I.g x) := by abel
  rw [heq, I.geom.qNorm_neg] at hyx
  refine lipschitz_of_two_cocoercive (I.geom.qNorm_nonneg _) hM hxy hyx ?_ (I.geom.pNorm_nonneg _)
  have hsum : I.bregman x y + I.bregman y x = I.geom.pair (I.g y - I.g x) (y - x) := by
    unfold bregman
    rw [show x - y = -(y - x) by abel]
    simp only [map_neg, map_sub, LinearMap.sub_apply]
    ring
  rw [hsum]
  exact (le_abs_self _).trans (I.geom.abs_pair_le _ _)

noncomputable def hweight (k : ℕ) : ℝ := I.weight k ^ 2 / (2 * I.A (k - 1))

noncomputable def localCurvature (k : ℕ) : ℝ :=
  let d := I.bregman (I.x (k - 1)) (I.x k)
  if 0 < d then I.hweight k * I.geom.qNorm (I.g (I.x k) - I.g (I.x (k - 1))) ^ 2 / (2 * d)
  else 0

noncomputable def dualEnergy (u : D) : ℝ := I.geom.qNorm u ^ 2 / 2

noncomputable def z (k : ℕ) : E := (1 / I.gamma k) • I.geom.J (-I.stilde k)

noncomputable def zPrev (k : ℕ) : E := (1 / I.gamma k) • I.geom.J (-I.s (k - 1))

noncomputable def proxLoss (k : ℕ) : ℝ :=
  I.gamma k * (I.geom.pNorm (I.z k) ^ 2 / 2 - I.geom.pNorm (I.zPrev k) ^ 2 / 2) +
    I.geom.pair (I.s (k - 1)) (I.z k - I.zPrev k)

noncomputable def refPotential (k : ℕ) (η : ℝ) : ℝ :=
  I.chi k + I.dualEnergy (-I.s k) / η

theorem z_eq_displacement (k : ℕ) : I.z (k + 1) = I.y (k + 1) - I.x0 := by
  rw [I.y_succ]
  unfold z
  abel

theorem correction_eq_grad_diff (k : ℕ) : I.s (k + 1) - I.stilde (k + 1) =
    I.weight (k + 1) • (I.g (I.x (k + 1)) - I.g (I.x k)) := by
  rw [I.s_succ, I.stilde_succ, smul_sub]
  abel

theorem chi_increment (hI : I.Valid) (k : ℕ) :
    I.chi (k + 1) - I.chi k =
      I.weight (k + 1) * I.geom.pair (I.g (I.x (k + 1))) (I.z (k + 1)) -
        I.A k * I.bregman (I.x k) (I.x (k + 1)) := by
  have hbalance := congrArg (fun v => I.geom.pair (I.g (I.x (k + 1))) v)
    (I.x_step_balance hI k)
  simp only [map_smul, smul_eq_mul] at hbalance
  have hz : I.z (k + 1) = (I.y (k + 1) - I.x (k + 1)) + (I.x (k + 1) - I.x0) := by
    rw [I.z_eq_displacement]
    abel
  rw [hz]
  simp only [chi, bregman, I.c_succ, I.A_succ, map_add, map_sub] at *
  nlinarith only [hbalance]

private theorem scaled_J_norm {γ : ℝ} (hγ : 0 < γ) (u : D) :
    I.geom.pNorm ((1 / γ) • I.geom.J (-u)) = I.geom.qNorm u / γ := by
  rw [I.geom.pNorm_smul, I.geom.J_norm, I.geom.qNorm_neg, abs_of_nonneg (by positivity)]
  ring

private theorem scaled_J_pair (γ : ℝ) (u : D) :
    I.geom.pair u ((1 / γ) • I.geom.J (-u)) = -(I.geom.qNorm u ^ 2 / γ) := by
  have h := I.geom.J_pair (-u)
  simp only [map_neg, LinearMap.neg_apply, I.geom.qNorm_neg] at h
  rw [map_smul, smul_eq_mul]
  have hpair : I.geom.pair u (I.geom.J (-u)) = -(I.geom.qNorm u ^ 2) := by
    linarith only [h]
  rw [hpair]
  ring

private theorem scaled_fenchel {γ : ℝ} (hγ : 0 < γ) (u : D) :
    γ * (I.geom.pNorm ((1 / γ) • I.geom.J (-u)) ^ 2 / 2) =
      -I.geom.pair u ((1 / γ) • I.geom.J (-u)) - I.dualEnergy (-u) / γ := by
  rw [I.scaled_J_norm hγ, I.scaled_J_pair γ]
  unfold dualEnergy
  rw [I.geom.qNorm_neg]
  field_simp
  ring

theorem proxLoss_identity (hI : I.Valid) (k : ℕ) :
    I.proxLoss (k + 1) =
      (I.dualEnergy (-I.s k) - I.dualEnergy (-I.stilde (k + 1))) / I.gamma (k + 1) -
        I.weight (k + 1) * I.geom.pair (I.g (I.x k)) (I.z (k + 1)) := by
  have hg := I.gamma_pos hI k
  have hpred := I.scaled_fenchel hg (I.stilde (k + 1))
  have hprev := I.scaled_fenchel hg (I.s k)
  have hz : (1 / I.gamma (k + 1)) • I.geom.J (-I.stilde (k + 1)) = I.z (k + 1) := rfl
  have hzprev : (1 / I.gamma (k + 1)) • I.geom.J (-I.s k) = I.zPrev (k + 1) := rfl
  rw [hz] at hpred
  rw [hzprev] at hprev
  have hpair : I.geom.pair (I.stilde (k + 1)) (I.z (k + 1)) =
      I.geom.pair (I.s k) (I.z (k + 1)) +
        I.weight (k + 1) * I.geom.pair (I.g (I.x k)) (I.z (k + 1)) := by
    nth_rw 1 [I.stilde_succ]
    simp
  unfold proxLoss
  rw [Nat.add_sub_cancel]
  simp only [map_sub, mul_sub, sub_div]
  linarith only [hpred, hprev, hpair]

/-- The paper's one-step Lyapunov identity. -/
theorem reference_potential_identity (hI : I.Valid) (k : ℕ) (η : ℝ) :
    I.refPotential (k + 1) η - I.potential k =
      -I.dualEnergy (-I.stilde (k + 1)) / I.gamma (k + 1) +
        I.geom.pair (I.s (k + 1) - I.stilde (k + 1)) (I.z (k + 1)) +
        I.dualEnergy (-I.s (k + 1)) / η -
        I.A k * I.bregman (I.x k) (I.x (k + 1)) - I.proxLoss (k + 1) := by
  have hχ := I.chi_increment hI k
  have hp := I.proxLoss_identity hI k
  rw [I.correction_eq_grad_diff]
  simp only [map_smul, map_sub, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  unfold refPotential potential
  unfold dualEnergy at *
  rw [I.geom.qNorm_neg, I.geom.qNorm_neg] at hp
  rw [I.geom.qNorm_neg, I.geom.qNorm_neg]
  simp only [sub_div, div_div] at *
  rw [neg_div, div_div]
  nlinarith only [hχ, hp]

theorem proxLoss_nonneg (hI : I.Valid) (k : ℕ) : 0 ≤ I.proxLoss (k + 1) := by
  let γ := I.gamma (k + 1)
  let P := I.geom.pNorm (I.z (k + 1))
  let Q := I.geom.pNorm (I.zPrev (k + 1))
  let S := I.geom.qNorm (I.s k)
  have hg : 0 < γ := I.gamma_pos hI k
  have hQ : Q = S / γ := I.scaled_J_norm hg (I.s k)
  have hS : S = γ * Q := by
    have h := (eq_div_iff hg.ne').1 hQ
    linarith
  have hpair_prev : I.geom.pair (I.s k) (I.zPrev (k + 1)) = -(S ^ 2 / γ) :=
    I.scaled_J_pair γ (I.s k)
  have hpair_prev' : I.geom.pair (I.s k) (I.zPrev (k + 1)) = -γ * Q ^ 2 := by
    rw [hpair_prev, hS]
    field_simp
    ring
  have hpair : -S * P ≤ I.geom.pair (I.s k) (I.z (k + 1)) := by
    have h := I.geom.abs_pair_le (I.s k) (I.z (k + 1))
    have ha := neg_abs_le (I.geom.pair (I.s k) (I.z (k + 1)))
    change |I.geom.pair (I.s k) (I.z (k + 1))| ≤ S * P at h
    linarith only [h, ha]
  rw [hS] at hpair
  have hpositive : 0 ≤ γ / 2 * (P - Q) ^ 2 := by positivity
  unfold proxLoss
  rw [Nat.add_sub_cancel, map_sub, hpair_prev']
  change 0 ≤ γ * (P ^ 2 / 2 - Q ^ 2 / 2) +
    (I.geom.pair (I.s k) (I.z (k + 1)) - (-γ * Q ^ 2))
  nlinarith only [hpositive, hpair]

/-- Local coefficients in the squared-gradient inequality are upper bounds for
the algorithm's observed curvature whenever the coefficient is nonnegative. -/
theorem localCurvature_le (hI : I.Valid) (k : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hco : I.geom.qNorm (I.g (I.x (k + 1)) - I.g (I.x k)) ^ 2 ≤
      2 * M * I.bregman (I.x k) (I.x (k + 1))) :
    I.localCurvature (k + 1) ≤ I.hweight (k + 1) * M := by
  have hw : 0 ≤ I.hweight (k + 1) := by
    unfold hweight
    rw [Nat.add_sub_cancel]
    have := I.A_nonneg hI k
    positivity
  unfold localCurvature
  simp only [Nat.add_sub_cancel]
  split_ifs with h
  · apply (div_le_iff₀ (by positivity)).2
    nlinarith only [mul_le_mul_of_nonneg_left hco hw]
  · exact mul_nonneg hw hM

/-- Once the reference potential is below the previous Lyapunov potential,
the safeguard update is bounded by the reference scale. -/
theorem scale_le_of_reference (hI : I.Valid) (k : ℕ) {η : ℝ}
    (hη : I.gamma (k + 1) ≤ η)
    (href : I.refPotential (k + 1) η ≤ I.potential k) :
    I.gamma (k + 2) ≤ η := by
  have hg := I.gamma_pos hI k
  have hηpos := hg.trans_le hη
  have hr := I.rho_mono (Nat.le_succ k)
  have hsq : I.rho k ^ 2 ≤ I.rho (k + 1) ^ 2 :=
    (sq_le_sq₀ (I.rho_nonneg _) (I.rho_nonneg _)).2 hr
  rw [I.gamma_succ_succ]
  apply max_le
  · exact (by nlinarith only [mul_le_mul_of_nonneg_right hI.theta_lt.le hg.le] :
      I.θ * I.gamma (k + 1) ≤ I.gamma (k + 1)).trans hη
  · apply (rootScale_le_iff (I.rho_pos hI k) hηpos).2
    calc
      _ = I.refPotential (k + 1) η := by
        unfold refPotential dualEnergy
        rw [I.geom.qNorm_neg, div_div]
      _ ≤ I.potential k := href
      _ ≤ I.rho k ^ 2 * I.gamma (k + 1) := I.potential_budget hI k
      _ ≤ I.rho (k + 1) ^ 2 * η :=
        mul_le_mul hsq hη hg.le (sq_nonneg _)

end Input
end A2ODA
