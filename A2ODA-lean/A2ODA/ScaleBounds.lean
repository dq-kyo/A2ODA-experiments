import A2ODA.Convergence

/-!
# Regularization bounds from the local curvature and safeguard
-/

namespace A2ODA

theorem rootScale_upper {ρ χ s : ℝ} (hρ : 0 < ρ) (hs : 0 ≤ s) :
    rootScale ρ χ s ≤ max χ 0 / ρ ^ 2 + s / (Real.sqrt 2 * ρ) := by
  have hroot : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  let t := Real.sqrt 2 * (ρ * s)
  have ht : 0 ≤ t := by positivity
  have ht₂ : t ^ 2 = 2 * (ρ * s) ^ 2 := by
    rw [show t = Real.sqrt 2 * (ρ * s) by rfl, mul_pow, Real.sq_sqrt (by norm_num)]
  have hsq : χ ^ 2 + 2 * (ρ * s) ^ 2 ≤ (|χ| + t) ^ 2 := by
    nlinarith only [sq_abs χ, ht₂, mul_nonneg (abs_nonneg χ) ht]
  have hsum : 0 ≤ |χ| + t := add_nonneg (abs_nonneg χ) ht
  have hz : Real.sqrt (χ ^ 2 + 2 * (ρ * s) ^ 2) ≤ |χ| + t :=
    (Real.sqrt_le_iff).2 ⟨hsum, hsq⟩
  have hχ : χ + |χ| = 2 * max χ 0 := by
    rcases le_or_gt 0 χ with h | h
    · rw [abs_of_nonneg h, max_eq_left h]; ring
    · rw [abs_of_neg h, max_eq_right h.le]; ring
  unfold rootScale
  calc
    _ ≤ (χ + (|χ| + t)) / (2 * ρ ^ 2) := div_le_div_of_nonneg_right
      (add_le_add_left hz _) (by positivity)
    _ = _ := by
      rw [← add_assoc, hχ, add_div]
      have hleft : 2 * max χ 0 / (2 * ρ ^ 2) = max χ 0 / ρ ^ 2 := by ring
      rw [hleft]
      congr 1
      apply (div_eq_div_iff (by positivity) (by positivity)).2
      calc
        t * (Real.sqrt 2 * ρ) = Real.sqrt 2 ^ 2 * s * ρ ^ 2 := by dsimp [t]; ring
        _ = _ := by rw [Real.sq_sqrt (by norm_num)]; ring

namespace Input

variable {E D : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup D] [Module ℝ D]
variable (I : Input E D)

theorem correction_bound (hI : I.Valid) (k : ℕ) (hk : k ≠ 0) {M : ℝ} (hM : 0 ≤ M)
    (hLip : I.geom.qNorm (I.g (I.x (k + 1)) - I.g (I.x k)) ≤
      M * I.geom.pNorm (I.x (k + 1) - I.x k)) :
    I.geom.qNorm (I.s (k + 1) - I.stilde (k + 1)) ≤
      4 * (I.hweight (k + 1) * M) * I.α * I.rho (k + 1) := by
  have hw := (I.weight_pos hI (show 1 ≤ k + 1 by omega)).le
  have hAk := I.A_pos hI k
  have hAprev : 0 < I.A k := by
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j + 1 := ⟨k - 1, by omega⟩
    exact I.A_pos hI j
  have hAmono : I.A k ≤ I.A (k + 1) := by rw [I.A_succ]; linarith
  have hα := I.alpha_pos hI
  have hr := I.rho_nonneg (k + 1)
  have hrmono := I.rho_mono (Nat.le_succ k)
  have hseg : I.geom.pNorm (I.y (k + 1) - I.x k) ≤ 2 * (I.α * I.rho (k + 1)) := by
    rw [show I.y (k + 1) - I.x k = (I.y (k + 1) - I.x0) - (I.x k - I.x0) by abel]
    have h := I.geom.pNorm_sub_le (I.y (k + 1) - I.x0) (I.x k - I.x0)
    have hx := (I.x_radius hI k).trans (mul_le_mul_of_nonneg_left hrmono hα.le)
    linarith only [h, hx, I.y_radius hI (k + 1)]
  rw [I.correction_eq_grad_diff, I.geom.qNorm_smul, abs_of_nonneg hw]
  have hfac : 0 ≤ I.weight (k + 1) / I.A (k + 1) := div_nonneg hw hAk.le
  rw [I.x_displacement hI k, I.geom.pNorm_smul, abs_of_nonneg hfac] at hLip
  calc
    _ ≤ I.weight (k + 1) * (M * ((I.weight (k + 1) / I.A (k + 1)) *
        (2 * (I.α * I.rho (k + 1))))) :=
      mul_le_mul_of_nonneg_left (hLip.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hseg hfac) hM)) hw
    _ = (I.weight (k + 1) ^ 2 / I.A (k + 1)) *
        (2 * (M * I.α * I.rho (k + 1))) := by ring
    _ ≤ (I.weight (k + 1) ^ 2 / I.A k) *
        (2 * (M * I.α * I.rho (k + 1))) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (sq_nonneg _) hAprev hAmono) (by positivity)
    _ = _ := by
      unfold hweight
      simp only [Nat.add_sub_cancel]
      ring

/-- In branch B the scale is controlled by the weighted local curvature
with the paper's constant `(4 + 1/a) * (1 + α)^2`. -/
theorem scale_le_of_large_curvature (hI : I.Valid) (hconv : I.Supporting)
    (k : ℕ) (hk : k ≠ 0) {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    (hco : I.geom.qNorm (I.g (I.x (k + 1)) - I.g (I.x k)) ^ 2 ≤
      2 * M * I.bregman (I.x k) (I.x (k + 1)))
    (hLip : I.geom.qNorm (I.g (I.x (k + 1)) - I.g (I.x k)) ≤
      M * I.geom.pNorm (I.x (k + 1) - I.x k))
    (hlarge : a * I.gamma (k + 1) < I.localCurvature (k + 1)) :
    I.gamma (k + 2) ≤ (4 + 1 / a) * (1 + I.α) ^ 2 * (I.hweight (k + 1) * M) := by
  let S := I.hweight (k + 1) * M
  let γ := I.gamma (k + 1)
  let ρ := I.rho (k + 1)
  let α := I.α
  have hg : 0 < γ := I.gamma_pos hI k
  have hr : 0 < ρ := I.rho_pos hI k
  have hα : 0 < α := I.alpha_pos hI
  have hsmall : a * γ ≤ S := hlarge.le.trans (I.localCurvature_le hI k hM hco)
  have hS : 0 ≤ S := (mul_nonneg ha.le hg.le).trans hsmall
  have hγ : γ ≤ S / a := (le_div_iff₀ ha).2 (by linarith only [hsmall, mul_comm a γ])
  have hpred : I.geom.qNorm (I.stilde (k + 1)) = γ * I.geom.pNorm (I.z (k + 1)) := by
    unfold z
    rw [I.geom.pNorm_smul, I.geom.J_norm, I.geom.qNorm_neg, abs_of_nonneg (by positivity)]
    field_simp [hg.ne']
    exact mul_comm _ _
  have hz : I.geom.pNorm (I.z (k + 1)) ≤ α * ρ := by
    rw [I.z_eq_displacement]
    exact I.y_radius hI (k + 1)
  let Δs := I.geom.qNorm (I.s (k + 1) - I.stilde (k + 1))
  have hΔs : Δs ≤ 4 * S * α * ρ := I.correction_bound hI k hk hM hLip
  have hpair := I.geom.abs_pair_le (I.s (k + 1) - I.stilde (k + 1)) (I.z (k + 1))
  have hpair' :
      I.geom.pair (I.s (k + 1) - I.stilde (k + 1)) (I.z (k + 1)) ≤
        (4 * S * α * ρ) * (α * ρ) :=
    (le_abs_self _).trans <| hpair.trans <|
      mul_le_mul hΔs hz (I.geom.pNorm_nonneg _) (by positivity)
  have hχ := I.reference_potential_identity hI k 1
  simp only [refPotential, div_one, neg_div] at hχ
  have hprev : I.potential k ≤ ρ ^ 2 * γ :=
    (I.potential_budget hI k).trans <| mul_le_mul_of_nonneg_right
      ((sq_le_sq₀ (I.rho_nonneg _) hr.le).2 (I.rho_mono (Nat.le_succ k))) hg.le
  have hχ' : I.chi (k + 1) ≤ ρ ^ 2 * γ + (4 * S * α * ρ) * (α * ρ) := by
    have hV : 0 ≤ I.dualEnergy (-I.stilde (k + 1)) / γ := by unfold dualEnergy; positivity
    have hD := mul_nonneg (I.A_nonneg hI k) (I.bregman_nonneg hconv (I.x k) (I.x (k + 1)))
    exact by linarith only [hχ, hprev, hpair', hV, hD, I.proxLoss_nonneg hI k]
  have hχmax : max (I.chi (k + 1)) 0 ≤ ρ ^ 2 * (S / a + 4 * S * α ^ 2) := by
    apply max_le
    · have h := mul_le_mul_of_nonneg_left hγ (sq_nonneg ρ)
      nlinarith only [hχ', h]
    · positivity
  have hSnorm : I.geom.qNorm (I.s (k + 1)) ≤ S / a * (α * ρ) + 4 * S * α * ρ := by
    calc
      _ = I.geom.qNorm (I.stilde (k + 1) + (I.s (k + 1) - I.stilde (k + 1))) := by congr 1; abel
      _ ≤ I.geom.qNorm (I.stilde (k + 1)) + Δs := I.geom.qNorm_add_le _ _
      _ ≤ (S / a) * (α * ρ) + 4 * S * α * ρ := by
        rw [hpred]
        exact add_le_add (mul_le_mul hγ hz (I.geom.pNorm_nonneg _) (by positivity)) hΔs
  have hmax : max (I.chi (k + 1)) 0 / ρ ^ 2 ≤ S / a + 4 * S * α ^ 2 := by
    apply (div_le_iff₀ (by positivity)).2
    linarith only [hχmax, mul_comm (ρ ^ 2) (S / a + 4 * S * α ^ 2)]
  have hr2 : 1 ≤ Real.sqrt 2 := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 2 by norm_num)
  have hn : I.geom.qNorm (I.s (k + 1)) / (Real.sqrt 2 * ρ) ≤ S * α * (4 + 1 / a) := by
    refine (div_le_div_of_nonneg_left (I.geom.qNorm_nonneg _) hr ?_).trans ?_
    · simpa only [one_mul] using mul_le_mul_of_nonneg_right hr2 hr.le
    · apply (div_le_iff₀ hr).2
      exact hSnorm.trans_eq (by ring)
  have hΓ : S / a + 4 * S * α ^ 2 + S * α * (4 + 1 / a) ≤
      (4 + 1 / a) * (1 + α) ^ 2 * S := by
    have hc : 0 ≤ S / a := by positivity
    calc
      _ ≤ (S / a + 4 * S * α ^ 2 + S * α * (4 + 1 / a)) +
          (4 * S + 4 * S * α + S / a * α + S / a * α ^ 2) :=
        le_add_of_nonneg_right (by positivity)
      _ = _ := by ring
  change I.gamma (k + 2) ≤ (4 + 1 / a) * (1 + α) ^ 2 * S
  rw [I.gamma_succ_succ]
  apply max_le
  · have hθ : I.θ * γ ≤ γ := by
      nlinarith only [mul_le_mul_of_nonneg_right hI.theta_lt.le hg.le]
    exact (hθ.trans hγ).trans ((le_add_of_nonneg_right
      (show 0 ≤ 4 * S * α ^ 2 + S * α * (4 + 1 / a) by positivity)).trans (by
        nlinarith only [hΓ]))
  · exact (rootScale_upper hr (I.geom.qNorm_nonneg _)).trans
      ((add_le_add hmax hn).trans hΓ)

/-- Initial scale estimate at the first iteration. -/
theorem first_scale_bound (hI : I.Valid) {M : ℝ} (hM : 0 ≤ M)
    (hLip : I.geom.qNorm (I.g (I.x 1) - I.g I.x0) ≤ M * I.geom.pNorm (I.x 1 - I.x0)) :
    max (I.gamma 1) (I.gamma 2) ≤ I.α ^ 2 * M + I.α * (I.gamma1 + M) / Real.sqrt 2 := by
  let γ := I.gamma1
  let α := I.α
  let ρ := I.rho 1
  have hg : 0 < γ := hI.gamma1_pos
  have hα := I.alpha_pos hI
  have hρ : 0 < ρ := I.rho_pos hI 0
  have hroot : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hαroot : Real.sqrt 2 ≤ α := calc
    _ = Real.sqrt 2 * 1 := (mul_one _).symm
    _ ≤ Real.sqrt 2 * radiusConstant I.m I.θ := mul_le_mul_of_nonneg_left
      (by linarith [I.radiusConstant_gt_two hI]) hroot.le
    _ ≤ _ := hI.alpha_gt.le
  have hρ' : ρ = I.geom.qNorm (I.g I.x0) / (α * γ) := I.rho_one hI
  have hg0 : I.geom.qNorm (I.g I.x0) = α * ρ * γ := by
    have h := (eq_div_iff (by positivity : α * γ ≠ 0)).1 hρ'
    exact h.symm.trans (by ring)
  have hst : I.stilde 1 = I.g I.x0 := by simp [I.stilde_succ 0]
  have hx : I.geom.pNorm (I.x 1 - I.x0) = α * ρ := by
    rw [I.x_one, I.y_norm hI 0, hst, I.gamma_one, hg0]
    exact mul_div_cancel_right₀ _ hg.ne'
  have hs : I.s 1 = I.g (I.x 1) := by simp [I.s_succ 0]
  have hχ : I.chi 1 = I.geom.pair (I.g (I.x 1)) (I.x 1 - I.x0) := by
    simp only [chi, I.c_succ 0, I.A_succ 0, A_zero, c_zero, weight_one, zero_add, one_mul]
    rw [show I.x0 - I.x 1 = -(I.x 1 - I.x0) by abel, map_neg]
    ring
  have hpair0 : I.geom.pair (I.g I.x0) (I.x 1 - I.x0) ≤ 0 := by
    have hz : I.x 1 - I.x0 = I.z 1 := by rw [I.x_one, I.z_eq_displacement 0]
    rw [hz, z, I.gamma_one, hst, map_smul, smul_eq_mul]
    have h := I.geom.J_pair (-I.g I.x0)
    simp only [map_neg, LinearMap.neg_apply, I.geom.qNorm_neg] at h
    have hp : I.geom.pair (I.g I.x0) (I.geom.J (-I.g I.x0)) ≤ 0 := by
      linarith only [h, sq_nonneg (I.geom.qNorm (I.g I.x0))]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hp
  rw [hx] at hLip
  have hχ' : max (I.chi 1) 0 ≤ ρ ^ 2 * (α ^ 2 * M) := by
    apply max_le _ (by positivity)
    have hp : I.geom.pair (I.g (I.x 1) - I.g I.x0) (I.x 1 - I.x0) ≤ (M * (α * ρ)) * (α * ρ) := by
      have h := I.geom.abs_pair_le (I.g (I.x 1) - I.g I.x0) (I.x 1 - I.x0)
      rw [hx] at h
      exact (le_abs_self _).trans (h.trans (mul_le_mul_of_nonneg_right hLip (by positivity)))
    have he : I.geom.pair (I.g (I.x 1)) (I.x 1 - I.x0) =
        I.geom.pair (I.g (I.x 1) - I.g I.x0) (I.x 1 - I.x0) +
          I.geom.pair (I.g I.x0) (I.x 1 - I.x0) := by
      simp only [map_sub, LinearMap.sub_apply]
      ring
    rw [hχ]
    nlinarith only [hp, hpair0, he]
  have hsn : I.geom.qNorm (I.s 1) ≤ α * ρ * (γ + M) := by
    rw [hs, show I.g (I.x 1) = I.g I.x0 + (I.g (I.x 1) - I.g I.x0) by abel]
    refine (I.geom.qNorm_add_le _ _).trans ?_
    nlinarith only [hLip, hg0]
  have hχdiv : max (I.chi 1) 0 / ρ ^ 2 ≤ α ^ 2 * M := by
    exact (div_le_iff₀ (by positivity)).2 (hχ'.trans_eq (mul_comm _ _))
  have hsdiv : I.geom.qNorm (I.s 1) / (Real.sqrt 2 * ρ) ≤ α * (γ + M) / Real.sqrt 2 := by
    apply (div_le_iff₀ (by positivity)).2
    refine hsn.trans_eq ?_
    field_simp [hroot.ne']
    <;> ring
  have hγbound : γ ≤ α ^ 2 * M + α * (γ + M) / Real.sqrt 2 := by
    refine ((le_div_iff₀ hroot).2 ?_).trans (le_add_of_nonneg_left (by positivity))
    calc
      γ * Real.sqrt 2 ≤ γ * α := mul_le_mul_of_nonneg_left hαroot hg.le
      _ = α * γ := mul_comm _ _
      _ ≤ α * (γ + M) := mul_le_mul_of_nonneg_left (by linarith) hα.le
  change max (I.gamma 1) (I.gamma 2) ≤ α ^ 2 * M + α * (γ + M) / Real.sqrt 2
  rw [I.gamma_succ_succ 0]
  apply max_le
  · rw [I.gamma_one]
    exact hγbound
  · apply max_le
    · rw [I.gamma_one]
      exact (by nlinarith only [mul_le_mul_of_nonneg_right hI.theta_lt.le hg.le] :
        I.θ * γ ≤ γ).trans hγbound
    · exact (rootScale_upper hρ (I.geom.qNorm_nonneg _)).trans (add_le_add hχdiv hsdiv)

end Input
end A2ODA
