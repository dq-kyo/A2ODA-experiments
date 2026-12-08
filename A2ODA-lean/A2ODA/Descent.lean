import A2ODA.Convergence
import A2ODA.Rates

/-!
# Descent iterations

The coefficient in the reference potential is adapted to the exponent of
the dual-potential expansion, with separate finite and maximum norms.
-/

namespace A2ODA

noncomputable def descentThreshold (q ra : ℝ) : ℝ :=
  if q < 2 then 1 / 2 - (2 : ℝ) ^ (2 / rateExponent q) / ra else 1 / (2 * (q - 1))

theorem descentThreshold_pos {q ra : ℝ} (hq : 1 ≤ q) (hra : 8 < ra) :
    0 < descentThreshold q ra := by
  have hr : 0 < ra := by linarith
  unfold descentThreshold
  split
  · rename_i hq₂
    have he := rateExponent_ge_one hq hq₂
    have he0 : 0 < rateExponent q := by linarith
    have htwo : 2 / rateExponent q ≤ 2 := (div_le_iff₀ he0).2 (by linarith)
    have hpow : (2 : ℝ) ^ (2 / rateExponent q) ≤ 4 := by
      calc
        _ ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) htwo
        _ = _ := by norm_num
    have hfrac : (2 : ℝ) ^ (2 / rateExponent q) / ra < 1 / 2 :=
      (div_lt_iff₀ hr).2 (by linarith)
    linarith
  · rename_i hq₂
    have : 0 < q - 1 := by linarith [le_of_not_gt hq₂]
    positivity

theorem reference_ge_gamma {q γ b : ℝ} (hq : 1 ≤ q) (hγ : 0 ≤ γ) (hb : 0 ≤ b) :
    γ ≤ pairRateNorm q γ b := by
  calc
    γ = pairRateNorm q γ 0 := (pairRateNorm_zero_right hq hγ).symm
    _ ≤ _ := pairRateNorm_mono_nonneg hq hγ le_rfl le_rfl hb

theorem reference_finite_ratio {q γ b : ℝ} (hq : 1 ≤ q) (hq₂ : q < 2)
    (hγ : 0 < γ) (hb : 0 < b) :
    let η := pairRateNorm q γ b
    γ < η ∧ (1 - (γ / η) ^ rateExponent q) ^ (1 / rateExponent q) = b / η := by
  let r := rateExponent q
  let η := pairRateNorm q γ b
  change γ < η ∧ (1 - (γ / η) ^ r) ^ (1 / r) = b / η
  have hr : 0 < r := by linarith [rateExponent_ge_one hq hq₂]
  have hη : η = (γ ^ r + b ^ r) ^ (1 / r) := by
    simp only [η, pairRateNorm, hq₂, if_true, abs_of_pos hγ, abs_of_pos hb, r]
  have hs : 0 ≤ γ ^ r + b ^ r := by positivity
  have hηr : η ^ r = γ ^ r + b ^ r := by
    rw [hη, one_div, Real.rpow_inv_rpow hs hr.ne']
  have hηpos : 0 < η := hγ.trans_le (reference_ge_gamma hq hγ.le hb.le)
  have hstrict : γ < η := by
    apply (Real.rpow_lt_rpow_iff hγ.le hηpos.le hr).1
    rw [hηr]
    exact lt_add_of_pos_right _ (Real.rpow_pos_of_pos hb _)
  refine ⟨hstrict, ?_⟩
  have heq : 1 - (γ / η) ^ r = (b / η) ^ r := by
    rw [Real.div_rpow hγ.le hηpos.le, Real.div_rpow hb.le hηpos.le]
    have hden := (Real.rpow_pos_of_pos hηpos r).ne'
    field_simp [hden]
    linarith only [hηr]
  rw [heq, one_div, Real.rpow_rpow_inv (by positivity) hr.ne']

namespace Input

variable {E D : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup D] [Module ℝ D]
variable (I : Input E D)

theorem localCurvature_nonneg (hI : I.Valid) (k : ℕ) :
    0 ≤ I.localCurvature (k + 1) := by
  unfold localCurvature hweight
  simp only [Nat.add_sub_cancel]
  split_ifs with h
  · have := I.A_nonneg hI k
    positivity
  · exact le_rfl

theorem correction_zero_of_curvature_zero (hI : I.Valid)
    (hconv : I.Supporting) (k : ℕ) (hk : k ≠ 0) {M : ℝ}
    (hco : I.geom.qNorm (I.g (I.x (k + 1)) - I.g (I.x k)) ^ 2 ≤
      2 * M * I.bregman (I.x k) (I.x (k + 1)))
    (hzero : I.localCurvature (k + 1) = 0) :
    I.s (k + 1) - I.stilde (k + 1) = 0 := by
  let d := I.bregman (I.x k) (I.x (k + 1))
  let w := I.g (I.x (k + 1)) - I.g (I.x k)
  have hsq : I.geom.qNorm w ^ 2 ≤ 0 := by
    by_cases hd : 0 < d
    · have hA : 0 < I.A k := by
        obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j + 1 := ⟨k - 1, by omega⟩
        exact I.A_pos hI j
      have hweightPos := I.weight_pos hI (show 1 ≤ k + 1 by omega)
      have hW : 0 < I.hweight (k + 1) := by
        unfold hweight
        rw [Nat.add_sub_cancel]
        positivity
      have heq : I.hweight (k + 1) * I.geom.qNorm w ^ 2 / (2 * d) = 0 := by
        unfold localCurvature at hzero
        simp only [Nat.add_sub_cancel] at hzero
        split_ifs at hzero with h
        · exact hzero
        · exact False.elim (h hd)
      have hmul := (div_eq_zero_iff).1 heq
      rcases hmul with hmul | hden
      · rcases mul_eq_zero.mp hmul with h | h
        · exact False.elim (hW.ne' h)
        · exact h.le
      · exact False.elim ((show 0 < 2 * d by positivity).ne' hden)
    · have hz : d = 0 := le_antisymm (le_of_not_gt hd) (I.bregman_nonneg hconv _ _)
      simpa only [← show d = I.bregman (I.x k) (I.x (k + 1)) by rfl, hz, mul_zero] using hco
  have hq : I.geom.qNorm w = 0 := by
    simpa using le_antisymm hsq (sq_nonneg (I.geom.qNorm w))
  have hw : w = 0 := (I.geom.qNorm_zero_iff w).1 hq
  rw [I.correction_eq_grad_diff, ← show w = I.g (I.x (k + 1)) - I.g (I.x k) by rfl, hw, smul_zero]

theorem curvature_loss_identity (hI : I.Valid) (k : ℕ)
    (hpos : 0 < I.localCurvature (k + 1)) :
    I.A k * I.bregman (I.x k) (I.x (k + 1)) =
      I.geom.qNorm (I.s (k + 1) - I.stilde (k + 1)) ^ 2 / (4 * I.localCurvature (k + 1)) := by
  let d := I.bregman (I.x k) (I.x (k + 1))
  let v := I.geom.qNorm (I.g (I.x (k + 1)) - I.g (I.x k))
  let w := I.weight (k + 1)
  let ell := I.localCurvature (k + 1)
  have hw : 0 < w := I.weight_pos hI (by omega)
  have hd : 0 < d := by
    by_contra! h
    have hz : ell = 0 := by
      unfold ell localCurvature
      simp only [Nat.add_sub_cancel]
      exact if_neg (not_lt.mpr h)
    linarith only [hpos, hz]
  have heq : ell = (w ^ 2 / (2 * I.A k)) * v ^ 2 / (2 * d) := by
    unfold ell localCurvature
    simp only [Nat.add_sub_cancel]
    rw [if_pos hd]
    rfl
  have hprod : ell * (4 * (I.A k * d)) = w ^ 2 * v ^ 2 := by
    by_cases ha : I.A k = 0
    · simp [ha] at heq
      linarith only [hpos, heq]
    · rw [heq]
      have ha' : 2 * I.A k ≠ 0 := mul_ne_zero (by norm_num) ha
      have hd' : 2 * d ≠ 0 := by positivity
      field_simp [ha, hd.ne', ha', hd']
      <;> ring
      <;> simp
  rw [I.correction_eq_grad_diff, I.geom.qNorm_smul, abs_of_pos hw]
  change I.A k * d = (w * v) ^ 2 / (4 * ell)
  exact (eq_div_iff (by positivity : 4 * ell ≠ 0)).2 (by nlinarith only [hprod])

/-- In branch A the next regularization parameter is bounded by the
two-entry reference norm. The expansion hypotheses are discharged by
the corresponding dual-potential theorems for the coordinate geometry. -/
theorem scale_le_of_small_curvature (hI : I.Valid) (hconv : I.Supporting)
    {q ra M : ℝ} (hq : 1 ≤ q) (hra : 8 < ra) (k : ℕ) (hk : k ≠ 0)
    (hco : I.geom.qNorm (I.g (I.x (k + 1)) - I.g (I.x k)) ^ 2 ≤
      2 * M * I.bregman (I.x k) (I.x (k + 1)))
    (hsmall : I.localCurvature (k + 1) ≤ descentThreshold q ra * I.gamma (k + 1))
    (hSmooth : 2 ≤ q → ∀ u v, I.dualEnergy (u + v) ≤
      I.dualEnergy u + I.geom.pair v (I.geom.J u) + (q - 1) * I.dualEnergy v)
    (hRelaxed : q < 2 → ∀ u v c, 0 < c → c < 1 → c * I.dualEnergy (u + v) ≤
      I.dualEnergy u + I.geom.pair v (I.geom.J u) +
        (1 + (2 : ℝ) ^ (2 / rateExponent q) * c /
          (1 - c ^ rateExponent q) ^ (1 / rateExponent q)) * I.dualEnergy v) :
    I.gamma (k + 2) ≤ pairRateNorm q (I.gamma (k + 1)) (ra * I.localCurvature (k + 1)) := by
  let γ := I.gamma (k + 1)
  let ell := I.localCurvature (k + 1)
  let η := pairRateNorm q γ (ra * ell)
  let w := I.s (k + 1) - I.stilde (k + 1)
  let S := I.geom.qNorm w
  let u := -I.stilde (k + 1)
  let v := -w
  have hg : 0 < γ := I.gamma_pos hI k
  have hr : 0 < ra := by linarith
  have hell : 0 ≤ ell := I.localCurvature_nonneg hI k
  have hη : γ ≤ η := reference_ge_gamma hq hg.le (mul_nonneg hr.le hell)
  have hηp := hg.trans_le hη
  apply I.scale_le_of_reference hI k hη
  have hid := I.reference_potential_identity hI k η
  have hD := I.proxLoss_nonneg hI k
  by_cases hzero : ell = 0
  · have hw : w = 0 := I.correction_zero_of_curvature_zero hI hconv k hk hco hzero
    have hs : I.s (k + 1) = I.stilde (k + 1) := sub_eq_zero.mp hw
    have he : η = γ := by simp [η, hzero, pairRateNorm_zero_right hq hg.le]
    rw [he] at hid ⊢
    rw [hs] at hid
    simp only [sub_self, map_zero, LinearMap.zero_apply] at hid
    rw [neg_div] at hid
    have hr := mul_nonneg (I.A_nonneg hI k)
      (I.bregman_nonneg hconv (I.x k) (I.x (k + 1)))
    linarith only [hid, hr, hD]
  have hellp := lt_of_le_of_ne hell (Ne.symm hzero)
  have hloss := I.curvature_loss_identity hI k hellp
  have huv : u + v = -I.s (k + 1) := by dsimp [u, v, w]; abel
  have hv : I.dualEnergy v = S ^ 2 / 2 := by unfold dualEnergy; rw [I.geom.qNorm_neg]
  have hp : I.geom.pair v (I.geom.J u) = -(I.geom.pair w (I.geom.J u)) := by
    simp [v, LinearMap.neg_apply]
  have hz : I.geom.pair w (I.z (k + 1)) = I.geom.pair w (I.geom.J u) / γ := by
    simp only [z, map_smul, smul_eq_mul, u, γ, one_div, div_eq_mul_inv]
    ring
  have hId : I.refPotential (k + 1) η - I.potential k =
      -(I.dualEnergy u / γ) + I.geom.pair w (I.geom.J u) / γ +
        I.dualEnergy (-I.s (k + 1)) / η - S ^ 2 / (4 * ell) - I.proxLoss (k + 1) := by
    rw [hid, hloss, hz, neg_div]
  by_cases hq₂ : 2 ≤ q
  · have hsmall' : ell ≤ γ / (2 * (q - 1)) := by
      simpa only [descentThreshold, if_neg (not_lt.mpr hq₂), one_div, div_eq_mul_inv, one_mul, mul_comm] using hsmall
    have h := hSmooth hq₂ u v
    rw [huv, hp, hv] at h
    have hV : 0 ≤ I.dualEnergy (-I.s (k + 1)) := by unfold dualEnergy; positivity
    have hR : I.dualEnergy (-I.s (k + 1)) / η ≤
        (I.dualEnergy u - I.geom.pair w (I.geom.J u) + (q - 1) * (S ^ 2 / 2)) / γ :=
      (div_le_div_of_nonneg_left hV hg hη).trans (div_le_div_of_nonneg_right
        (by linarith only [h]) hg.le)
    have hR' : I.dualEnergy (-I.s (k + 1)) / η ≤
        I.dualEnergy u / γ - I.geom.pair w (I.geom.J u) / γ + (q - 1) / (2 * γ) * S ^ 2 := by
      exact hR.trans_eq (by ring)
    apply smooth_reference_descent (S := S) hg hellp hq₂ hsmall' hD
    rw [hId]
    linarith only [hR']
  · have hq₂' : q < 2 := lt_of_not_ge hq₂
    let b := (2 : ℝ) ^ (2 / rateExponent q) / ra
    have hres := reference_finite_ratio hq hq₂' hg (mul_pos hr hellp)
    have hratio : (1 - (γ / η) ^ rateExponent q) ^ (1 / rateExponent q) = ra * ell / η :=
      hres.2
    have hc : γ / η < 1 := (div_lt_one hηp).2 hres.1
    have h := hRelaxed hq₂' u v (γ / η) (by positivity) hc
    rw [huv, hp, hv, hratio] at h
    have hcoef : (2 : ℝ) ^ (2 / rateExponent q) * (γ / η) / (ra * ell / η) = b * γ / ell := by
      unfold b
      field_simp [hr.ne', hellp.ne', hηp.ne']
      <;> ring
    rw [hcoef] at h
    have hR := div_le_div_of_nonneg_right h hg.le
    have hleft : (γ / η * I.dualEnergy (-I.s (k + 1))) / γ =
        I.dualEnergy (-I.s (k + 1)) / η := by
      field_simp [hg.ne', hηp.ne']
      <;> ring
    rw [hleft] at hR
    have hR' : I.dualEnergy (-I.s (k + 1)) / η ≤
        I.dualEnergy u / γ - I.geom.pair w (I.geom.J u) / γ +
          (1 / (2 * γ) + b / (2 * ell)) * S ^ 2 := by
      exact hR.trans_eq (by field_simp [hg.ne', hellp.ne']; ring)
    have ht : ell ≤ (1 / 2 - b) * γ := by
      simpa only [descentThreshold, if_pos hq₂', b] using hsmall
    apply relaxed_reference_descent (S := S) hg hellp ht hD
    rw [hId]
    linarith only [hR']

end Input
end A2ODA
