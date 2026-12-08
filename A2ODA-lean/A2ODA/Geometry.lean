import Mathlib

open scoped BigOperators ENNReal

noncomputable section

namespace A2ODA

/-- Primal and dual vectors share the same coordinates. The exponent is kept in `lpnorm`. -/
abbrev Vec (n : ℕ) := Fin n → ℝ

variable {n : ℕ} {p q : ℝ≥0∞}

/-- Coordinate pairing between primal and dual vectors. -/
def pairing (x u : Vec n) : ℝ := ∑ i, x i * u i

theorem pairing_comm (x u : Vec n) : pairing x u = pairing u x := by
  simp only [pairing, mul_comm]

@[simp] theorem pairing_zero_left (u : Vec n) : pairing 0 u = 0 := by
  simp [pairing]

@[simp] theorem pairing_zero_right (x : Vec n) : pairing x 0 = 0 := by
  simp [pairing]

theorem pairing_add_left (x y u : Vec n) :
    pairing (x + y) u = pairing x u + pairing y u := by
  simp only [pairing, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem pairing_add_right (x u v : Vec n) :
    pairing x (u + v) = pairing x u + pairing x v := by
  simp only [pairing, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem pairing_sub_left (x y u : Vec n) :
    pairing (x - y) u = pairing x u - pairing y u := by
  simp only [pairing, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem pairing_sub_right (x u v : Vec n) :
    pairing x (u - v) = pairing x u - pairing x v := by
  simp only [pairing, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem pairing_smul_left (a : ℝ) (x u : Vec n) : pairing (a • x) u = a * pairing x u := by
  simp only [pairing, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem pairing_smul_right (a : ℝ) (x u : Vec n) : pairing x (a • u) = a * pairing x u := by
  rw [pairing_comm x, pairing_smul_left, pairing_comm u]

@[simp] theorem pairing_neg_left (x u : Vec n) : pairing (-x) u = -pairing x u := by
  simp [pairing, Finset.sum_neg_distrib]

@[simp] theorem pairing_neg_right (x u : Vec n) : pairing x (-u) = -pairing x u := by
  simp [pairing, Finset.sum_neg_distrib]

/-- The coordinate pairing as a bilinear map, with the dual vector supplied first. -/
def pairingLinear : Vec n →ₗ[ℝ] Vec n →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := pairing u
      map_add' := pairing_add_right u
      map_smul' := fun a x => pairing_smul_right a u x }
  map_add' u v := by
    apply LinearMap.ext
    intro x
    exact pairing_add_left u v x
  map_smul' a u := by
    apply LinearMap.ext
    intro x
    exact pairing_smul_left a u x

@[simp] theorem pairingLinear_apply (u x : Vec n) : pairingLinear u x = pairing u x := rfl

/-- The finite-dimensional `ℓ_p` norm, with `p = ⊤` denoting the supremum norm. -/
def lpnorm (p : ℝ≥0∞) (x : Vec n) : ℝ := ‖(WithLp.equiv p (Vec n)).symm x‖

@[simp] theorem lpnorm_top (x : Vec n) : lpnorm ⊤ x = ‖x‖ :=
  PiLp.norm_equiv_symm x

theorem lpnorm_eq_sum (hp : 0 < p.toReal) (x : Vec n) :
    lpnorm p x = (∑ i, |x i| ^ p.toReal) ^ (1 / p.toReal) := by
  simpa only [Real.norm_eq_abs, WithLp.equiv_symm_pi_apply] using
    PiLp.norm_eq_sum hp ((WithLp.equiv p (Vec n)).symm x)

@[simp] theorem lpnorm_one (x : Vec n) : lpnorm 1 x = ∑ i, |x i| := by
  simpa only [Real.norm_eq_abs, WithLp.equiv_symm_pi_apply] using
    PiLp.norm_eq_of_L1 ((WithLp.equiv 1 (Vec n)).symm x)

theorem lpnorm_rpow_eq_sum (hp : 0 < p.toReal) (x : Vec n) :
    lpnorm p x ^ p.toReal = ∑ i, |x i| ^ p.toReal := by
  rw [lpnorm_eq_sum hp, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg
    (abs_nonneg _) _), one_div, inv_mul_cancel₀ hp.ne', Real.rpow_one]

theorem lpnorm_nonneg (hp : 1 ≤ p) (x : Vec n) : 0 ≤ lpnorm p x := by
  letI : Fact (1 ≤ p) := ⟨hp⟩
  exact norm_nonneg _

@[simp] theorem lpnorm_zero (hp : 1 ≤ p) : lpnorm p (0 : Vec n) = 0 := by
  letI : Fact (1 ≤ p) := ⟨hp⟩
  exact norm_zero

theorem lpnorm_eq_zero_iff (hp : 1 ≤ p) (x : Vec n) : lpnorm p x = 0 ↔ x = 0 := by
  letI : Fact (1 ≤ p) := ⟨hp⟩
  exact norm_eq_zero

theorem lpnorm_pos (hp : 1 ≤ p) {x : Vec n} (hx : x ≠ 0) : 0 < lpnorm p x :=
  lt_of_le_of_ne (lpnorm_nonneg hp x) (Ne.symm (mt (lpnorm_eq_zero_iff hp x).mp hx))

theorem lpnorm_smul (hp : 1 ≤ p) (a : ℝ) (x : Vec n) :
    lpnorm p (a • x) = |a| * lpnorm p x := by
  letI : Fact (1 ≤ p) := ⟨hp⟩
  exact norm_smul a ((WithLp.equiv p (Vec n)).symm x)

@[simp] theorem lpnorm_neg (hp : 1 ≤ p) (x : Vec n) : lpnorm p (-x) = lpnorm p x := by
  letI : Fact (1 ≤ p) := ⟨hp⟩
  exact norm_neg ((WithLp.equiv p (Vec n)).symm x)

theorem lpnorm_add_le (hp : 1 ≤ p) (x y : Vec n) :
    lpnorm p (x + y) ≤ lpnorm p x + lpnorm p y := by
  letI : Fact (1 ≤ p) := ⟨hp⟩
  exact norm_add_le ((WithLp.equiv p (Vec n)).symm x) ((WithLp.equiv p (Vec n)).symm y)

theorem abs_apply_le_lpnorm (hp : 1 ≤ p) (x : Vec n) (i : Fin n) : |x i| ≤ lpnorm p x := by
  letI : Fact (1 ≤ p) := ⟨hp⟩
  exact PiLp.norm_apply_le ((WithLp.equiv p (Vec n)).symm x) i

private theorem abs_pairing_le_lpnorm_top_one (x u : Vec n) :
    |pairing x u| ≤ lpnorm ⊤ x * lpnorm 1 u := by
  calc
    |pairing x u| ≤ ∑ i, |x i| * |u i| := by
      simpa only [pairing, Real.norm_eq_abs, abs_mul] using
        norm_sum_le Finset.univ (fun i => x i * u i)
    _ ≤ ∑ i, lpnorm ⊤ x * |u i| := by
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
        (abs_apply_le_lpnorm le_top x i) (abs_nonneg _)
    _ = lpnorm ⊤ x * lpnorm 1 u := by rw [lpnorm_one, Finset.mul_sum]

/-- Hölder's inequality on finite real coordinates, including both endpoint pairs. -/
theorem abs_pairing_le_lpnorm (hpq : p.HolderConjugate q) (x u : Vec n) :
    |pairing x u| ≤ lpnorm p x * lpnorm q u := by
  letI : p.HolderConjugate q := hpq
  by_cases hp : p = ⊤
  · have hq : q = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one p q).mp hp
    rw [hp, hq]
    exact abs_pairing_le_lpnorm_top_one x u
  by_cases hq : q = ⊤
  · have hp' : p = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one q p).mp hq
    rw [hp', hq, pairing_comm x, mul_comm]
    exact abs_pairing_le_lpnorm_top_one u x
  have hp0 := ENNReal.toReal_pos (ENNReal.HolderConjugate.ne_zero p q) hp
  have hq0 := ENNReal.toReal_pos (ENNReal.HolderConjugate.ne_zero q p) hq
  have hpq' : p.toReal.HolderConjugate q.toReal := by
    simpa using ENNReal.HolderTriple.toReal 1 hp0 hq0
  calc
    |pairing x u| ≤ ∑ i, |x i| * |u i| := by
      simpa only [pairing, Real.norm_eq_abs, abs_mul] using
        norm_sum_le Finset.univ (fun i => x i * u i)
    _ ≤ lpnorm p x * lpnorm q u := by
      simpa only [lpnorm_eq_sum hp0, lpnorm_eq_sum hq0, abs_abs] using
        Real.inner_le_Lp_mul_Lq Finset.univ (fun i => |x i|) (fun i => |u i|) hpq'

theorem pairing_le_lpnorm (hpq : p.HolderConjugate q) (x u : Vec n) :
    pairing x u ≤ lpnorm p x * lpnorm q u :=
  (le_abs_self _).trans (abs_pairing_le_lpnorm hpq x u)

/-- The squared norm regularizer. -/
def dualPotential (q : ℝ≥0∞) (u : Vec n) : ℝ := lpnorm q u ^ 2 / 2

theorem dualPotential_nonneg (q : ℝ≥0∞) (u : Vec n) : 0 ≤ dualPotential q u := by
  unfold dualPotential
  positivity

@[simp] theorem dualPotential_zero (hq : 1 ≤ q) : dualPotential q (0 : Vec n) = 0 := by
  simp [dualPotential, lpnorm_zero hq]

/-- The signed power, taking value zero at zero also when the exponent is zero. -/
def signedPower (a x : ℝ) : ℝ := if x < 0 then -|x| ^ a else if x = 0 then 0 else |x| ^ a

@[simp] theorem signedPower_zero (a : ℝ) : signedPower a 0 = 0 := by simp [signedPower]

theorem abs_signedPower (ha : 0 < a) (x : ℝ) : |signedPower a x| = |x| ^ a := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [signedPower, hx, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) a)]
  · simp [Real.zero_rpow ha.ne']
  · simp [signedPower, not_lt_of_ge hx.le, hx.ne',
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) a)]

theorem abs_signedPower_zero_le_one (x : ℝ) : |signedPower 0 x| ≤ 1 := by
  by_cases hx : x < 0
  · simp [signedPower, hx]
  · by_cases hx' : x = 0 <;> simp [signedPower, hx, hx']

theorem signedPower_mul_self (ha : 0 ≤ a) (x : ℝ) :
    signedPower a x * x = |x| ^ (a + 1) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [signedPower, if_pos hx, Real.rpow_add_one' (abs_nonneg x) (by linarith), abs_of_neg hx]
    ring
  · simp only [signedPower_zero, mul_zero, abs_zero]
    rw [Real.zero_rpow (by linarith)]
  · rw [signedPower, if_neg (not_lt_of_ge hx.le), if_neg hx.ne',
      Real.rpow_add_one' (abs_nonneg x) (by linarith), abs_of_pos hx]

@[simp] theorem signedPower_one (x : ℝ) : signedPower 1 x = x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [signedPower, hx, abs_of_neg hx]
  · simp
  · simp [signedPower, not_lt_of_ge hx.le, hx.ne', abs_of_pos hx]

@[simp] theorem signedPower_neg (a x : ℝ) : signedPower a (-x) = -signedPower a x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hn := neg_pos.mpr hx
    simp [signedPower, hx, not_lt_of_ge hn.le, hn.ne']
  · simp
  · simp [signedPower, hx.ne', not_lt_of_ge hx.le, neg_neg_of_pos hx]

/-- The coordinate form of `J_q`. At `q = 1` this is the specified sign selection. -/
def dualMap (q : ℝ≥0∞) (u : Vec n) : Vec n :=
  lpnorm q u ^ (2 - q.toReal) • (fun i => signedPower (q.toReal - 1) (u i))

@[simp] theorem dualMap_zero (q : ℝ≥0∞) : dualMap q (0 : Vec n) = 0 := by
  funext i
  norm_num [dualMap]

theorem dualMap_one (u : Vec n) :
    dualMap 1 u = lpnorm 1 u • (fun i => signedPower 0 (u i)) := by
  norm_num [dualMap]

@[simp] theorem dualMap_neg (hq : 1 ≤ q) (u : Vec n) : dualMap q (-u) = -dualMap q u := by
  funext i
  simp [dualMap, lpnorm_neg hq]

@[simp] theorem dualMap_two (u : Vec n) : dualMap 2 u = u := by
  funext i
  norm_num [dualMap]

/-- Euler's identity for the selected dual map. -/
theorem dualMap_pairing (hq : 1 ≤ q) (hq' : q ≠ ⊤) (u : Vec n) :
    pairing (dualMap q u) u = lpnorm q u ^ 2 := by
  by_cases hu : u = 0
  · subst u
    simp [lpnorm_zero hq]
  have hq1 : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hq' hq
  have hq0 : 0 < q.toReal := zero_lt_one.trans_le hq1
  have hn : 0 < lpnorm q u := lpnorm_pos hq hu
  unfold dualMap
  rw [pairing_smul_left]
  have hsum : pairing (fun i => signedPower (q.toReal - 1) (u i)) u =
      ∑ i, |u i| ^ q.toReal := by
    unfold pairing
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [signedPower_mul_self (sub_nonneg.mpr hq1), sub_add_cancel]
  rw [hsum, ← lpnorm_rpow_eq_sum hq0, ← Real.rpow_add hn, sub_add_cancel, Real.rpow_two]

/-- Norm identity for `J_q`, including the nonsmooth endpoint `q = 1`. -/
theorem dualMap_norm (hpq : p.HolderConjugate q) (hq' : q ≠ ⊤) (u : Vec n) :
    lpnorm p (dualMap q u) = lpnorm q u := by
  letI : p.HolderConjugate q := hpq
  have hp := ENNReal.HolderConjugate.one_le p q
  have hq := ENNReal.HolderConjugate.one_le q p
  by_cases hu : u = 0
  · subst u
    simp [lpnorm_zero hp, lpnorm_zero hq]
  have hn : 0 < lpnorm q u := lpnorm_pos hq hu
  by_cases ht : p = ⊤
  · have ho : q = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one p q).mp ht
    have hb : lpnorm q u ≤ lpnorm p (dualMap q u) :=
      le_of_mul_le_mul_right (by
        rw [← pow_two, ← dualMap_pairing hq hq' u]
        exact pairing_le_lpnorm hpq (dualMap q u) u) hn
    have hw : lpnorm ⊤ (fun i : Fin n => signedPower 0 (u i)) ≤ 1 := by
      rw [lpnorm_top, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      exact abs_signedPower_zero_le_one (u i)
    rw [ht, ho] at hb ⊢
    refine le_antisymm ?_ hb
    rw [dualMap_one, lpnorm_smul le_top, abs_of_nonneg (lpnorm_nonneg le_rfl u)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hw (lpnorm_nonneg le_rfl u)
  have hp0 := ENNReal.toReal_pos (ENNReal.HolderConjugate.ne_zero p q) ht
  have hq0 := ENNReal.toReal_pos (ENNReal.HolderConjugate.ne_zero q p) hq'
  have hr : p.toReal.HolderConjugate q.toReal := by
    simpa using ENNReal.HolderTriple.toReal 1 hp0 hq0
  let v : Vec n := fun i => signedPower (q.toReal - 1) (u i)
  have hv : lpnorm p v = lpnorm q u ^ (q.toReal - 1) := by
    rw [lpnorm_eq_sum hp0]
    have hsum : (∑ i, |v i| ^ p.toReal) = ∑ i, |u i| ^ q.toReal := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show v i = signedPower (q.toReal - 1) (u i) from rfl,
        abs_signedPower hr.symm.sub_one_pos, ← Real.rpow_mul (abs_nonneg _),
        hr.symm.sub_one_mul_conj]
    rw [hsum, ← lpnorm_rpow_eq_sum hq0, ← Real.rpow_mul hn.le,
      one_div, ← div_eq_mul_inv, hr.symm.div_conj_eq_sub_one]
  change lpnorm p (lpnorm q u ^ (2 - q.toReal) • v) = lpnorm q u
  rw [lpnorm_smul hp, abs_of_nonneg (Real.rpow_nonneg hn.le _), hv, ← Real.rpow_add hn,
    show 2 - q.toReal + (q.toReal - 1) = 1 by ring, Real.rpow_one]

/-- The defining subgradient inequality for `J_q`. -/
theorem dualMap_subgradient (hpq : p.HolderConjugate q) (hq' : q ≠ ⊤) (u v : Vec n) :
    dualPotential q u + pairing (dualMap q u) (v - u) ≤ dualPotential q v := by
  letI : p.HolderConjugate q := hpq
  have hq := ENNReal.HolderConjugate.one_le q p
  have h := pairing_le_lpnorm hpq (dualMap q u) v
  rw [dualMap_norm hpq hq' u] at h
  rw [pairing_sub_right, dualMap_pairing hq hq' u]
  unfold dualPotential
  nlinarith [sq_nonneg (lpnorm q u - lpnorm q v)]

/-- The Fenchel conjugate of the squared primal norm. Its defining supremum is finite. -/
def primalConjugate (p : ℝ≥0∞) (u : Vec n) : ℝ :=
  sSup (Set.range fun x : Vec n => pairing x u - dualPotential p x)

theorem primalConjugate_eq_dualPotential (hpq : p.HolderConjugate q) (hq' : q ≠ ⊤)
    (u : Vec n) : primalConjugate p u = dualPotential q u := by
  letI : p.HolderConjugate q := hpq
  have hq := ENNReal.HolderConjugate.one_le q p
  have hmax : IsGreatest (Set.range fun x : Vec n => pairing x u - dualPotential p x)
      (dualPotential q u) := by
    constructor
    · refine ⟨dualMap q u, ?_⟩
      simp only [dualPotential, dualMap_norm hpq hq' u, dualMap_pairing hq hq' u]
      ring
    · rintro a ⟨x, rfl⟩
      have h := pairing_le_lpnorm hpq x u
      unfold dualPotential
      nlinarith [sq_nonneg (lpnorm p x - lpnorm q u)]
  exact hmax.csSup_eq

/-- Lemma 1(a) at the nonsmooth endpoint `q = 1`, including the exact coefficient. -/
theorem dualPotential_one_expansion (u v : Vec n) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    c * dualPotential 1 (u + v) ≤ dualPotential 1 u + pairing (dualMap 1 u) v +
      (1 + 4 * c / (1 - c)) * dualPotential 1 v := by
  let a := lpnorm 1 u
  let b := lpnorm 1 v
  let K := 1 + 4 * c / (1 - c)
  have ha : 0 ≤ a := lpnorm_nonneg le_rfl u
  have hb : 0 ≤ b := lpnorm_nonneg le_rfl v
  have hc : 0 < 1 - c := sub_pos.mpr hc1
  have hK : K * (1 - c) = 1 + 3 * c := by
    dsimp [K]
    field_simp [hc.ne']
    <;> ring
  have hidentity : (a ^ 2 - 2 * a * b + K * b ^ 2 - c * (a + b) ^ 2) * (1 - c) =
      ((1 - c) * a - (1 + c) * b) ^ 2 := by
    calc
      _ = (a ^ 2 - 2 * a * b - c * (a + b) ^ 2) * (1 - c) +
          (K * (1 - c)) * b ^ 2 := by ring
      _ = _ := by rw [hK]; ring
  have hquad : c * (a + b) ^ 2 ≤ a ^ 2 - 2 * a * b + K * b ^ 2 := by
    have h := sq_nonneg ((1 - c) * a - (1 + c) * b)
    rw [← hidentity] at h
    have h' : 0 ≤ a ^ 2 - 2 * a * b + K * b ^ 2 - c * (a + b) ^ 2 :=
      le_of_mul_le_mul_right (by simpa only [zero_mul] using h) hc
    linarith
  have hnorm : lpnorm 1 (u + v) ≤ a + b := lpnorm_add_le le_rfl u v
  have hnorm2 : lpnorm 1 (u + v) ^ 2 ≤ (a + b) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hnorm)
      (add_nonneg (lpnorm_nonneg le_rfl (u + v)) (add_nonneg ha hb))]
  have hpair := abs_pairing_le_lpnorm ENNReal.HolderConjugate.top_one (dualMap 1 u) v
  rw [dualMap_norm ENNReal.HolderConjugate.top_one ENNReal.one_ne_top] at hpair
  have hpair' : -(a * b) ≤ pairing (dualMap 1 u) v := (abs_le.mp hpair).1
  have hbound := (mul_le_mul_of_nonneg_left hnorm2 hc0).trans hquad
  change c * (lpnorm 1 (u + v) ^ 2 / 2) ≤ a ^ 2 / 2 + pairing (dualMap 1 u) v + K * (b ^ 2 / 2)
  calc
    _ = (c * lpnorm 1 (u + v) ^ 2) / 2 := by ring
    _ ≤ (a ^ 2 - 2 * a * b + K * b ^ 2) / 2 := div_le_div_of_nonneg_right hbound (by norm_num)
    _ = a ^ 2 / 2 + (-(a * b)) + K * (b ^ 2 / 2) := by ring
    _ ≤ _ := add_le_add_right (add_le_add_left hpair' _) _

private theorem lpnorm_two_sq (u : Vec n) : lpnorm 2 u ^ 2 = pairing u u := by
  have h : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hs := lpnorm_rpow_eq_sum h u
  norm_num [Real.rpow_two, sq_abs] at hs
  simpa only [pairing, pow_two] using hs

/-- The Euclidean identity, which is the common endpoint of the two regimes. -/
theorem dualPotential_two_expansion (u v : Vec n) :
    dualPotential 2 (u + v) = dualPotential 2 u + pairing (dualMap 2 u) v +
      dualPotential 2 v := by
  simp only [dualMap_two, dualPotential, lpnorm_two_sq, pairing_add_left, pairing_add_right]
  rw [pairing_comm v u]
  ring

private theorem signedPower_of_nonneg {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    signedPower a x = x ^ a := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [Real.zero_rpow ha.ne']
  · simp [signedPower, not_lt_of_ge hx.le, hx.ne', abs_of_pos hx]

private theorem signedPower_of_nonpos {a x : ℝ} (ha : 0 < a) (hx : x ≤ 0) :
    signedPower a x = -(-x) ^ a := by
  rw [← neg_neg x, signedPower_neg, signedPower_of_nonneg ha (neg_nonneg.mpr hx), neg_neg]

private theorem abs_rpow_sub_rpow_le {e x y : ℝ} (he : 0 ≤ e) (he₁ : e ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : |x ^ e - y ^ e| ≤ |x - y| ^ e := by
  have hdir (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a ^ e - b ^ e ≤ |a - b| ^ e := by
    by_cases hab : b ≤ a
    · have h := Real.rpow_add_le_add_rpow (sub_nonneg.mpr hab) hb he he₁
      rw [sub_add_cancel] at h
      rw [abs_of_nonneg (sub_nonneg.mpr hab)]
      linarith
    · exact (sub_nonpos.mpr (Real.rpow_le_rpow ha (le_of_not_ge hab) he)).trans
        (Real.rpow_nonneg (abs_nonneg _) _)
  apply abs_le.mpr
  constructor
  · have h := hdir y x hy hx
    rw [abs_sub_comm y x] at h
    linarith
  · exact hdir x y hx hy

private theorem rpow_add_bound {e x y : ℝ} (he : 0 ≤ e) (he₁ : e ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : x ^ e + y ^ e ≤ 2 ^ (1 - e) * (x + y) ^ e := by
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h := (Real.concaveOn_rpow he he₁).2 (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr hy)
    hhalf hhalf (by norm_num)
  simp only [smul_eq_mul] at h
  rw [show 1 / 2 * x + 1 / 2 * y = 1 / 2 * (x + y) by ring,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) (add_nonneg hx hy)] at h
  have hconst : 2 * (1 / 2 : ℝ) ^ e = (2 : ℝ) ^ (1 - e) := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one, one_div,
      Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv]
  linarith [congrArg (fun z : ℝ => z * (x + y) ^ e) hconst]

/-- Hölder continuity of the signed power used in the relaxed dual-potential estimate. -/
theorem abs_signedPower_sub_le {e : ℝ} (he : 0 < e) (he₁ : e ≤ 1) (x y : ℝ) :
    |signedPower e x - signedPower e y| ≤ (2 : ℝ) ^ (1 - e) * |x - y| ^ e := by
  have hc : 1 ≤ (2 : ℝ) ^ (1 - e) := Real.one_le_rpow (by norm_num) (sub_nonneg.mpr he₁)
  have hsame : |x - y| ^ e ≤ (2 : ℝ) ^ (1 - e) * |x - y| ^ e := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hc
      (Real.rpow_nonneg (abs_nonneg _) e)
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · rw [signedPower_of_nonneg he hx, signedPower_of_nonneg he hy]
    exact (abs_rpow_sub_rpow_le he.le he₁ hx hy).trans hsame
  · have hy' := (lt_of_not_ge hy).le
    rw [signedPower_of_nonneg he hx, signedPower_of_nonpos he hy', sub_neg_eq_add,
      abs_of_nonneg (add_nonneg (Real.rpow_nonneg hx e) (Real.rpow_nonneg (neg_nonneg.mpr hy') e)),
      abs_of_nonneg (sub_nonneg.mpr (hy'.trans hx)), sub_eq_add_neg]
    exact rpow_add_bound he.le he₁ hx (neg_nonneg.mpr hy')
  · have hx' := (lt_of_not_ge hx).le
    rw [signedPower_of_nonpos he hx', signedPower_of_nonneg he hy,
      show -(-x) ^ e - y ^ e = -((-x) ^ e + y ^ e) by ring, abs_neg,
      abs_of_nonneg (add_nonneg (Real.rpow_nonneg (neg_nonneg.mpr hx') e) (Real.rpow_nonneg hy e)),
      abs_of_nonpos (sub_nonpos.mpr (hx'.trans hy)), show -(x - y) = -x + y by ring]
    exact rpow_add_bound he.le he₁ (neg_nonneg.mpr hx') hy
  · have hx' := (lt_of_not_ge hx).le
    have hy' := (lt_of_not_ge hy).le
    rw [signedPower_of_nonpos he hx', signedPower_of_nonpos he hy',
      show -(-x) ^ e - -(-y) ^ e = -((-x) ^ e - (-y) ^ e) by ring, abs_neg]
    have h := abs_rpow_sub_rpow_le he.le he₁ (neg_nonneg.mpr hx') (neg_nonneg.mpr hy')
    rw [show -x - -y = -(x - y) by ring, abs_neg] at h
    exact h.trans hsame

private theorem signedPower_eq_rpow_mul (a x : ℝ) : signedPower a x = |x| ^ (a - 1) * x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hx' : 0 < |x| := abs_pos.mpr hx.ne
    rw [signedPower, if_pos hx, ← sub_add_cancel a 1, Real.rpow_add hx', Real.rpow_one,
      abs_of_neg hx]
    ring
  · simp
  · have hx' : 0 < |x| := abs_pos.mpr hx.ne'
    rw [signedPower, if_neg (not_lt_of_ge hx.le), if_neg hx.ne', ← sub_add_cancel a 1,
      Real.rpow_add hx', Real.rpow_one, abs_of_pos hx]
    congr 2
    ring

private theorem hasDerivAt_abs_rpow_signed (x : ℝ) {a : ℝ} (ha : 1 < a) :
    HasDerivAt (fun t : ℝ => |t| ^ a) (a * signedPower (a - 1) x) x := by
  rw [signedPower_eq_rpow_mul, show a - 1 - 1 = a - 2 by ring, ← mul_assoc]
  exact hasDerivAt_abs_rpow x ha

/-- The scalar power estimate underlying Appendix E's coordinate sum. -/
theorem abs_rpow_add_le_linear {q : ℝ} (hq1 : 1 < q) (hq2 : q < 2) (a b : ℝ) :
    |a + b| ^ q ≤ |a| ^ q + q * signedPower (q - 1) a * b +
      (2 : ℝ) ^ (2 - q) * |b| ^ q := by
  let C := (2 : ℝ) ^ (2 - q) * |b| ^ q
  let D := q * signedPower (q - 1) a * b
  let G (t : ℝ) := C * t ^ q - (|a + t * b| ^ q - D * t)
  have hg (t : ℝ) : HasDerivAt G
      (C * (q * t ^ (q - 1)) - (q * signedPower (q - 1) (a + t * b) * b - D)) t := by
    have ht : HasDerivAt (fun s : ℝ => a + s * b) b t := by
      simpa using ((hasDerivAt_id t).mul_const b).const_add a
    have hab := (hasDerivAt_abs_rpow_signed (a + t * b) hq1).comp t ht
    have hpow : HasDerivAt (fun s : ℝ => s ^ q) (q * t ^ (q - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inr hq1.le)
    simpa [G, Function.comp_def] using
      (hpow.const_mul C).sub (hab.sub ((hasDerivAt_id t).const_mul D))
  have hg' (t : ℝ) (ht : 0 ≤ t) : 0 ≤ deriv G t := by
    rw [(hg t).deriv]
    have h := abs_signedPower_sub_le (sub_pos.mpr hq1) (by linarith : q - 1 ≤ 1) (a + t * b) a
    rw [show a + t * b - a = t * b by ring, abs_mul, abs_of_nonneg ht,
      Real.mul_rpow ht (abs_nonneg _), show 1 - (q - 1) = 2 - q by ring] at h
    have hs : (signedPower (q - 1) (a + t * b) - signedPower (q - 1) a) * b ≤
        C * t ^ (q - 1) := by
      calc
        _ ≤ |(signedPower (q - 1) (a + t * b) - signedPower (q - 1) a) * b| := le_abs_self _
        _ = |signedPower (q - 1) (a + t * b) - signedPower (q - 1) a| * |b| := abs_mul _ _
        _ ≤ ((2 : ℝ) ^ (2 - q) * (t ^ (q - 1) * |b| ^ (q - 1))) * |b| :=
          mul_le_mul_of_nonneg_right h (abs_nonneg b)
        _ = _ := by
          have hb : |b| ^ (q - 1) * |b| = |b| ^ q := by
            rw [← Real.rpow_add_one' (abs_nonneg b) (by linarith : q - 1 + 1 ≠ 0), sub_add_cancel]
          calc
            _ = (2 : ℝ) ^ (2 - q) * (|b| ^ (q - 1) * |b|) * t ^ (q - 1) := by ring
            _ = _ := by rw [hb]
    dsimp [D]
    nlinarith only [mul_le_mul_of_nonneg_left hs (by linarith : 0 ≤ q)]
  have hmono : MonotoneOn G (Set.Icc (0 : ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t _ => (hg t).continuousAt.continuousWithinAt)
      (fun t _ => (hg t).differentiableAt.differentiableWithinAt)
    rw [interior_Icc]
    exact fun t ht => hg' t ht.1.le
  have hend := hmono (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num)
    (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num) (by norm_num : (0 : ℝ) ≤ 1)
  dsimp [G] at hend
  simp only [Real.zero_rpow (by linarith : q ≠ 0), Real.one_rpow, mul_one, mul_zero,
    zero_mul, add_zero, sub_zero, zero_sub] at hend
  rw [one_mul] at hend
  dsimp [C, D] at hend
  linarith only [hend]

private theorem tangent_abs_rpow_at_pos {a q : ℝ} (ha : 0 < a) (hq : 1 < q) (x : ℝ) :
    a ^ q + q * a ^ (q - 1) * (x - a) ≤ |x| ^ q := by
  let f (z : ℝ) := |z| ^ q
  have hcv : ConvexOn ℝ Set.univ f := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ s t hs ht hst
    have habs := (convexOn_univ_norm : ConvexOn ℝ Set.univ (norm : ℝ → ℝ)).2
      (Set.mem_univ x) (Set.mem_univ y) hs ht hst
    simp only [Real.norm_eq_abs, smul_eq_mul] at habs
    have hpow := (convexOn_rpow hq.le).2 (Set.mem_Ici.mpr (abs_nonneg x))
      (Set.mem_Ici.mpr (abs_nonneg y)) hs ht hst
    simpa [f, smul_eq_mul] using
      (Real.rpow_le_rpow (abs_nonneg (s * x + t * y)) habs (by linarith : 0 ≤ q)).trans hpow
  have hd : HasDerivAt f (q * a ^ (q - 1)) a := by
    simpa [f, signedPower_of_nonneg (sub_pos.mpr hq) ha.le] using hasDerivAt_abs_rpow_signed a hq
  by_cases hx : a < x
  · have h := hcv.le_slope_of_hasDerivAt (Set.mem_univ a) (Set.mem_univ x) hx hd
    rw [slope_def_field] at h
    have h' := (le_div_iff₀ (sub_pos.mpr hx)).mp h
    dsimp [f] at h'
    rw [abs_of_pos ha] at h'
    linarith
  · rcases (le_of_not_gt hx).eq_or_lt with rfl | hx'
    · simp [abs_of_pos ha]
    · have h := hcv.slope_le_of_hasDerivAt (Set.mem_univ x) (Set.mem_univ a) hx' hd
      rw [slope_def_field] at h
      have h' := (div_le_iff₀ (sub_pos.mpr hx')).mp h
      dsimp [f] at h'
      rw [abs_of_pos ha] at h'
      linarith

private theorem blend_power_estimate {q c X T B : ℝ} (hq0 : 0 < q) (hq2 : q < 2)
    (hc0 : 0 < c) (hc1 : c < 1) (hX : 0 ≤ X) (hT : 0 ≤ T) (hB : 0 ≤ B)
    (h : X ^ q ≤ T ^ (q / 2) + (2 : ℝ) ^ (2 - q) * B ^ q) :
    c * X ^ 2 ≤ T + (2 : ℝ) ^ (2 / (q / (2 - q))) * c /
      (1 - c ^ (q / (2 - q))) ^ (1 / (q / (2 - q))) * B ^ 2 := by
  let a := q / 2
  let r := q / (2 - q)
  let w := c ^ r
  let m := 1 - w
  let K := (2 : ℝ) ^ (2 / r) * c / m ^ (1 / r)
  have ha0 : 0 < a := by dsimp [a]; positivity
  have ha1 : a < 1 := by dsimp [a]; linarith
  have hr0 : 0 < r := div_pos hq0 (sub_pos.mpr hq2)
  have hw0 : 0 < w := Real.rpow_pos_of_pos hc0 _
  have hw1 : w < 1 := Real.rpow_lt_one hc0.le hc1 hr0
  have hm0 : 0 < m := sub_pos.mpr hw1
  have hK0 : 0 ≤ K := by
    exact div_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hc0.le)
      (Real.rpow_nonneg hm0.le _)
  have hra : r * (1 - a) = a := by
    dsimp [r, a]
    field_simp [(sub_pos.mpr hq2).ne']
    <;> ring
  have hir : (1 / r) * a = 1 - a := by
    have hdiv : a / r = 1 - a := by
      apply (div_eq_iff hr0.ne').2
      linarith only [hra]
    calc
      (1 / r) * a = a / r := by ring
      _ = _ := hdiv
  have h2r : (2 / r) * a = 2 - q := by
    have hhalf : (2 : ℝ) * (1 - a) = 2 - q := by dsimp [a]; ring
    calc
      (2 / r) * a = 2 * ((1 / r) * a) := by ring
      _ = _ := by rw [hir, hhalf]
  have hwa : w ^ (1 - a) = c ^ a := by
    change (c ^ r) ^ (1 - a) = c ^ a
    rw [← Real.rpow_mul hc0.le, hra]
  have hma : m ^ (1 - a) * K ^ a = c ^ a * (2 : ℝ) ^ (2 - q) := by
    dsimp [K]
    rw [Real.div_rpow (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hc0.le)
      (Real.rpow_nonneg hm0.le _), Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) hc0.le,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), h2r, ← Real.rpow_mul hm0.le, hir]
    field_simp [(Real.rpow_pos_of_pos hm0 (1 - a)).ne']
    <;> ring
  have hweight (u v : ℝ) (hu : 0 ≤ u) (hv : 0 < v) :
      v * (u / v) ^ a = v ^ (1 - a) * u ^ a := by
    rw [Real.div_rpow hu hv.le, Real.rpow_sub hv, Real.rpow_one]
    ring
  have hBw : (B ^ (2 : ℕ)) ^ a = B ^ q := by
    rw [← Real.rpow_natCast_mul hB]
    congr 1
    dsimp [a]
    push_cast
    ring
  have hXw : (X ^ (2 : ℕ)) ^ a = X ^ q := by
    rw [← Real.rpow_natCast_mul hX]
    congr 1
    dsimp [a]
    push_cast
    ring
  have hconc := (Real.concaveOn_rpow ha0.le ha1.le).2
    (Set.mem_Ici.mpr (div_nonneg hT hw0.le))
    (Set.mem_Ici.mpr (div_nonneg (mul_nonneg hK0 (sq_nonneg B)) hm0.le))
    hw0.le hm0.le (by dsimp [m]; ring)
  simp only [smul_eq_mul] at hconc
  rw [hweight _ _ hT hw0, hweight _ _ (mul_nonneg hK0 (sq_nonneg B)) hm0,
    Real.mul_rpow hK0 (sq_nonneg B), hBw, ← mul_assoc, hwa, hma,
    show w * (T / w) = T by field_simp [hw0.ne'],
    show m * (K * B ^ 2 / m) = K * B ^ 2 by field_simp [hm0.ne']] at hconc
  change c * X ^ 2 ≤ T + K * B ^ 2
  apply (Real.rpow_le_rpow_iff (mul_nonneg hc0.le (sq_nonneg X))
    (add_nonneg hT (mul_nonneg hK0 (sq_nonneg B))) ha0).mp
  rw [Real.mul_rpow hc0.le (sq_nonneg X), hXw]
  have hmul := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hc0.le a)
  nlinarith only [hconc, hmul]

/-- Lemma 1(a) for finite `1 < q < 2`, with the paper's relaxed coefficient. -/
theorem dualPotential_relaxed_of_one_lt (hq1 : 1 < q.toReal) (hq2 : q.toReal < 2)
    (u v : Vec n) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    c * dualPotential q (u + v) ≤ dualPotential q u + pairing (dualMap q u) v +
      (1 + (2 : ℝ) ^ (2 / (q.toReal / (2 - q.toReal))) * c /
        (1 - c ^ (q.toReal / (2 - q.toReal))) ^ (1 / (q.toReal / (2 - q.toReal)))) *
        dualPotential q v := by
  let Q := q.toReal
  let r := Q / (2 - Q)
  let K := (2 : ℝ) ^ (2 / r) * c / (1 - c ^ r) ^ (1 / r)
  have hQ0 : 0 < Q := zero_lt_one.trans hq1
  have hq' : q ≠ ⊤ := (ENNReal.toReal_pos_iff.mp hQ0).2.ne
  have hq : 1 ≤ q := (ENNReal.toReal_le_toReal ENNReal.one_ne_top hq').mp (by simpa using hq1.le)
  have hK : 0 ≤ K := by
    have hr : 0 < r := div_pos hQ0 (sub_pos.mpr hq2)
    have hm : 0 ≤ 1 - c ^ r := sub_nonneg.mpr (Real.rpow_lt_one hc0.le hc1 hr).le
    exact div_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hc0.le) (Real.rpow_nonneg hm _)
  by_cases hu : u = 0
  · subst u
    simp only [zero_add, dualPotential_zero hq, dualMap_zero, pairing_zero_left, add_zero, zero_add]
    exact mul_le_mul_of_nonneg_right (by change c ≤ 1 + K; linarith)
      (dualPotential_nonneg q v)
  let A := lpnorm q u
  let B := lpnorm q v
  let P := pairing (dualMap q u) v
  let T := A ^ 2 + 2 * P + B ^ 2
  let Y := A + P / A
  let W := pairing (fun i => signedPower (Q - 1) (u i)) v
  have hA : 0 < A := lpnorm_pos hq hu
  have hB : 0 ≤ B := lpnorm_nonneg hq v
  have hpq : (ENNReal.conjExponent q).HolderConjugate q :=
    (ENNReal.HolderConjugate.conjExponent hq).symm
  have hP : |P| ≤ A * B := by
    exact (abs_pairing_le_lpnorm hpq (dualMap q u) v).trans_eq (by rw [dualMap_norm hpq hq' u])
  have hPdiv : |P / A| ≤ B := by
    rw [abs_div, abs_of_pos hA, div_le_iff₀ hA]
    simpa only [mul_comm B A] using hP
  have hPdiv2 : (P / A) ^ 2 ≤ B ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hPdiv) (add_nonneg hB (abs_nonneg (P / A))),
      sq_abs (P / A)]
  have hYT : Y ^ 2 ≤ T := by
    have hYeq : Y ^ 2 = A ^ 2 + 2 * P + (P / A) ^ 2 := by
      dsimp [Y]
      field_simp [hA.ne']
      <;> ring
    dsimp [T]
    rw [hYeq]
    linarith only [hPdiv2]
  have hT := (sq_nonneg Y).trans hYT
  have hPW : P = A ^ (2 - Q) * W := by
    unfold P dualMap
    exact pairing_smul_left _ _ _
  have hW : W = A ^ (Q - 2) * P := by
    rw [hPW, ← mul_assoc, ← Real.rpow_add hA, show Q - 2 + (2 - Q) = 0 by ring,
      Real.rpow_zero, one_mul]
  have htangent : A ^ Q + Q * W ≤ T ^ (Q / 2) := by
    have hshift : A ^ (Q - 1) * (Y - A) = W := by
      rw [hW, show Y - A = P / A by dsimp [Y]; ring]
      have hfactor := Real.rpow_add_one' hA.le (by linarith : Q - 2 + 1 ≠ 0)
      rw [show Q - 2 + 1 = Q - 1 by ring] at hfactor
      rw [hfactor]
      field_simp [hA.ne']
      <;> ring
    have habs : |Y| ^ Q = (Y ^ (2 : ℕ)) ^ (Q / 2) := by
      rw [← sq_abs Y, ← Real.rpow_natCast_mul (abs_nonneg Y)]
      congr 1
      push_cast
      ring
    have htan := tangent_abs_rpow_at_pos hA hq1 Y
    rw [mul_assoc Q, hshift, habs] at htan
    exact htan.trans (Real.rpow_le_rpow (sq_nonneg Y) hYT (by positivity))
  have hsum : lpnorm q (u + v) ^ Q ≤ A ^ Q + Q * W + (2 : ℝ) ^ (2 - Q) * B ^ Q := by
    rw [lpnorm_rpow_eq_sum hQ0 (u + v)]
    simp only [Pi.add_apply]
    calc
      _ ≤ ∑ i, (|u i| ^ Q + Q * signedPower (Q - 1) (u i) * v i +
          (2 : ℝ) ^ (2 - Q) * |v i| ^ Q) :=
        Finset.sum_le_sum fun i _ => abs_rpow_add_le_linear hq1 hq2 (u i) (v i)
      _ = _ := by
        simp only [Finset.sum_add_distrib, mul_assoc Q, ← Finset.mul_sum]
        rw [← lpnorm_rpow_eq_sum hQ0 u, ← lpnorm_rpow_eq_sum hQ0 v]
        rfl
  have hpower : lpnorm q (u + v) ^ Q ≤ T ^ (Q / 2) + (2 : ℝ) ^ (2 - Q) * B ^ Q := by
    linarith only [hsum, htangent]
  have hb := blend_power_estimate hQ0 hq2 hc0 hc1 (lpnorm_nonneg hq (u + v)) hT hB hpower
  change c * lpnorm q (u + v) ^ 2 ≤ T + K * B ^ 2 at hb
  change c * (lpnorm q (u + v) ^ 2 / 2) ≤ A ^ 2 / 2 + P + (1 + K) * (B ^ 2 / 2)
  dsimp [T] at hb
  nlinarith only [hb]

private theorem hasDerivAt_signedPower (x : ℝ) {a : ℝ} (ha : 1 < a) :
    HasDerivAt (signedPower a) (a * |x| ^ (a - 1)) x := by
  have hpos : 0 < a := zero_lt_one.trans ha
  have haway (t : ℝ) (ht : t ≠ 0) :
      HasDerivAt (signedPower a) (a * |t| ^ (a - 1)) t := by
    rcases lt_or_gt_of_ne ht with ht' | ht'
    · have hneg : 0 < -t := neg_pos.mpr ht'
      have hd := (Real.hasDerivAt_rpow_const (p := a) (Or.inl hneg.ne')).comp t (hasDerivAt_neg t)
      have hd' : HasDerivAt (fun z : ℝ => -(-z) ^ a) (a * |t| ^ (a - 1)) t := by
        simpa [Function.comp_def, abs_of_neg ht'] using hd.neg
      apply hd'.congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds ht'] with z hz
      exact signedPower_of_nonpos hpos hz.le
    · have hd : HasDerivAt (fun z : ℝ => z ^ a) (a * |t| ^ (a - 1)) t := by
        simpa [abs_of_pos ht'] using Real.hasDerivAt_rpow_const (p := a) (Or.inl ht)
      apply hd.congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds ht'] with z hz
      exact signedPower_of_nonneg hpos hz.le
  by_cases hx : x = 0
  · subst x
    refine hasDerivAt_of_hasDerivAt_of_ne haway ?_ ?_
    · have heq : signedPower a = fun t : ℝ => |t| ^ (a - 1) * t :=
        funext (signedPower_eq_rpow_mul a)
      rw [heq]
      exact (continuous_abs.continuousAt.rpow_const (Or.inr (sub_nonneg.mpr ha.le))).mul continuousAt_id
    · exact continuousAt_const.mul
        (continuous_abs.continuousAt.rpow_const (Or.inr (sub_nonneg.mpr ha.le)))
  · exact haway x hx

private theorem hasDerivAt_sum_power_line (u v : Vec n) {Q : ℝ} (hQ : 1 < Q) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∑ i, |(u + s • v) i| ^ Q)
      (Q * pairing (fun i => signedPower (Q - 1) ((u + t • v) i)) v) t := by
  have hi (i : Fin n) : HasDerivAt (fun s : ℝ => |(u + s • v) i| ^ Q)
      (Q * signedPower (Q - 1) ((u + t • v) i) * v i) t := by
    have ht : HasDerivAt (fun s : ℝ => (u + s • v) i) (v i) t := by
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
        ((hasDerivAt_id t).mul_const (v i)).const_add (u i)
    exact (hasDerivAt_abs_rpow_signed ((u + t • v) i) hQ).comp t ht
  simpa only [pairing, Finset.mul_sum, mul_assoc] using
    HasDerivAt.sum (u := Finset.univ) (fun i _ => hi i)

/-- Directional derivative of the finite `ℓ_q` regularizer, including a line through zero. -/
theorem hasDerivAt_dualPotential_line (hq1 : 1 < q.toReal) (u v : Vec n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => dualPotential q (u + s • v))
      (pairing (dualMap q (u + t • v)) v) t := by
  let Q := q.toReal
  have hQ0 : 0 < Q := zero_lt_one.trans hq1
  have hq' : q ≠ ⊤ := (ENNReal.toReal_pos_iff.mp hQ0).2.ne
  have hq : 1 ≤ q := (ENNReal.toReal_le_toReal ENNReal.one_ne_top hq').mp (by simpa using hq1.le)
  by_cases hz : u + t • v = 0
  · have hline (s : ℝ) : u + s • v = (s - t) • v := by
      calc
        _ = (u + t • v) + (s • v - t • v) := by abel
        _ = _ := by rw [hz, zero_add, sub_smul]
    have heq : (fun s : ℝ => dualPotential q (u + s • v)) =
        fun s : ℝ => (s - t) ^ 2 * dualPotential q v := by
      funext s
      rw [hline, dualPotential, lpnorm_smul hq, mul_pow, sq_abs]
      unfold dualPotential
      ring
    rw [heq, hz, dualMap_zero, pairing_zero_left]
    simpa using (((hasDerivAt_id t).sub_const t).pow 2).mul_const (dualPotential q v)
  let S (s : ℝ) := ∑ i, |(u + s • v) i| ^ Q
  let W := pairing (fun i => signedPower (Q - 1) ((u + t • v) i)) v
  have hS (s : ℝ) : S s = lpnorm q (u + s • v) ^ Q := (lpnorm_rpow_eq_sum hQ0 _).symm
  have hS0 : S t ≠ 0 := by
    rw [hS t]
    exact (Real.rpow_pos_of_pos (lpnorm_pos hq hz) _).ne'
  have hΦ : (fun s : ℝ => dualPotential q (u + s • v)) =
      fun s : ℝ => (S s) ^ (2 / Q) / 2 := by
    funext s
    rw [hS, ← Real.rpow_mul (lpnorm_nonneg hq _), show Q * (2 / Q) = 2 by
      field_simp [hQ0.ne']]
    rw [Real.rpow_two]
    rfl
  have hder : HasDerivAt S (Q * W) t := hasDerivAt_sum_power_line u v hq1 t
  rw [hΦ]
  convert (hder.rpow_const (p := 2 / Q) (Or.inl hS0)).div_const 2 using 1
  rw [hS, ← Real.rpow_mul (lpnorm_nonneg hq _), show Q * (2 / Q - 1) = 2 - Q by
    field_simp [hQ0.ne'] <;> ring]
  change pairing (lpnorm q (u + t • v) ^ (2 - Q) • _) v = _
  rw [pairing_smul_left]
  change lpnorm q (u + t • v) ^ (2 - Q) * W = _
  field_simp [hQ0.ne']
  <;> ring

private theorem weighted_quadratic_le {q : ℝ≥0∞} (hq2 : 2 < q.toReal) (x v : Vec n) :
    (∑ i, |x i| ^ (q.toReal - 2) * (v i) ^ 2) ≤
      (∑ i, |x i| ^ q.toReal) ^ (1 - 2 / q.toReal) * lpnorm q v ^ 2 := by
  let Q := q.toReal
  let a := (Q - 2) / Q
  let b := 2 / Q
  have hQ : 0 < Q := by dsimp [Q]; linarith
  have hdiff : 0 < Q - 2 := sub_pos.mpr hq2
  have ha : 0 < a := div_pos hdiff hQ
  have hb : 0 < b := div_pos (by norm_num) hQ
  have hab : a + b = 1 := by
    dsimp [a, b]
    field_simp [hQ.ne']
    <;> ring
  have haQ : (Q - 2) * a⁻¹ = Q := by
    dsimp [a]
    field_simp [hdiff.ne', hQ.ne']
  have hbQ : 2 * b⁻¹ = Q := by
    dsimp [b]
    field_simp [hQ.ne']
  have hpq := Real.HolderConjugate.inv_inv ha hb hab
  have H := Real.inner_le_Lp_mul_Lq Finset.univ (fun i => |x i| ^ (Q - 2))
    (fun i => (v i) ^ (2 : ℕ)) hpq
  have habs₁ (i : Fin n) : |(|x i| ^ (Q - 2))| = |x i| ^ (Q - 2) :=
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
  have habs₂ (i : Fin n) : |(v i) ^ (2 : ℕ)| = (v i) ^ (2 : ℕ) :=
    abs_of_nonneg (sq_nonneg _)
  simp_rw [habs₁, habs₂, one_div, inv_inv, ← Real.rpow_mul (abs_nonneg _), haQ] at H
  have hB (i : Fin n) : ((v i) ^ (2 : ℕ)) ^ b⁻¹ = |v i| ^ Q := by
    rw [← sq_abs (v i), ← Real.rpow_natCast_mul (abs_nonneg _)]
    norm_num only [Nat.cast_ofNat]
    rw [hbQ]
  simp_rw [hB] at H
  have hA : a = 1 - 2 / Q := by dsimp [b] at hab; linarith only [hab]
  rw [hA, ← lpnorm_rpow_eq_sum hQ v, ← Real.rpow_mul (lpnorm_nonneg
    ((ENNReal.toReal_le_toReal ENNReal.one_ne_top (ENNReal.toReal_pos_iff.mp hQ).2.ne).mp
      (by dsimp [Q] at hQ hq2; simpa using (by linarith : 1 ≤ q.toReal))) v),
    show Q * b = 2 by dsimp [b]; field_simp [hQ.ne'], Real.rpow_two] at H
  exact H

private theorem derivative_dualMap_line_le (hq2 : 2 < q.toReal) (u v : Vec n) (t : ℝ) :
    ∃ d : ℝ, HasDerivAt (fun s : ℝ => pairing (dualMap q (u + s • v)) v) d t ∧
      d ≤ (q.toReal - 1) * lpnorm q v ^ 2 := by
  let Q := q.toReal
  have hQ1 : 1 < Q := lt_trans (by norm_num) hq2
  have hQ0 : 0 < Q := zero_lt_one.trans hQ1
  have hq' : q ≠ ⊤ := (ENNReal.toReal_pos_iff.mp hQ0).2.ne
  have hq : 1 ≤ q := (ENNReal.toReal_le_toReal ENNReal.one_ne_top hq').mp (by simpa using hQ1.le)
  let Z (s : ℝ) := u + s • v
  let Φ (s : ℝ) := dualPotential q (Z s)
  let Ψ (s : ℝ) := pairing (dualMap q (Z s)) v
  by_cases hz : Z t = 0
  · have hline (s : ℝ) : Z s = (s - t) • v := by
      calc
        _ = Z t + (s • v - t • v) := by dsimp [Z]; abel
        _ = _ := by rw [hz, zero_add, sub_smul]
    have hΦ : Φ = fun s : ℝ => (s - t) ^ 2 * dualPotential q v := by
      funext s
      simp only [Φ, hline, dualPotential, lpnorm_smul hq, mul_pow, sq_abs]
      ring
    have hΨ : Ψ = fun s : ℝ => (s - t) * lpnorm q v ^ 2 := by
      funext s
      have h := (((hasDerivAt_id s).sub_const t).pow 2).mul_const (dualPotential q v)
      have h' := (hasDerivAt_dualPotential_line hQ1 u v s).deriv
      change deriv Φ s = Ψ s at h'
      simp only [id_eq] at h
      rw [hΦ, h.deriv] at h'
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, dualPotential] at h'
      linarith only [h']
    refine ⟨lpnorm q v ^ 2, ?_, ?_⟩
    · change HasDerivAt Ψ _ t
      rw [hΨ]
      simpa using ((hasDerivAt_id t).sub_const t).mul_const (lpnorm q v ^ 2)
    · nlinarith only [mul_nonneg (show 0 ≤ Q - 2 by linarith only [hq2])
        (sq_nonneg (lpnorm q v))]
  let S (s : ℝ) := ∑ i, |Z s i| ^ Q
  let W (s : ℝ) := pairing (fun i => signedPower (Q - 1) (Z s i)) v
  let U := ∑ i, |Z t i| ^ (Q - 2) * (v i) ^ 2
  let e := 2 / Q - 1
  have hS (s : ℝ) : S s = lpnorm q (Z s) ^ Q := (lpnorm_rpow_eq_sum hQ0 _).symm
  have hS0 : 0 < S t := by rw [hS]; exact Real.rpow_pos_of_pos (lpnorm_pos hq hz) _
  have he : e < 0 := by
    dsimp [e]
    have hdiv : 2 / Q < 1 := (div_lt_iff₀ hQ0).mpr (by simpa using hq2)
    linarith only [hdiv]
  have hΨ : Ψ = fun s : ℝ => (S s) ^ e * W s := by
    funext s
    simp only [Ψ, dualMap, pairing_smul_left, W]
    rw [hS, ← Real.rpow_mul (lpnorm_nonneg hq _), show Q * e = 2 - Q by
      dsimp [e]; field_simp [hQ0.ne']]
  have hSd : HasDerivAt S (Q * W t) t := hasDerivAt_sum_power_line u v hQ1 t
  have hWd : HasDerivAt W ((Q - 1) * U) t := by
    have hi (i : Fin n) : HasDerivAt (fun s : ℝ => signedPower (Q - 1) (Z s i) * v i)
        ((Q - 1) * |Z t i| ^ (Q - 2) * (v i) ^ 2) t := by
      have hz' : HasDerivAt (fun s : ℝ => Z s i) (v i) t := by
        simpa [Z, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
          ((hasDerivAt_id t).mul_const (v i)).const_add (u i)
      have htemp := (hasDerivAt_signedPower (Z t i) (show 1 < Q - 1 by linarith only [hq2])).comp t hz'
      convert htemp.mul_const (v i) using 1
      rw [show Q - 1 - 1 = Q - 2 by ring]
      ring
    simpa [W, U, pairing, Finset.mul_sum, mul_assoc] using
      HasDerivAt.sum (u := Finset.univ) (fun i _ => hi i)
  have hder := (hSd.rpow_const (p := e) (Or.inl hS0.ne')).mul hWd
  rw [← hΨ] at hder
  refine ⟨_, hder, ?_⟩
  have hneg : Q * W t * e * S t ^ (e - 1) * W t ≤ 0 := by
    have h := mul_nonpos_of_nonpos_of_nonneg he.le
      (mul_nonneg hQ0.le (mul_nonneg (sq_nonneg (W t)) (Real.rpow_nonneg hS0.le (e - 1))))
    nlinarith only [h]
  have hU := weighted_quadratic_le hq2 (Z t) v
  change U ≤ S t ^ (1 - 2 / Q) * lpnorm q v ^ 2 at hU
  have hSone : S t ^ e * S t ^ (1 - 2 / Q) = 1 := by
    rw [← Real.rpow_add hS0, show e + (1 - 2 / Q) = 0 by dsimp [e]; ring, Real.rpow_zero]
  have haux := mul_le_mul_of_nonneg_left hU (Real.rpow_nonneg hS0.le e)
  rw [← mul_assoc, hSone, one_mul] at haux
  have hbound := mul_le_mul_of_nonneg_left haux (show 0 ≤ Q - 1 by linarith only [hQ1])
  nlinarith only [hneg, hbound]

/-- Lemma 1(b), the sharp smooth dual-potential estimate for finite `q ≥ 2`. -/
theorem dualPotential_smooth (hq2 : 2 ≤ q.toReal) (u v : Vec n) :
    dualPotential q (u + v) ≤ dualPotential q u + pairing (dualMap q u) v +
      (q.toReal - 1) * dualPotential q v := by
  have hq1 : 1 < q.toReal := lt_of_lt_of_le (by norm_num) hq2
  have hq' : q ≠ ⊤ := (ENNReal.toReal_pos_iff.mp (zero_lt_one.trans hq1)).2.ne
  by_cases heq : q.toReal = 2
  · have hqeq : q = 2 := (ENNReal.toReal_eq_toReal hq' (by simp)).mp (by simpa using heq)
    subst q
    norm_num [dualPotential_two_expansion]
  have hstrict : 2 < q.toReal := lt_of_le_of_ne hq2 (Ne.symm heq)
  let C := (q.toReal - 1) * lpnorm q v ^ 2
  let Φ (t : ℝ) := dualPotential q (u + t • v)
  let Ψ (t : ℝ) := pairing (dualMap q (u + t • v)) v
  let G (t : ℝ) := C * t - Ψ t
  have hg (t : ℝ) : ∃ d : ℝ, HasDerivAt G d t ∧ 0 ≤ d := by
    obtain ⟨d, hd, hdb⟩ := derivative_dualMap_line_le hstrict u v t
    refine ⟨C - d, ?_, sub_nonneg.mpr hdb⟩
    simpa [G, Ψ] using ((hasDerivAt_id t).const_mul C).sub hd
  have hmon : Monotone G := by
    apply monotone_of_deriv_nonneg
    · intro t
      obtain ⟨d, hd, _⟩ := hg t
      exact hd.differentiableAt
    · intro t
      obtain ⟨d, hd, hd0⟩ := hg t
      rwa [hd.deriv]
  let H (t : ℝ) := Ψ 0 * t + (C / 2) * t ^ 2 - Φ t
  have hH (t : ℝ) : HasDerivAt H (Ψ 0 + C * t - Ψ t) t := by
    have hlin := (hasDerivAt_id t).const_mul (Ψ 0)
    have hquad := ((hasDerivAt_id t).pow 2).const_mul (C / 2)
    have hpot := hasDerivAt_dualPotential_line hq1 u v t
    convert (hlin.add hquad).sub hpot using 1 <;> simp [H, Φ, Ψ] <;> ring
  have hmono : MonotoneOn H (Set.Icc (0 : ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t _ => (hH t).continuousAt.continuousWithinAt)
      (fun t _ => (hH t).differentiableAt.differentiableWithinAt)
    rw [interior_Icc]
    intro t ht
    rw [(hH t).deriv]
    have h := hmon ht.1.le
    dsimp [G] at h
    linarith
  have h := hmono (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num)
    (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num) (by norm_num : (0 : ℝ) ≤ 1)
  dsimp [H, Φ, Ψ, C] at h
  simp only [zero_smul, one_smul, add_zero, one_pow, zero_pow (by decide : (2 : ℕ) ≠ 0),
    mul_zero, mul_one, zero_add] at h
  unfold dualPotential at *
  nlinarith only [h]

end A2ODA
