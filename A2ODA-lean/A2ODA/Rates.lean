import Mathlib
import A2ODA.Weights

/-! Scalar estimates for the A²ODA convergence proof. -/

open scoped BigOperators NNReal

namespace A2ODA

noncomputable section

/-- The scalar sublinear Grönwall estimate used to solve the self-bounding rate. -/
theorem scalarGronwall {a b c ν : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (_hν : 0 ≤ ν) (hν₁ : ν < 1) (h : a ≤ b + c * a ^ ν) :
    a ≤ 2 * b + (2 * c) ^ (1 / (1 - ν)) := by
  have hexp : 0 < 1 - ν := by linarith
  by_cases hab : a ≤ 2 * b
  · exact hab.trans (le_add_of_nonneg_right (by positivity))
  have ha' : 0 < a := lt_of_le_of_lt (by positivity : 0 ≤ 2 * b) (lt_of_not_ge hab)
  have hsplit : a ^ (1 - ν) * a ^ ν = a := by
    rw [← Real.rpow_add ha', sub_add_cancel, Real.rpow_one]
  have hpow : a ^ (1 - ν) ≤ 2 * c := by
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos ha' ν)
    rw [hsplit]
    linarith
  have hroot := Real.rpow_le_rpow (Real.rpow_nonneg ha _) hpow
    (show 0 ≤ 1 / (1 - ν) by positivity)
  rw [← Real.rpow_mul ha, show (1 - ν) * (1 / (1 - ν)) = 1 by
    field_simp [hexp.ne'], Real.rpow_one] at hroot
  linarith

theorem averagingWeight_compare {m : ℝ} {k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) :
    (k : ℝ) ^ (m - 1) / (m - 1) ^ (m - 1) ≤ averagingWeight m k ∧
      averagingWeight m k ≤ (k : ℝ) ^ (m - 1) := by
  have hm' : 0 < m - 1 := by linarith
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ : (0 : ℝ) ≤ k := by positivity
  have hsub : 0 ≤ (k : ℝ) - 1 := by linarith
  unfold averagingWeight
  constructor
  · rw [← Real.div_rpow hk₀ hm'.le]
    refine Real.rpow_le_rpow (by positivity) ?_ hm'.le
    apply (div_le_iff₀ hm').mpr
    rw [add_mul, one_mul, div_mul_cancel₀ _ hm'.ne']
    linarith
  · refine Real.rpow_le_rpow (by positivity) ?_ hm'.le
    have hdiv : ((k : ℝ) - 1) / (m - 1) ≤ (k : ℝ) - 1 := by
      apply (div_le_iff₀ hm').mpr
      nlinarith [mul_nonneg hsub (show 0 ≤ m - 2 by linarith)]
    linarith

private theorem integral_power_le_sum (m : ℝ) (hm : 2 ≤ m) (k : ℕ) :
    (k : ℝ) ^ m / m ≤ ∑ i ∈ Finset.range k, ((i + 1 : ℕ) : ℝ) ^ (m - 1) := by
  have hmono : MonotoneOn (fun x : ℝ => x ^ (m - 1)) (Set.Icc (0 : ℝ) (0 + (k : ℝ))) :=
    fun _ hx _ _ hxy => Real.rpow_le_rpow hx.1 hxy (by linarith)
  have hsum : (∫ x in (0 : ℝ)..(k : ℝ), x ^ (m - 1)) ≤
      ∑ i ∈ Finset.range k, ((i + 1 : ℕ) : ℝ) ^ (m - 1) := by
    simpa only [zero_add] using hmono.integral_le_sum
  rw [integral_rpow (Or.inl (show -1 < m - 1 by linarith)), sub_add_cancel,
    Real.zero_rpow (show m ≠ 0 by linarith), sub_zero] at hsum
  exact hsum

theorem weightLowerConstant_pos {m : ℝ} (hm : 2 ≤ m) : 0 < weightLowerConstant m := by
  unfold weightLowerConstant
  have : 0 < m := by linarith
  have : 0 < m - 1 := by linarith
  positivity

theorem cumulativeWeight_compare {m : ℝ} (hm : 2 ≤ m) (k : ℕ) :
    weightLowerConstant m * (k : ℝ) ^ m ≤ cumulativeWeight m k ∧
      cumulativeWeight m k ≤ (k : ℝ) ^ m := by
  have hm' : 0 < m - 1 := by linarith
  have hm₀ : 0 < m := by linarith
  have hbase : 0 < (m - 1) ^ (m - 1) := by positivity
  constructor
  · calc
      _ = ((k : ℝ) ^ m / m) / (m - 1) ^ (m - 1) := by
        unfold weightLowerConstant
        field_simp [hm₀.ne', hbase.ne']
        <;> ring
      _ ≤ (∑ i ∈ Finset.range k, ((i + 1 : ℕ) : ℝ) ^ (m - 1)) / (m - 1) ^ (m - 1) :=
        div_le_div_of_nonneg_right (integral_power_le_sum m hm k) hbase.le
      _ = ∑ i ∈ Finset.range k, ((i + 1 : ℕ) : ℝ) ^ (m - 1) / (m - 1) ^ (m - 1) := by
        rw [Finset.sum_div]
      _ ≤ cumulativeWeight m k := Finset.sum_le_sum fun i _ =>
        (averagingWeight_compare hm (by omega : 1 ≤ i + 1)).1
  · by_cases hk : k = 0
    · subst k
      simp [Real.zero_rpow hm₀.ne']
    have hk₀ : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    calc
      cumulativeWeight m k ≤ ∑ _ ∈ Finset.range k, (k : ℝ) ^ (m - 1) := by
        apply Finset.sum_le_sum
        intro i hi
        have hik : (i + 1 : ℕ) ≤ k := Nat.succ_le_of_lt (Finset.mem_range.mp hi)
        exact (averagingWeight_compare hm (by omega : 1 ≤ i + 1)).2.trans
          (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hik) hm'.le)
      _ = (k : ℝ) ^ m := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [mul_comm, ← Real.rpow_add_one hk₀, sub_add_cancel]

private theorem rpow_square {x e : ℝ} (hx : 0 ≤ x) :
    (x ^ e) ^ 2 = x ^ (2 * e) := by
  rw [← Real.rpow_mul_natCast hx]
  norm_num
  rw [mul_comm]

theorem normalizedWeight_compare {m : ℝ} {k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k) :
    (k : ℝ) ^ (m - 2) / (2 * (m - 1) ^ (2 * m - 2)) ≤ normalizedWeight m k ∧
      normalizedWeight m k ≤ normalizedWeightUpperConstant m * (k : ℝ) ^ (m - 2) := by
  have hm' : 0 < m - 1 := by linarith
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ : (0 : ℝ) < k := by linarith
  have hkprev : 1 ≤ k - 1 := by omega
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one]
  have hc := weightLowerConstant_pos hm
  have ha := cumulativeWeight_pos hm hkprev
  have hWeight := averagingWeight_pos hm (by omega : 1 ≤ k)
  have hbound := averagingWeight_compare hm (by omega : 1 ≤ k)
  have hAm := cumulativeWeight_compare hm (k - 1)
  rw [hcast] at hAm
  have hprev : 0 ≤ (k : ℝ) - 1 := by linarith
  have hkpow : 0 < (k : ℝ) ^ m := by positivity
  have hpow : (k : ℝ) ^ (2 * (m - 1)) = (k : ℝ) ^ m * (k : ℝ) ^ (m - 2) := by
    rw [← Real.rpow_add hk₀]
    congr 1
    ring
  have hmexp : 0 ≤ m := by linarith
  unfold normalizedWeight
  constructor
  · have hdenom : 2 * cumulativeWeight m (k - 1) ≤ 2 * (k : ℝ) ^ m := by
      have h := hAm.2.trans <| Real.rpow_le_rpow hprev (sub_le_self _ zero_le_one) hmexp
      linarith
    calc
      _ = ((k : ℝ) ^ (m - 1) / (m - 1) ^ (m - 1)) ^ 2 / (2 * (k : ℝ) ^ m) := by
        rw [div_pow, rpow_square hk₀.le, rpow_square hm'.le, hpow,
          show 2 * (m - 1) = 2 * m - 2 by ring]
        have hmden : 0 < (m - 1) ^ (2 * m - 2) := by positivity
        field_simp [hkpow.ne', hmden.ne']
        <;> ring
      _ ≤ _ := div_le_div₀ (sq_nonneg _)
        ((sq_le_sq₀ (by positivity) hWeight.le).mpr hbound.1) (by positivity) hdenom
  · have hhalf : (k : ℝ) / 2 ≤ (k : ℝ) - 1 := by linarith
    have hlower : weightLowerConstant m * ((k : ℝ) / 2) ^ m ≤ cumulativeWeight m (k - 1) :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hhalf hmexp) hc.le).trans hAm.1
    have htwo : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - 1) * 2 := by
      rw [← Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0), sub_add_cancel]
    calc
      _ ≤ ((k : ℝ) ^ (m - 1)) ^ 2 / (2 * (weightLowerConstant m * ((k : ℝ) / 2) ^ m)) :=
        div_le_div₀ (sq_nonneg _) ((sq_le_sq₀ hWeight.le (by positivity)).mpr hbound.2)
          (by positivity) (by linarith)
      _ = _ := by
        unfold normalizedWeightUpperConstant
        rw [rpow_square hk₀.le, hpow, Real.div_rpow hk₀.le (by norm_num), htwo]
        have ht : 0 < (2 : ℝ) ^ (m - 1) := by positivity
        field_simp [hc.ne', hkpow.ne', ht.ne']
        <;> ring

/-- All the displayed estimates of the paper's weight lemma. -/
theorem weightsEstimates {m : ℝ} {k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k) :
    (1 ≤ averagingWeight m k / averagingWeight m (k - 1) ∧
      averagingWeight m k / averagingWeight m (k - 1) ≤ Real.exp 1) ∧
    (weightLowerConstant m * (k : ℝ) ^ m ≤ cumulativeWeight m k ∧
      cumulativeWeight m k ≤ (k : ℝ) ^ m) ∧
    ((k : ℝ) ^ (m - 2) / (2 * (m - 1) ^ (2 * m - 2)) ≤ normalizedWeight m k ∧
      normalizedWeight m k ≤ normalizedWeightUpperConstant m * (k : ℝ) ^ (m - 2)) :=
  ⟨averagingWeight_ratio hm hk, cumulativeWeight_compare hm k, normalizedWeight_compare hm hk⟩

/-- Sum of the powers of the integers from 2 through T. -/
def tailPowerSum (β : ℝ) (T : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ico 1 T, ((i + 1 : ℕ) : ℝ) ^ β

private theorem tailPowerSum_le_integral {β : ℝ} {T : ℕ} (hβ : β ≤ 0) (hT : 1 ≤ T) :
    tailPowerSum β T ≤ ∫ x in (1 : ℝ)..(T : ℝ), x ^ β := by
  have hanti : AntitoneOn (fun x : ℝ => x ^ β) (Set.Icc (↑(1 : ℕ) : ℝ) (T : ℝ)) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (by
      have hx' : (1 : ℝ) ≤ x := by simpa using hx.1
      exact zero_lt_one.trans_le hx') hxy hβ
  simpa only [Nat.cast_one, tailPowerSum] using hanti.sum_le_integral_Ico hT

/-- For exponents below −1, the tail power sum stays bounded. -/
theorem tailPowerSum_subcritical {β : ℝ} {T : ℕ} (hβ : β < -1) (hT : 1 ≤ T) :
    tailPowerSum β T ≤ -1 / (β + 1) := by
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hzero : (0 : ℝ) ∉ Set.uIcc (1 : ℝ) (T : ℝ) := by
    rw [Set.uIcc_of_le hT']
    simp
  calc
    _ ≤ ∫ x in (1 : ℝ)..(T : ℝ), x ^ β := tailPowerSum_le_integral (by linarith) hT
    _ = ((T : ℝ) ^ (β + 1) - 1) / (β + 1) := by
      rw [integral_rpow (Or.inr ⟨hβ.ne, hzero⟩), Real.one_rpow]
    _ ≤ _ := (div_le_div_right_of_neg (show β + 1 < 0 by linarith)).mpr (by
      have h := Real.rpow_nonneg (show (0 : ℝ) ≤ T by positivity) (β + 1)
      linarith)

/-- The critical exponent gives exactly the logarithmic upper bound in the paper. -/
theorem tailPowerSum_critical {T : ℕ} (hT : 1 ≤ T) :
    tailPowerSum (-1) T ≤ Real.log (T : ℝ) := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  calc
    _ ≤ ∫ x in (1 : ℝ)..(T : ℝ), x ^ (-1 : ℝ) := tailPowerSum_le_integral (by norm_num) hT
    _ = _ := by
      simp_rw [Real.rpow_neg_one]
      rw [integral_inv_of_pos zero_lt_one hT', div_one]

/-- Above the critical exponent, the power sum has order T^(β+1). -/
theorem tailPowerSum_supercritical {β : ℝ} {T : ℕ} (hβ : -1 < β) (hT : 1 ≤ T) :
    tailPowerSum β T ≤ max 1 (1 / (β + 1)) * (T : ℝ) ^ (β + 1) := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hpos : 0 < β + 1 := by linarith
  by_cases hb₀ : 0 ≤ β
  · calc
      _ ≤ ∑ _ ∈ Finset.Ico 1 T, (T : ℝ) ^ β := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' : i + 1 ≤ T := Nat.succ_le_of_lt (Finset.mem_Ico.mp hi).2
        exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hi') hb₀
      _ = ((T - 1 : ℕ) : ℝ) * (T : ℝ) ^ β := by
        simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ (T : ℝ) * (T : ℝ) ^ β :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le T 1) (by positivity)
      _ = (T : ℝ) ^ (β + 1) := by rw [Real.rpow_add_one hT'.ne', mul_comm]
      _ ≤ _ := by
        nth_rw 1 [← one_mul ((T : ℝ) ^ (β + 1))]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · calc
      _ ≤ ∫ x in (1 : ℝ)..(T : ℝ), x ^ β := tailPowerSum_le_integral (by linarith) hT
      _ = ((T : ℝ) ^ (β + 1) - 1) / (β + 1) := by rw [integral_rpow (Or.inl hβ), Real.one_rpow]
      _ ≤ (T : ℝ) ^ (β + 1) / (β + 1) := div_le_div_of_nonneg_right (by linarith) hpos.le
      _ ≤ _ := by
        rw [div_eq_mul_inv, mul_comm, ← one_div]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Finite dual exponent for the regularization sequence when `q < 2`. -/
def rateExponent (q : ℝ) : ℝ := q / (2 - q)

theorem rateExponent_ge_one {q : ℝ} (hq : 1 ≤ q) (hq₂ : q < 2) : 1 ≤ rateExponent q := by
  apply (le_div_iff₀ (show 0 < 2 - q by linarith)).mpr
  linarith

private def tailMax (T : ℕ) (u : ℕ → ℝ) : ℝ :=
  ((Finset.Ico 1 T).sup (fun i => (|u (i + 1)|).toNNReal) : ℝ≥0)

private theorem tailMax_le {T : ℕ} {u : ℕ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ k, 2 ≤ k → k ≤ T → |u k| ≤ a) : tailMax T u ≤ a := by
  have hs : (Finset.Ico 1 T).sup (fun i => (|u (i + 1)|).toNNReal) ≤ a.toNNReal := by
    refine Finset.sup_le fun i hi => Real.toNNReal_le_toNNReal ?_
    rcases Finset.mem_Ico.mp hi with ⟨hl, hh⟩
    exact h (i + 1) (by omega) (by omega)
  have hcast : (((Finset.Ico 1 T).sup (fun i => (|u (i + 1)|).toNNReal) : ℝ≥0) : ℝ) ≤
      (a.toNNReal : ℝ) := by exact_mod_cast hs
  simpa only [tailMax, Real.coe_toNNReal a ha] using hcast

private theorem tailMax_lower {T k : ℕ} {u : ℕ → ℝ} (hk : 2 ≤ k) (hkT : k ≤ T) :
    |u k| ≤ tailMax T u := by
  have hi : k - 1 ∈ Finset.Ico 1 T := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hs : (|u ((k - 1) + 1)|).toNNReal ≤
      (Finset.Ico 1 T).sup (fun i => (|u (i + 1)|).toNNReal) :=
    Finset.le_sup (f := fun i => (|u (i + 1)|).toNNReal) hi
  have hcast : ((|u ((k - 1) + 1)|).toNNReal : ℝ) ≤ tailMax T u := by exact_mod_cast hs
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k), Real.coe_toNNReal _ (abs_nonneg _)] at hcast
  exact hcast

/-- The ℓᵣ norm of `(u₂,…,u_T)`, with empty norm zero and the max norm when `2 ≤ q`. -/
def tailNorm (q : ℝ) (T : ℕ) (u : ℕ → ℝ) : ℝ :=
  if q < 2 then
    (∑ i ∈ Finset.Ico 1 T, |u (i + 1)| ^ rateExponent q) ^ (1 / rateExponent q)
  else tailMax T u

theorem tailNorm_nonneg (q : ℝ) (T : ℕ) (u : ℕ → ℝ) : 0 ≤ tailNorm q T u := by
  simp only [tailNorm]
  split
  · positivity
  · exact NNReal.coe_nonneg _

theorem tailNorm_eq_rpow {q : ℝ} {T : ℕ} {u : ℕ → ℝ} (hq : q < 2)
    (hu : ∀ k, 2 ≤ k → k ≤ T → 0 ≤ u k) :
    tailNorm q T u =
      (∑ i ∈ Finset.Ico 1 T, u (i + 1) ^ rateExponent q) ^ (1 / rateExponent q) := by
  rw [tailNorm, if_pos hq]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rcases Finset.mem_Ico.mp hi with ⟨hl, hh⟩
  rw [abs_of_nonneg (hu (i + 1) (by omega) (by omega))]

theorem tailNorm_max_upper {q a : ℝ} {T : ℕ} {u : ℕ → ℝ} (hq : 2 ≤ q) (ha : 0 ≤ a)
    (hu : ∀ k, 2 ≤ k → k ≤ T → |u k| ≤ a) : tailNorm q T u ≤ a := by
  rw [tailNorm, if_neg (not_lt.mpr hq)]
  exact tailMax_le ha hu

theorem tailNorm_mono_abs {q : ℝ} {T : ℕ} {u v : ℕ → ℝ} (hq : 1 ≤ q)
    (h : ∀ k, 2 ≤ k → k ≤ T → |u k| ≤ |v k|) : tailNorm q T u ≤ tailNorm q T v := by
  by_cases hq₂ : q < 2
  · rw [tailNorm, if_pos hq₂, tailNorm, if_pos hq₂]
    have hr := rateExponent_ge_one hq hq₂
    have hr₀ : 0 < rateExponent q := by linarith
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    refine Finset.sum_le_sum fun i hi => ?_
    rcases Finset.mem_Ico.mp hi with ⟨hl, hh⟩
    exact Real.rpow_le_rpow (abs_nonneg _) (h (i + 1) (by omega) (by omega)) hr₀.le
  · rw [tailNorm, if_neg hq₂, tailNorm, if_neg hq₂]
    exact tailMax_le (NNReal.coe_nonneg _) fun k hk hkT => (h k hk hkT).trans (tailMax_lower hk hkT)

theorem tailNorm_mono_nonneg {q : ℝ} {T : ℕ} {u v : ℕ → ℝ} (hq : 1 ≤ q)
    (hu : ∀ k, 2 ≤ k → k ≤ T → 0 ≤ u k) (h : ∀ k, 2 ≤ k → k ≤ T → u k ≤ v k) :
    tailNorm q T u ≤ tailNorm q T v :=
  tailNorm_mono_abs hq fun k hk hkT => by
    rw [abs_of_nonneg (hu k hk hkT), abs_of_nonneg ((hu k hk hkT).trans (h k hk hkT))]
    exact h k hk hkT

theorem tailNorm_mono_index {q : ℝ} {T U : ℕ} (hq : 1 ≤ q) (hTU : T ≤ U) (u : ℕ → ℝ) :
    tailNorm q T u ≤ tailNorm q U u := by
  by_cases hq₂ : q < 2
  · rw [tailNorm, if_pos hq₂, tailNorm, if_pos hq₂]
    have hr := rateExponent_ge_one hq hq₂
    have hr₀ : 0 < rateExponent q := by linarith
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) (by intros; positivity)
    rcases Finset.mem_Ico.mp hi with ⟨hl, hh⟩
    exact Finset.mem_Ico.mpr ⟨hl, hh.trans_le hTU⟩
  · rw [tailNorm, if_neg hq₂, tailNorm, if_neg hq₂]
    exact tailMax_le (NNReal.coe_nonneg _) fun k hk hkT => tailMax_lower hk (hkT.trans hTU)

theorem tailNorm_add_le {q : ℝ} (hq : 1 ≤ q) (T : ℕ) (u v : ℕ → ℝ) :
    tailNorm q T (fun k => u k + v k) ≤ tailNorm q T u + tailNorm q T v := by
  by_cases hq₂ : q < 2
  · simpa only [tailNorm, if_pos hq₂] using
      Real.Lp_add_le (Finset.Ico 1 T) (fun i => u (i + 1)) (fun i => v (i + 1))
        (rateExponent_ge_one hq hq₂)
  · simp only [tailNorm, if_neg hq₂]
    exact tailMax_le (add_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) fun k hk hkT =>
      (abs_add_le _ _).trans (add_le_add (tailMax_lower hk hkT) (tailMax_lower hk hkT))

theorem tailNorm_scale {q a : ℝ} (hq : 1 ≤ q) (ha : 0 ≤ a) (T : ℕ) (u : ℕ → ℝ) :
    tailNorm q T (fun k => a * u k) = a * tailNorm q T u := by
  by_cases hq₂ : q < 2
  · simp only [tailNorm, if_pos hq₂, abs_mul, abs_of_nonneg ha]
    have hr := rateExponent_ge_one hq hq₂
    have hr₀ : 0 < rateExponent q := by linarith
    simp_rw [Real.mul_rpow ha (abs_nonneg _), ← Finset.mul_sum]
    rw [Real.mul_rpow (by positivity) (by positivity), one_div,
      Real.rpow_rpow_inv ha hr₀.ne']
  · simp only [tailNorm, if_neg hq₂]
    have hs : 0 ≤ tailMax T u := NNReal.coe_nonneg _
    have hp : 0 ≤ tailMax T (fun k => a * u k) := NNReal.coe_nonneg _
    apply le_antisymm
    · refine tailMax_le (mul_nonneg ha hs) fun k hk hkT => ?_
      rw [abs_mul, abs_of_nonneg ha]
      exact mul_le_mul_of_nonneg_left (tailMax_lower hk hkT) ha
    · rcases ha.eq_or_lt with rfl | ha₀
      · simpa using hp
      · have hb : tailMax T u ≤ tailMax T (fun k => a * u k) / a := by
          refine tailMax_le (div_nonneg hp ha₀.le) fun k hk hkT => ?_
          apply (le_div_iff₀ ha₀).mpr
          simpa only [abs_mul, abs_of_nonneg ha₀.le, mul_comm] using
            (tailMax_lower (u := fun k => a * u k) hk hkT)
        rw [mul_comm]
        exact (le_div_iff₀ ha₀).mp hb

@[simp] theorem tailNorm_one {q : ℝ} (hq : 1 ≤ q) (u : ℕ → ℝ) : tailNorm q 1 u = 0 := by
  by_cases hq₂ : q < 2
  · rw [tailNorm, if_pos hq₂]
    have hr := rateExponent_ge_one hq hq₂
    have hr₀ : 0 < rateExponent q := by linarith
    simp [Real.zero_rpow (inv_ne_zero hr₀.ne')]
  · simp [tailNorm, hq₂, tailMax]

theorem tailNorm_lower {q : ℝ} {T k : ℕ} {u : ℕ → ℝ} (hq : 1 ≤ q)
    (hk : 2 ≤ k) (hkT : k ≤ T) : |u k| ≤ tailNorm q T u := by
  by_cases hq₂ : q < 2
  · rw [tailNorm, if_pos hq₂]
    have hr := rateExponent_ge_one hq hq₂
    have hr₀ : 0 < rateExponent q := by linarith
    have hi : k - 1 ∈ Finset.Ico 1 T := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hsum : |u ((k - 1) + 1)| ^ rateExponent q ≤
        ∑ i ∈ Finset.Ico 1 T, |u (i + 1)| ^ rateExponent q :=
      Finset.single_le_sum (f := fun i => |u (i + 1)| ^ rateExponent q) (by intros; positivity) hi
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hsum
    have hroot := Real.rpow_le_rpow (by positivity) hsum (show 0 ≤ 1 / rateExponent q by positivity)
    simpa only [one_div, Real.rpow_rpow_inv (abs_nonneg _) hr₀.ne'] using hroot
  · rw [tailNorm, if_neg hq₂]
    exact tailMax_lower hk hkT

/-- The two-entry norm used in the definition of the reference regularization scale. -/
def pairRateNorm (q a b : ℝ) : ℝ :=
  if q < 2 then (|a| ^ rateExponent q + |b| ^ rateExponent q) ^ (1 / rateExponent q)
  else max |a| |b|

private theorem pairRateNorm_eq_tailNorm (q a b : ℝ) :
    tailNorm q 3 (fun k => if k = 2 then a else b) = pairRateNorm q a b := by
  have h : Finset.Ico 1 3 = {1, 2} := by decide
  by_cases hq₂ : q < 2
  · simp [tailNorm, pairRateNorm, h, hq₂]
  · simp [tailNorm, pairRateNorm, tailMax, h, hq₂, Real.coe_toNNReal _ (abs_nonneg _)]

theorem pairRateNorm_mono_nonneg {q a b c d : ℝ} (hq : 1 ≤ q)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hac : a ≤ c) (hbd : b ≤ d) :
    pairRateNorm q a b ≤ pairRateNorm q c d := by
  rw [← pairRateNorm_eq_tailNorm, ← pairRateNorm_eq_tailNorm]
  apply tailNorm_mono_nonneg hq
  · intro k _ _
    split <;> assumption
  · intro k _ _
    split <;> simp_all

theorem pairRateNorm_add_le {q : ℝ} (hq : 1 ≤ q) (a b c d : ℝ) :
    pairRateNorm q (a + c) (b + d) ≤ pairRateNorm q a b + pairRateNorm q c d := by
  simp only [← pairRateNorm_eq_tailNorm]
  convert tailNorm_add_le hq 3 (fun k => if k = 2 then a else b)
    (fun k => if k = 2 then c else d) using 2
  funext k
  split <;> simp_all

theorem pairRateNorm_scale {q a : ℝ} (hq : 1 ≤ q) (ha : 0 ≤ a) (x y : ℝ) :
    pairRateNorm q (a * x) (a * y) = a * pairRateNorm q x y := by
  simp only [← pairRateNorm_eq_tailNorm]
  convert tailNorm_scale hq ha 3 (fun k => if k = 2 then x else y) using 2
  funext k
  split <;> simp_all

@[simp] theorem pairRateNorm_zero_right {q a : ℝ} (hq : 1 ≤ q) (ha : 0 ≤ a) :
    pairRateNorm q a 0 = a := by
  by_cases hq₂ : q < 2
  · have hr := rateExponent_ge_one hq hq₂
    have hr₀ : 0 < rateExponent q := by linarith
    simp [pairRateNorm, hq₂, abs_of_nonneg ha, Real.zero_rpow hr₀.ne', one_div,
      Real.rpow_rpow_inv ha hr₀.ne']
  · simp [pairRateNorm, hq₂, abs_of_nonneg ha, max_eq_left ha]

theorem tailNorm_succ {q : ℝ} {T : ℕ} (hq : 1 ≤ q) (hT : 1 ≤ T) (u : ℕ → ℝ) :
    tailNorm q (T + 1) u = pairRateNorm q (tailNorm q T u) (u (T + 1)) := by
  have hnorm := tailNorm_nonneg q T u
  unfold pairRateNorm
  rw [abs_of_nonneg hnorm]
  by_cases hq₂ : q < 2
  · have hr := rateExponent_ge_one hq hq₂
    have hr₀ : 0 < rateExponent q := by linarith
    simp only [hq₂, if_true, tailNorm]
    simp only [one_div]
    rw [Finset.sum_Ico_succ_top hT,
      Real.rpow_inv_rpow (by positivity) hr₀.ne']
  · simp only [hq₂, if_false, tailNorm, tailMax]
    rw [Nat.Ico_succ_right_eq_insert_Ico hT, Finset.sup_insert]
    simpa only [sup_eq_max, NNReal.coe_max, Real.coe_toNNReal _ (abs_nonneg _), max_comm]

/-- Reciprocal of the regularization norm exponent, with `1/∞ = 0`. -/
def rateShift (q : ℝ) : ℝ := max 0 (2 / q - 1)

theorem rateShift_eq_finite {q : ℝ} (hq : 1 ≤ q) (hq₂ : q < 2) :
    rateShift q = 1 / rateExponent q := by
  have hq₀ : 0 < q := by linarith
  have hq' : 0 < 2 - q := by linarith
  have hp : 0 ≤ 2 / q - 1 := by
    rw [sub_nonneg, le_div_iff₀ hq₀]
    linarith
  unfold rateShift rateExponent
  rw [max_eq_right hp]
  field_simp [hq₀.ne', hq'.ne']
  <;> ring

theorem rateShift_eq_zero {q : ℝ} (hq : 2 ≤ q) : rateShift q = 0 := by
  have hq₀ : 0 < q := by linarith
  unfold rateShift
  rw [max_eq_left]
  rw [sub_nonpos, div_le_iff₀ hq₀]
  linarith

/-- The power-sum multiplier inside U_T in the convergence proof. -/
def powerTailFactor (q e : ℝ) (T : ℕ) : ℝ :=
  if e + rateShift q < 0 then 1
  else if e + rateShift q = 0 then (Real.log (T : ℝ)) ^ rateShift q
  else (T : ℝ) ^ (e + rateShift q)

/-- The paper's upper-bound constant for the weighted tail sum. -/
def powerTailConstant (q e : ℝ) : ℝ :=
  if 2 ≤ q ∨ e + rateShift q = 0 then 1
  else (max 1 (rateShift q / |e + rateShift q|)) ^ rateShift q

private theorem tailNorm_const_bound {q a : ℝ} {T : ℕ} (hq : 1 ≤ q) (hT : 1 ≤ T)
    (ha : 0 ≤ a) : tailNorm q T (fun _ => a) ≤ a * (T : ℝ) ^ rateShift q := by
  have hT₀ : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  by_cases hq₂ : q < 2
  · rw [rateShift_eq_finite hq hq₂, tailNorm_eq_rpow hq₂ (fun _ _ _ => ha)]
    have hr := rateExponent_ge_one hq hq₂
    have hr₀ : 0 < rateExponent q := by linarith
    simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    rw [Real.mul_rpow (by positivity) (by positivity), one_div, Real.rpow_rpow_inv ha hr₀.ne']
    rw [mul_comm a]
    refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) ?_ (by positivity)) ha
    exact_mod_cast Nat.sub_le T 1
  · have hq₂' : 2 ≤ q := le_of_not_gt hq₂
    rw [rateShift_eq_zero hq₂', Real.rpow_zero, mul_one]
    exact tailNorm_max_upper hq₂' ha (fun _ _ _ => le_of_eq (abs_of_nonneg ha))

theorem tailNorm_powers_nonneg_exponent {q e : ℝ} {T : ℕ} (hq : 1 ≤ q) (he : 0 ≤ e)
    (hT : 1 ≤ T) : tailNorm q T (fun k => (k : ℝ) ^ e) ≤ (T : ℝ) ^ (e + rateShift q) := by
  have hT₀ : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  calc
    _ ≤ tailNorm q T (fun _ => (T : ℝ) ^ e) := by
      apply tailNorm_mono_nonneg hq (by intros; positivity)
      intro k _ hkt
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hkt) he
    _ ≤ (T : ℝ) ^ e * (T : ℝ) ^ rateShift q := tailNorm_const_bound hq hT (by positivity)
    _ = _ := (Real.rpow_add hT₀ _ _).symm

theorem tailNorm_powers {q e : ℝ} {T : ℕ} (hq : 1 ≤ q) (hT : 1 ≤ T) :
    tailNorm q T (fun k => (k : ℝ) ^ e) ≤ powerTailConstant q e * powerTailFactor q e T := by
  have hT₀ : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  by_cases hq₂ : q < 2
  · let r := rateExponent q
    have hr : 1 ≤ r := rateExponent_ge_one hq hq₂
    have hr₀ : 0 < r := by linarith
    have hshift : rateShift q = 1 / r := rateShift_eq_finite hq hq₂
    have hn : tailNorm q T (fun k => (k : ℝ) ^ e) = (tailPowerSum (e * r) T) ^ (1 / r) := by
      rw [tailNorm_eq_rpow hq₂ (by intros; positivity)]
      simp only [tailPowerSum, r]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (Real.rpow_mul (by positivity) _ _).symm
    have hscale : (e + rateShift q) * r = e * r + 1 := by
      rw [hshift, add_mul, div_mul_cancel₀ _ hr₀.ne']
    have hsum : 0 ≤ tailPowerSum (e * r) T := by unfold tailPowerSum; positivity
    have hroot : 0 ≤ 1 / r := by positivity
    rw [hn]
    by_cases hsmall : e + rateShift q < 0
    · have hβ : e * r < -1 := by
        have h := mul_neg_of_neg_of_pos hsmall hr₀
        rw [hscale] at h
        linarith
      have hconst : -1 / (e * r + 1) = rateShift q / |e + rateShift q| := by
        rw [← hscale, abs_of_neg hsmall]
        calc
          -1 / ((e + rateShift q) * r) = (1 / r) / (-(e + rateShift q)) := by
            rw [div_div, mul_neg, div_neg, neg_div, mul_comm r]
          _ = _ := by rw [← hshift]
      rw [powerTailFactor, if_pos hsmall, powerTailConstant,
        if_neg (show ¬(2 ≤ q ∨ e + rateShift q = 0) by push_neg; exact ⟨hq₂, hsmall.ne⟩),
        mul_one, ← hshift]
      apply Real.rpow_le_rpow hsum _ (by rw [hshift]; positivity)
      exact (tailPowerSum_subcritical hβ hT).trans (hconst.le.trans (le_max_right _ _))
    · by_cases hcrit : e + rateShift q = 0
      · have hβ : e * r = -1 := by
          rw [hcrit, zero_mul] at hscale
          linarith
        rw [powerTailFactor, if_neg hsmall, if_pos hcrit, powerTailConstant,
          if_pos (Or.inr hcrit), one_mul, hshift, hβ]
        exact Real.rpow_le_rpow (by unfold tailPowerSum; positivity) (tailPowerSum_critical hT) hroot
      · have hlarge : 0 < e + rateShift q := lt_of_le_of_ne (le_of_not_gt hsmall) (Ne.symm hcrit)
        have hβ : -1 < e * r := by
          have h := mul_pos hlarge hr₀
          rw [hscale] at h
          linarith
        have hconst : 1 / (e * r + 1) = rateShift q / |e + rateShift q| := by
          rw [← hscale, abs_of_pos hlarge, hshift]
          have hd : e + 1 / r ≠ 0 := by rwa [← hshift]
          field_simp [hr₀.ne', hd]
          <;> ring
        have hpow : ((T : ℝ) ^ (e * r + 1)) ^ (1 / r) = (T : ℝ) ^ (e + rateShift q) := by
          rw [← Real.rpow_mul hT₀.le, ← hscale, mul_assoc, mul_div_cancel₀ 1 hr₀.ne', mul_one]
        rw [powerTailFactor, if_neg hsmall, if_neg hcrit, powerTailConstant,
          if_neg (show ¬(2 ≤ q ∨ e + rateShift q = 0) by push_neg; exact ⟨hq₂, hcrit⟩),
          ← hconst, ← hpow, hshift, ← Real.mul_rpow (by positivity) (by positivity)]
        exact Real.rpow_le_rpow hsum (tailPowerSum_supercritical hβ hT) hroot
  · have hq₂' : 2 ≤ q := le_of_not_gt hq₂
    rw [powerTailConstant, if_pos (Or.inl hq₂'), one_mul, powerTailFactor, rateShift_eq_zero hq₂', add_zero]
    by_cases hneg : e < 0
    · rw [if_pos hneg]
      refine tailNorm_max_upper hq₂' zero_le_one fun k hk _ => ?_
      have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      rw [abs_of_nonneg (by positivity)]
      exact Real.rpow_le_one_of_one_le_of_nonpos hk' hneg.le
    · rw [if_neg hneg]
      by_cases he₀ : e = 0
      · rw [if_pos he₀, Real.rpow_zero]
        refine tailNorm_max_upper hq₂' zero_le_one fun _ _ _ => ?_
        simp [he₀]
      · rw [if_neg he₀]
        simpa [rateShift_eq_zero hq₂'] using tailNorm_powers_nonneg_exponent hq (le_of_not_gt hneg) hT

theorem normalizedWeight_nonneg {m : ℝ} (hm : 2 ≤ m) (k : ℕ) :
    0 ≤ normalizedWeight m k := by
  unfold normalizedWeight
  exact div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (cumulativeWeight_nonneg hm _))

theorem normalizedWeightUpperConstant_pos {m : ℝ} (hm : 2 ≤ m) :
    0 < normalizedWeightUpperConstant m := by
  unfold normalizedWeightUpperConstant
  exact div_pos (by positivity) (weightLowerConstant_pos hm)

theorem normalizedWeight_tail_bound {m q : ℝ} {T : ℕ} (hm : 2 ≤ m) (hq : 1 ≤ q) (hT : 1 ≤ T) :
    tailNorm q T (normalizedWeight m) ≤
      normalizedWeightUpperConstant m * (T : ℝ) ^ (m - 2 + rateShift q) := by
  have hc := (normalizedWeightUpperConstant_pos hm).le
  calc
    _ ≤ tailNorm q T (fun k => normalizedWeightUpperConstant m * (k : ℝ) ^ (m - 2)) :=
      tailNorm_mono_nonneg hq (fun k _ _ => normalizedWeight_nonneg hm k) fun _ hk _ =>
        (normalizedWeight_compare hm hk).2
    _ = normalizedWeightUpperConstant m * tailNorm q T (fun k => (k : ℝ) ^ (m - 2)) :=
      tailNorm_scale hq hc T _
    _ ≤ _ := mul_le_mul_of_nonneg_left (tailNorm_powers_nonneg_exponent hq (by linarith) hT) hc

theorem weightedNormalizedWeight_bound {m ν : ℝ} {k : ℕ} (hm : 2 ≤ m) (hν : 0 ≤ ν) (hk : 2 ≤ k) :
    normalizedWeight m k * cumulativeWeight m (k - 1) ^ (-ν) ≤
      (normalizedWeightUpperConstant m * ((2 : ℝ) ^ m / weightLowerConstant m) ^ ν) *
        (k : ℝ) ^ (m * (1 - ν) - 2) := by
  have hc := weightLowerConstant_pos hm
  have hA := cumulativeWeight_pos hm (by omega : 1 ≤ k - 1)
  have hk₀ : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hav := (cumulativeWeight_compare hm (k - 1)).1
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one]
  rw [hcast] at hav
  have hhalf : (k : ℝ) / 2 ≤ (k : ℝ) - 1 := by linarith
  have hbound : weightLowerConstant m * ((k : ℝ) / 2) ^ m ≤ cumulativeWeight m (k - 1) :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hhalf (by linarith)) hc.le).trans hav
  have hA' : (cumulativeWeight m (k - 1))⁻¹ ≤ ((2 : ℝ) ^ m / weightLowerConstant m) * (k : ℝ) ^ (-m) := by
    calc
      _ ≤ (weightLowerConstant m * ((k : ℝ) / 2) ^ m)⁻¹ := (inv_le_inv₀ hA (by positivity)).mpr hbound
      _ = _ := by
        rw [Real.div_rpow hk₀.le (by norm_num), Real.rpow_neg hk₀.le]
        have htwo : 0 < (2 : ℝ) ^ m := by positivity
        have hkpow : 0 < (k : ℝ) ^ m := by positivity
        field_simp [hc.ne', htwo.ne', hkpow.ne']
        <;> ring
  have hpow := Real.rpow_le_rpow (by positivity) hA' hν
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hk₀.le,
    Real.inv_rpow hA.le, ← Real.rpow_neg hA.le] at hpow
  calc
    _ ≤ (normalizedWeightUpperConstant m * (k : ℝ) ^ (m - 2)) *
      (((2 : ℝ) ^ m / weightLowerConstant m) ^ ν * (k : ℝ) ^ ((-m) * ν)) :=
      mul_le_mul (normalizedWeight_compare hm hk).2 hpow (by positivity)
        (mul_nonneg (normalizedWeightUpperConstant_pos hm).le (by positivity))
    _ = _ := by
      rw [show m * (1 - ν) - 2 = (m - 2) + (-m) * ν by ring, Real.rpow_add hk₀]
      ring

theorem weightedNormalizedWeight_tail_bound {m ν q : ℝ} {T : ℕ}
    (hm : 2 ≤ m) (hν : 0 ≤ ν) (hq : 1 ≤ q) (hT : 1 ≤ T) :
    tailNorm q T (fun k => normalizedWeight m k * cumulativeWeight m (k - 1) ^ (-ν)) ≤
      (normalizedWeightUpperConstant m * ((2 : ℝ) ^ m / weightLowerConstant m) ^ ν) *
        (powerTailConstant q (m * (1 - ν) - 2) * powerTailFactor q (m * (1 - ν) - 2) T) := by
  let c := normalizedWeightUpperConstant m * ((2 : ℝ) ^ m / weightLowerConstant m) ^ ν
  let e := m * (1 - ν) - 2
  have hCh := normalizedWeightUpperConstant_pos hm
  have hcA := weightLowerConstant_pos hm
  have hc : 0 ≤ c := by unfold c; positivity
  calc
    _ ≤ tailNorm q T (fun k => c * (k : ℝ) ^ e) := by
      refine tailNorm_mono_nonneg hq (fun k _ _ => ?_) fun k hk _ => weightedNormalizedWeight_bound hm hν hk
      have h := cumulativeWeight_nonneg hm (k - 1)
      exact mul_nonneg (normalizedWeight_nonneg hm k) (Real.rpow_nonneg h _)
    _ = c * tailNorm q T (fun k => (k : ℝ) ^ e) := tailNorm_scale hq hc T _
    _ ≤ _ := mul_le_mul_of_nonneg_left (tailNorm_powers hq hT) hc

/-- A bound on local curvature expressed using two successive objective gaps. -/
def objectiveGapCurvature (L H ν : ℝ) (gap : ℕ → ℝ) (k : ℕ) : ℝ :=
  L + H * (max (gap (k - 1)) (gap k)) ^ ν

/-- The envelope G_T combining the initial and cumulative regularization bounds. -/
def regularizationEnvelope (m q L H ν Γ₀ Γ₁ : ℝ) (gap : ℕ → ℝ) (T : ℕ) : ℝ :=
  Γ₀ + Γ₁ * tailNorm q T (fun k => normalizedWeight m k * objectiveGapCurvature L H ν gap k)

theorem regularizationEnvelope_nonneg {m q L H ν Γ₀ Γ₁ : ℝ} (hΓ₀ : 0 ≤ Γ₀) (hΓ₁ : 0 ≤ Γ₁)
    (gap : ℕ → ℝ) (T : ℕ) : 0 ≤ regularizationEnvelope m q L H ν Γ₀ Γ₁ gap T := by
  unfold regularizationEnvelope
  exact add_nonneg hΓ₀ (mul_nonneg hΓ₁ (tailNorm_nonneg _ _ _))

theorem regularizationEnvelope_mono {m q L H ν Γ₀ Γ₁ : ℝ} (hq : 1 ≤ q) (hΓ₁ : 0 ≤ Γ₁)
    (gap : ℕ → ℝ) : Monotone (regularizationEnvelope m q L H ν Γ₀ Γ₁ gap) := by
  intro S T hST
  unfold regularizationEnvelope
  exact add_le_add_left (mul_le_mul_of_nonneg_left (tailNorm_mono_index hq hST _) hΓ₁) _

/-- Solving the scalar inequality for the envelope, retaining the exact tail norms. -/
theorem regularizationEnvelope_bound {m q L H ν Γ₀ Γ₁ B : ℝ} {gap : ℕ → ℝ}
    (hm : 2 ≤ m) (hq : 1 ≤ q) (hL : 0 ≤ L) (hH : 0 ≤ H) (hν : 0 ≤ ν) (hν₁ : ν < 1)
    (hΓ₀ : 0 ≤ Γ₀) (hΓ₁ : 0 ≤ Γ₁) (hB : 0 ≤ B) (hgap₀ : ∀ k, 0 ≤ gap k)
    (hgap : ∀ k, 1 ≤ k → gap k ≤ B * regularizationEnvelope m q L H ν Γ₀ Γ₁ gap k /
      cumulativeWeight m k) (T : ℕ) :
    regularizationEnvelope m q L H ν Γ₀ Γ₁ gap T ≤
      2 * Γ₀ + 2 * Γ₁ * L * tailNorm q T (normalizedWeight m) +
      (2 * Γ₁ * H * B ^ ν *
        tailNorm q T (fun k => normalizedWeight m k * cumulativeWeight m (k - 1) ^ (-ν))) ^
        (1 / (1 - ν)) := by
  let G := regularizationEnvelope m q L H ν Γ₀ Γ₁ gap
  let V := tailNorm q T (normalizedWeight m)
  let U := tailNorm q T (fun k => normalizedWeight m k * cumulativeWeight m (k - 1) ^ (-ν))
  have hG₀ (k : ℕ) : 0 ≤ G k := regularizationEnvelope_nonneg hΓ₀ hΓ₁ gap k
  have hGmono : Monotone G := regularizationEnvelope_mono hq hΓ₁ gap
  have hV : 0 ≤ V := tailNorm_nonneg _ _ _
  have hU : 0 ≤ U := tailNorm_nonneg _ _ _
  let c := H * B ^ ν * (G T) ^ ν
  have hc : 0 ≤ c := mul_nonneg (mul_nonneg hH (Real.rpow_nonneg hB _)) (Real.rpow_nonneg (hG₀ T) _)
  have hcurv (k : ℕ) (hk : 2 ≤ k) (hkT : k ≤ T) :
      objectiveGapCurvature L H ν gap k ≤ L + c * cumulativeWeight m (k - 1) ^ (-ν) := by
    have hprev : 1 ≤ k - 1 := by omega
    have hA := cumulativeWeight_pos hm hprev
    have h1 : gap (k - 1) ≤ B * G T / cumulativeWeight m (k - 1) :=
      (hgap _ hprev).trans <| div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hGmono (by omega)) hB) hA.le
    have h2 : gap k ≤ B * G T / cumulativeWeight m (k - 1) :=
      (hgap _ (by omega)).trans <| div_le_div₀ (mul_nonneg hB (hG₀ T))
        (mul_le_mul_of_nonneg_left (hGmono hkT) hB) hA
        (cumulativeWeight_mono hm (Nat.sub_le _ _))
    have hpow := Real.rpow_le_rpow ((hgap₀ (k - 1)).trans (le_max_left _ _)) (max_le h1 h2) hν
    rw [Real.div_rpow (mul_nonneg hB (hG₀ T)) hA.le, Real.mul_rpow hB (hG₀ T), div_eq_mul_inv,
      ← Real.rpow_neg hA.le] at hpow
    calc
      _ ≤ L + H * (B ^ ν * (G T) ^ ν * cumulativeWeight m (k - 1) ^ (-ν)) :=
        add_le_add_left (mul_le_mul_of_nonneg_left hpow hH) _
      _ = _ := by unfold c; ring
  have hnorm : tailNorm q T (fun k => normalizedWeight m k * objectiveGapCurvature L H ν gap k) ≤
      L * V + c * U := by
    calc
      _ ≤ tailNorm q T (fun k => L * normalizedWeight m k +
          c * (normalizedWeight m k * cumulativeWeight m (k - 1) ^ (-ν))) := by
        refine tailNorm_mono_nonneg hq (fun k _ _ => ?_) (fun k hk hkT => ?_)
        · have hs : 0 ≤ max (gap (k - 1)) (gap k) := (hgap₀ _).trans (le_max_left _ _)
          exact mul_nonneg (normalizedWeight_nonneg hm k) (add_nonneg hL (mul_nonneg hH (Real.rpow_nonneg hs _)))
        · calc
            _ ≤ normalizedWeight m k * (L + c * cumulativeWeight m (k - 1) ^ (-ν)) :=
              mul_le_mul_of_nonneg_left (hcurv k hk hkT) (normalizedWeight_nonneg hm k)
            _ = _ := by ring
      _ ≤ tailNorm q T (fun k => L * normalizedWeight m k) +
          tailNorm q T (fun k => c * (normalizedWeight m k * cumulativeWeight m (k - 1) ^ (-ν))) :=
        tailNorm_add_le hq T _ _
      _ = _ := by rw [tailNorm_scale hq hL, tailNorm_scale hq hc]
  have hG : G T ≤ (Γ₀ + Γ₁ * L * V) + (Γ₁ * H * B ^ ν * U) * (G T) ^ ν := by
    calc
      G T ≤ Γ₀ + Γ₁ * (L * V + c * U) := add_le_add_left (mul_le_mul_of_nonneg_left hnorm hΓ₁) _
      _ = _ := by unfold c; ring
  calc
    G T ≤ 2 * (Γ₀ + Γ₁ * L * V) + (2 * (Γ₁ * H * B ^ ν * U)) ^ (1 / (1 - ν)) :=
      scalarGronwall (hG₀ T) (by positivity) (by positivity) hν hν₁ hG
    _ = _ := by
      change 2 * (Γ₀ + Γ₁ * L * V) + (2 * (Γ₁ * H * B ^ ν * U)) ^ (1 / (1 - ν)) =
        2 * Γ₀ + 2 * Γ₁ * L * V + (2 * Γ₁ * H * B ^ ν * U) ^ (1 / (1 - ν))
      rw [show 2 * (Γ₁ * H * B ^ ν * U) = 2 * Γ₁ * H * B ^ ν * U by ring]
      ring

private theorem powerTailConstant_nonneg (q e : ℝ) : 0 ≤ powerTailConstant q e := by
  unfold powerTailConstant
  split
  · norm_num
  · exact Real.rpow_nonneg (zero_le_one.trans (le_max_left _ _)) _

private theorem powerTailFactor_nonneg {T : ℕ} (hT : 1 ≤ T) (q e : ℝ) :
    0 ≤ powerTailFactor q e T := by
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hlog := Real.log_nonneg hT'
  unfold powerTailFactor
  split
  · norm_num
  · split <;> positivity

/-- Substitute the power-sum estimates into the bound on G_T. -/
theorem regularizationEnvelope_explicit {m q L H ν Γ₀ Γ₁ B : ℝ} {gap : ℕ → ℝ}
    (hm : 2 ≤ m) (hq : 1 ≤ q) (hL : 0 ≤ L) (hH : 0 ≤ H) (hν : 0 ≤ ν) (hν₁ : ν < 1)
    (hΓ₀ : 0 ≤ Γ₀) (hΓ₁ : 0 ≤ Γ₁) (hB : 0 ≤ B) (hgap₀ : ∀ k, 0 ≤ gap k)
    (hgap : ∀ k, 1 ≤ k → gap k ≤ B * regularizationEnvelope m q L H ν Γ₀ Γ₁ gap k /
      cumulativeWeight m k) {T : ℕ} (hT : 1 ≤ T) :
    regularizationEnvelope m q L H ν Γ₀ Γ₁ gap T ≤
      2 * Γ₀ + 2 * Γ₁ * L * (normalizedWeightUpperConstant m * (T : ℝ) ^ (m - 2 + rateShift q)) +
      (2 * Γ₁ * H * B ^ ν *
        ((normalizedWeightUpperConstant m * ((2 : ℝ) ^ m / weightLowerConstant m) ^ ν) *
          (powerTailConstant q (m * (1 - ν) - 2) * powerTailFactor q (m * (1 - ν) - 2) T))) ^
        (1 / (1 - ν)) := by
  refine (regularizationEnvelope_bound hm hq hL hH hν hν₁ hΓ₀ hΓ₁ hB hgap₀ hgap T).trans ?_
  have hb : 0 < 1 - ν := by linarith
  have hv := normalizedWeight_tail_bound hm hq hT
  have hu := weightedNormalizedWeight_tail_bound hm hν hq hT
  have hU₀ := tailNorm_nonneg q T (fun k => normalizedWeight m k * cumulativeWeight m (k - 1) ^ (-ν))
  exact add_le_add
    (add_le_add_left (mul_le_mul_of_nonneg_left hv (by positivity)) _)
    (Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hu (by positivity)) (by positivity))

/-- The decay exponent of the constant-curvature contribution. -/
def rateDecay (q : ℝ) : ℝ := min 2 (3 - 2 / q)

theorem rateDecay_eq (q : ℝ) : rateDecay q = 2 - rateShift q := by
  unfold rateDecay rateShift
  by_cases h : 0 ≤ 2 / q - 1
  · rw [max_eq_right h, min_eq_right (by linarith)]
    ring
  · rw [max_eq_left (le_of_not_ge h), min_eq_left (by linarith), sub_zero]

/-- Time multiplier on the gap-dependent contribution, including the critical logarithm. -/
def enhancedRate (m ν q : ℝ) (T : ℕ) : ℝ :=
  (T : ℝ) ^ (-m) * (powerTailFactor q (m * (1 - ν) - 2) T) ^ (1 / (1 - ν))

theorem enhancedRate_cases {m ν q : ℝ} {T : ℕ} (hν : ν < 1) (hT : 1 ≤ T) :
    enhancedRate m ν q T =
      if m < rateDecay q / (1 - ν) then (T : ℝ) ^ (-m)
      else if m = rateDecay q / (1 - ν) then
        (T : ℝ) ^ (-(rateDecay q / (1 - ν))) * (Real.log (T : ℝ)) ^ (rateShift q / (1 - ν))
      else (T : ℝ) ^ (-(rateDecay q / (1 - ν))) := by
  have hs : 0 < 1 - ν := by linarith
  have hT₀ : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hcrit : m * (1 - ν) - 2 + rateShift q = m * (1 - ν) - rateDecay q := by
    rw [rateDecay_eq]
    ring
  unfold enhancedRate powerTailFactor
  rw [hcrit]
  by_cases hsub : m < rateDecay q / (1 - ν)
  · have hh := (lt_div_iff₀ hs).mp hsub
    rw [if_pos hsub, if_pos (sub_neg.mpr hh), Real.one_rpow, mul_one]
  · rw [if_neg hsub, if_neg (by rwa [sub_lt_zero, ← lt_div_iff₀ hs])]
    by_cases hEq : m = rateDecay q / (1 - ν)
    · have hzero : m * (1 - ν) - rateDecay q = 0 := sub_eq_zero.mpr ((eq_div_iff hs.ne').mp hEq)
      rw [if_pos hEq, if_pos hzero, ← Real.rpow_mul (Real.log_nonneg hT')]
      rw [show rateShift q * (1 / (1 - ν)) = rateShift q / (1 - ν) by ring, ← hEq]
    · have hnonzero : m * (1 - ν) - rateDecay q ≠ 0 := by
        intro heq
        exact hEq ((eq_div_iff hs.ne').mpr (sub_eq_zero.mp heq))
      rw [if_neg hEq, if_neg hnonzero, ← Real.rpow_mul hT₀.le, ← Real.rpow_add hT₀]
      congr 1
      field_simp [hs.ne']
      <;> ring

end

end A2ODA
