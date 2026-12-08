import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Weights of Algorithm 1 and bounds on ratios of successive weights. -/

open scoped BigOperators NNReal

namespace A2ODA

noncomputable section

/-- The weight λₖ in Algorithm 1, for a one-based index. -/
def averagingWeight (m : ℝ) (k : ℕ) : ℝ :=
  (1 + ((k : ℝ) - 1) / (m - 1)) ^ (m - 1)

/-- The weight sum Aₖ in Algorithm 1. -/
def cumulativeWeight (m : ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, averagingWeight m (i + 1)

/-- The normalized weight hₖ, used for k ≥ 2. -/
def normalizedWeight (m : ℝ) (k : ℕ) : ℝ :=
  averagingWeight m k ^ 2 / (2 * cumulativeWeight m (k - 1))

/-- The constants in the weight estimate. -/
def weightLowerConstant (m : ℝ) : ℝ := (m * (m - 1) ^ (m - 1))⁻¹

def normalizedWeightUpperConstant (m : ℝ) : ℝ :=
  (2 : ℝ) ^ (m - 1) / weightLowerConstant m

@[simp] theorem averagingWeight_one (m : ℝ) : averagingWeight m 1 = 1 := by
  simp [averagingWeight]

theorem averagingWeight_pos {m : ℝ} {k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) :
    0 < averagingWeight m k := by
  have hm' : 0 < m - 1 := by linarith
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have : 0 ≤ (k : ℝ) - 1 := sub_nonneg.mpr hk'
  unfold averagingWeight
  exact Real.rpow_pos_of_pos (by positivity) _

@[simp] theorem cumulativeWeight_zero (m : ℝ) : cumulativeWeight m 0 = 0 := by
  simp [cumulativeWeight]

theorem cumulativeWeight_succ (m : ℝ) (k : ℕ) :
    cumulativeWeight m (k + 1) = cumulativeWeight m k + averagingWeight m (k + 1) := by
  exact Finset.sum_range_succ _ _

@[simp] theorem cumulativeWeight_one (m : ℝ) : cumulativeWeight m 1 = 1 := by
  rw [cumulativeWeight_succ, cumulativeWeight_zero, averagingWeight_one, zero_add]

theorem cumulativeWeight_nonneg {m : ℝ} (hm : 2 ≤ m) (k : ℕ) :
    0 ≤ cumulativeWeight m k :=
  Finset.sum_nonneg fun i _ => (averagingWeight_pos hm (by omega : 1 ≤ i + 1)).le

theorem cumulativeWeight_pos {m : ℝ} {k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) :
    0 < cumulativeWeight m k := by
  cases k with
  | zero => omega
  | succ k =>
      rw [cumulativeWeight_succ]
      exact add_pos_of_nonneg_of_pos (cumulativeWeight_nonneg hm k) (averagingWeight_pos hm hk)

theorem cumulativeWeight_mono {m : ℝ} (hm : 2 ≤ m) : Monotone (cumulativeWeight m) := by
  refine monotone_nat_of_le_succ fun k => ?_
  rw [cumulativeWeight_succ]
  exact le_add_of_nonneg_right (averagingWeight_pos hm (by omega : 1 ≤ k + 1)).le

private theorem one_add_rpow_le_exp {x r : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) :
    (1 + x) ^ r ≤ Real.exp (x * r) := by
  have hbase : 0 < 1 + x := by linarith
  rw [Real.rpow_def_of_pos hbase]
  exact Real.exp_le_exp.mpr <|
    mul_le_mul_of_nonneg_right (by linarith [Real.log_le_sub_one_of_pos hbase]) hr

private theorem averagingWeight_ratio_eq {m : ℝ} {k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k) :
    averagingWeight m k / averagingWeight m (k - 1) =
      (1 + 1 / ((k : ℝ) + m - 3)) ^ (m - 1) := by
  have hm' : 0 < m - 1 := by linarith
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have : 0 ≤ (k : ℝ) - 1 - 1 := by linarith
  have : 0 ≤ (k : ℝ) - 1 := by linarith
  have hkcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one]
  have hbase : 0 < 1 + ((k : ℝ) - 1 - 1) / (m - 1) := by positivity
  have hdenom : 0 < (k : ℝ) + m - 3 := by linarith
  simp only [averagingWeight, hkcast]
  rw [← Real.div_rpow (by positivity : 0 ≤ 1 + ((k : ℝ) - 1) / (m - 1)) hbase.le]
  congr 1
  field_simp [hm'.ne', hbase.ne', hdenom.ne']
  <;> ring

theorem averagingWeight_ratio_ge_three {m : ℝ} {k : ℕ} (hm : 2 ≤ m) (hk : 3 ≤ k) :
    averagingWeight m k / averagingWeight m (k - 1) ≤ (1 + 1 / m) ^ (m - 1) := by
  rw [averagingWeight_ratio_eq hm (by omega)]
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hm' : 0 < m := by linarith
  have hdenom : 0 < (k : ℝ) + m - 3 := by linarith
  refine Real.rpow_le_rpow (by positivity) (add_le_add_left ?_ 1) (by linarith)
  exact one_div_le_one_div_of_le hm' (by linarith)

theorem averagingWeight_ratio_two {m : ℝ} (hm : 2 ≤ m) :
    averagingWeight m 2 / averagingWeight m 1 ≤ 2 * (1 + 1 / m) ^ (m - 1) := by
  have hm' : 0 < m - 1 := by linarith
  have hm0 : 0 < m := by linarith
  have hnew : 0 < 1 + 1 / m := by positivity
  have hsquare : 0 < m ^ 2 - 1 := by nlinarith
  have hratio : (1 + 1 / (m - 1)) / (1 + 1 / m) = 1 + 1 / (m ^ 2 - 1) := by
    field_simp [hm'.ne', hm0.ne', hnew.ne', hsquare.ne']
    <;> ring
  have heq : 1 / (m ^ 2 - 1) * (m - 1) = 1 / (m + 1) := by
    field_simp [hsquare.ne', show m + 1 ≠ 0 by positivity]
    <;> ring
  rw [averagingWeight_ratio_eq hm (by decide : 2 ≤ 2)]
  norm_num only [Nat.cast_ofNat]
  rw [show (2 : ℝ) + m - 3 = m - 1 by ring]
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hnew _)).mp
  rw [← Real.div_rpow (by positivity : 0 ≤ 1 + 1 / (m - 1)) hnew.le, hratio]
  calc
    _ ≤ Real.exp (1 / (m ^ 2 - 1) * (m - 1)) := one_add_rpow_le_exp (by positivity) hm'.le
    _ ≤ Real.exp (1 / 3) := by
      rw [heq]
      exact Real.exp_le_exp.mpr (one_div_le_one_div_of_le (by norm_num) (by linarith))
    _ ≤ 2 := (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)

theorem averagingWeight_two_le {m : ℝ} (hm : 2 ≤ m) :
    averagingWeight m 2 ≤ 2 * (1 + 1 / m) ^ (m - 1) := by
  simpa using averagingWeight_ratio_two hm

theorem averagingWeight_ratio {m : ℝ} {k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k) :
    1 ≤ averagingWeight m k / averagingWeight m (k - 1) ∧
      averagingWeight m k / averagingWeight m (k - 1) ≤ Real.exp 1 := by
  rw [averagingWeight_ratio_eq hm hk]
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hm' : 0 < m - 1 := by linarith
  have hdenom : 0 < (k : ℝ) + m - 3 := by linarith
  constructor
  · exact Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) hm'.le
  · calc
      _ ≤ Real.exp (1 / ((k : ℝ) + m - 3) * (m - 1)) :=
        one_add_rpow_le_exp (by positivity) hm'.le
      _ ≤ Real.exp 1 := by
        apply Real.exp_le_exp.mpr
        rw [div_mul_eq_mul_div, one_mul, div_le_one hdenom]
        linarith

end

end A2ODA
