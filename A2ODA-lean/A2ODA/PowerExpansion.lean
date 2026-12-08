import A2ODA.Geometry

/-!
# Expansion of the q-th power of the dual norm
-/

open scoped BigOperators ENNReal

namespace A2ODA

theorem abs_signedPower_sub_le_endpoint (a b : ℝ) :
    |signedPower 0 a - signedPower 0 b| ≤ 2 := by
  have h := abs_sub (signedPower 0 a) (signedPower 0 b)
  linarith only [h, abs_signedPower_zero_le_one a, abs_signedPower_zero_le_one b]

private theorem scalar_power_expansion {q : ℝ} (hq : 1 ≤ q) (hq₂ : q < 2) (u v : ℝ) :
    |u + v| ^ q ≤ |u| ^ q + q * signedPower (q - 1) u * v + (2 : ℝ) ^ (2 - q) * |v| ^ q := by
  rcases eq_or_lt_of_le hq with he | hlt
  · subst q
    have h := abs_add_le u v
    have hs : -|v| ≤ signedPower 0 u * v := by
      have hp : |signedPower 0 u * v| ≤ |v| := by
        rw [abs_mul]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (abs_signedPower_zero_le_one u) (abs_nonneg v)
      exact (abs_le.mp hp).1
    norm_num
    linarith only [h, hs]
  · exact abs_rpow_add_le_linear hlt hq₂ u v

/-- The technical `q`-power expansion used to prove the relaxed dual bound,
including `q = 1` with the selected sign subgradient. -/
theorem norm_power_expansion {n : ℕ} {q : ℝ≥0∞}
    (hq : 1 ≤ q.toReal) (hq₂ : q.toReal < 2) (u v : Vec n) :
    lpnorm q (u + v) ^ q.toReal ≤ lpnorm q u ^ q.toReal +
      q.toReal * (∑ i, signedPower (q.toReal - 1) (u i) * v i) +
      (2 : ℝ) ^ (2 - q.toReal) * lpnorm q v ^ q.toReal := by
  have hpos : 0 < q.toReal := zero_lt_one.trans_le hq
  simp only [lpnorm_rpow_eq_sum hpos, Pi.add_apply]
  calc
    _ ≤ ∑ i : Fin n,
        (|u i| ^ q.toReal + q.toReal * signedPower (q.toReal - 1) (u i) * v i +
          (2 : ℝ) ^ (2 - q.toReal) * |v i| ^ q.toReal) :=
      Finset.sum_le_sum (fun i _ => scalar_power_expansion hq hq₂ (u i) (v i))
    _ = _ := by
      simp only [Finset.sum_add_distrib, mul_assoc, Finset.mul_sum]

end A2ODA
