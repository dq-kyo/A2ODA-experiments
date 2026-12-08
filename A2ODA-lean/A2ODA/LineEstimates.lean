import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Estimates along a line segment

The calibration and generalized local cocoercivity proofs use the same
one-dimensional first-hit argument.
-/

open Set

namespace A2ODA

/-- Integrating an affine upper bound on the derivative gives a quadratic
upper bound. A mean-value argument gives the same estimate. -/
theorem quadratic_upper_bound {f g : ℝ → ℝ} {a M T : ℝ} (hT : 0 ≤ T)
    (hder : ∀ t, HasDerivAt f (g t) t)
    (hbound : ∀ t ∈ Ioo 0 T, g t ≤ a + M * t) :
    f T ≤ f 0 + a * T + M * T ^ 2 / 2 := by
  by_cases h : T = 0
  · simp [h]
  have hpos : 0 < T := lt_of_le_of_ne hT (Ne.symm h)
  let ψ : ℝ → ℝ := fun t => f t - (a * t + M * t ^ 2 / 2)
  have hψ (t : ℝ) : HasDerivAt ψ (g t - (a + M * t)) t := by
    have hlinear := (hasDerivAt_id t).const_mul a
    have hquad := (((hasDerivAt_id t).pow 2).const_mul M).div_const 2
    convert (hder t).sub (hlinear.add hquad) using 1 <;> simp [ψ] <;> ring
  have hcont : Continuous ψ := continuous_iff_continuousAt.2 fun t => (hψ t).continuousAt
  obtain ⟨t, ht, hd⟩ := exists_hasDerivAt_eq_slope ψ (fun t => g t - (a + M * t))
    hpos hcont.continuousOn (fun s _ => hψ s)
  rw [sub_zero] at hd
  have hratio : (ψ T - ψ 0) / T ≤ 0 := by
    rw [← hd]
    linarith [hbound t ht]
  have hnum := (div_le_iff₀ hpos).1 hratio
  simp [ψ] at hnum
  linarith

/-- A continuous function with values strictly below and weakly above a level
has a first hit of that level. -/
theorem first_level_hit {f : ℝ → ℝ} (hf : Continuous f) {a b c : ℝ}
    (hab : a ≤ b) (ha : f a < c) (hb : c ≤ f b) :
    ∃ t ∈ Ioc a b, f t = c ∧ ∀ s ∈ Ico a t, f s < c := by
  let K := Icc a b ∩ f ⁻¹' ({c} : Set ℝ)
  have hK : IsCompact K := isCompact_Icc.inter_right (isClosed_singleton.preimage hf)
  have hne : K.Nonempty := by
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hab hf.continuousOn ⟨ha.le, hb⟩
    exact ⟨t, ht, hft⟩
  obtain ⟨t, ht, hmin⟩ := hK.exists_isMinOn hne continuousOn_id
  have htI : t ∈ Icc a b := ht.1
  have heq : f t = c := ht.2
  have hat : a < t := by
    by_contra! h
    have ht_eq : t = a := le_antisymm h htI.1
    subst t
    exact (ne_of_lt ha) heq
  refine ⟨t, ⟨hat, htI.2⟩, heq, ?_⟩
  intro s hs
  by_contra! hsge
  obtain ⟨u, hu, hfu⟩ := intermediate_value_Icc hs.1 hf.continuousOn ⟨ha.le, hsge⟩
  have huk : u ∈ K := ⟨⟨hu.1, hu.2.trans (hs.2.le.trans htI.2)⟩, hfu⟩
  have htu : t ≤ u := hmin huk
  linarith [hu.2, hs.2]

/-- A lower derivative at zero persists on a short interval by continuity of
the derivative. In particular the function is strictly below its initial
value on a short right neighborhood. -/
theorem initial_strict_descent {f g : ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hg : Continuous g) (hneg : g 0 < 0)
    (hf : ∀ t, HasDerivAt f (g t) t) :
    ∃ a ∈ Ioc 0 T, ∀ t ∈ Ioc 0 a, f t < f 0 := by
  have hopen : IsOpen {t : ℝ | g t < 0} := isOpen_lt hg continuous_const
  have hn : {t : ℝ | g t < 0} ∈ nhds (0 : ℝ) := hopen.mem_nhds hneg
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hn
  let a := min T (ε / 2)
  have ha : 0 < a := lt_min hT (by positivity)
  refine ⟨a, ⟨ha, min_le_left _ _⟩, ?_⟩
  intro t ht
  have hcont : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  obtain ⟨s, hs, hd⟩ := exists_hasDerivAt_eq_slope f g ht.1 hcont.continuousOn
    (fun x _ => hf x)
  have hsε : s < ε := by
    have hle : a ≤ ε / 2 := min_le_right _ _
    linarith [hs.2, ht.2]
  have hsg : g s < 0 := hsub (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs.1]
    exact hsε)
  have hratio : (f t - f 0) / t < 0 := by simpa using hd.symm.trans_lt hsg
  have hnum := (div_lt_iff₀ ht.1).mp hratio
  linarith

/-- An affine derivative bound that only holds below the initial level
still implies the usual descent estimate up to the predicted step length. -/
theorem localized_descent {f g : ℝ → ℝ} {a M T : ℝ}
    (ha : 0 < a) (hM : 0 ≤ M) (hT : 0 < T) (hstep : M * T ≤ a)
    (hg : Continuous g) (hf : ∀ t, HasDerivAt f (g t) t)
    (hneg : g 0 = -a)
    (hloc : ∀ t ∈ Icc 0 T, f t ≤ f 0 → g t ≤ -a + M * t) :
    ∀ t ∈ Icc 0 T, f t ≤ f 0 - a * t + M * t ^ 2 / 2 := by
  have hcont : Continuous f := continuous_iff_continuousAt.2 fun t => (hf t).continuousAt
  have hnegative : g 0 < 0 := by rw [hneg]; exact neg_lt_zero.mpr ha
  obtain ⟨ε, hε, hsmall⟩ := initial_strict_descent hT hg hnegative hf
  have hstay : ∀ t ∈ Icc 0 T, f t ≤ f 0 := by
    intro t ht
    by_contra! hgt
    have hεt : ε ≤ t := by
      by_contra! h
      rcases eq_or_lt_of_le ht.1 with hzero | htpos
      · subst t
        exact (lt_irrefl _) hgt
      · exact not_lt_of_ge (hsmall t ⟨htpos, h.le⟩).le hgt
    obtain ⟨u, hu, hueq, hbefore⟩ := first_level_hit hcont hεt
      (hsmall ε ⟨hε.1, le_rfl⟩) hgt.le
    have huT : u ≤ T := hu.2.trans ht.2
    have hupos : 0 < u := hε.1.trans hu.1
    have hmajor := quadratic_upper_bound hupos.le hf (a := -a) (M := M) (fun s hs => by
      apply hloc s ⟨hs.1.le, hs.2.le.trans huT⟩
      by_cases hse : s ≤ ε
      · exact (hsmall s ⟨hs.1, hse⟩).le
      · exact (hbefore s ⟨(lt_of_not_ge hse).le, hs.2⟩).le)
    have hmul := mul_le_mul_of_nonneg_left huT hM
    have hmul' := mul_le_mul_of_nonneg_right (hmul.trans hstep) hupos.le
    have hau : 0 < a * u := mul_pos ha hupos
    nlinarith only [hmajor, hueq, hmul', hau]
  intro t ht
  have h := quadratic_upper_bound ht.1 hf (a := -a) (M := M) (fun s hs =>
    hloc s ⟨hs.1.le, hs.2.le.trans ht.2⟩ (hstay s ⟨hs.1.le, hs.2.le.trans ht.2⟩))
  simpa only [neg_mul, ← sub_eq_add_neg] using h

/-- The sufficient-decrease test follows from the localized ray estimate. -/
theorem calibration_acceptance_of_derivative_bound {f g : ℝ → ℝ} {a M : ℝ}
    (ha : 0 < a) (hM : 0 ≤ M) (hstep : M ≤ a)
    (hg : Continuous g) (hf : ∀ t, HasDerivAt f (g t) t) (hneg : g 0 = -a)
    (hloc : ∀ t ∈ Icc 0 1, f t ≤ f 0 → g t ≤ -a + M * t) :
    f 1 ≤ f 0 - a / 2 := by
  have h := localized_descent ha hM zero_lt_one (by simpa using hstep) hg hf hneg hloc
    1 ⟨zero_le_one, le_rfl⟩
  norm_num at h
  linarith

/-- First-hit comparison for a strict quadratic majorant on the open interval.
The majorant may reach the cap at the endpoint. -/
theorem quadratic_upper_bound_on_sublevel {f g : ℝ → ℝ} {a M T cap : ℝ}
    (hT : 0 ≤ T) (hstart : f 0 < cap)
    (hder : ∀ t, HasDerivAt f (g t) t)
    (hloc : ∀ t ∈ Icc 0 T, f t ≤ cap → g t ≤ a + M * t)
    (hmajor : ∀ t ∈ Ioo 0 T, f 0 + a * t + M * t ^ 2 / 2 < cap) :
    f T ≤ f 0 + a * T + M * T ^ 2 / 2 := by
  have hcont : Continuous f := continuous_iff_continuousAt.2 fun t => (hder t).continuousAt
  have hstay : ∀ t ∈ Icc 0 T, f t ≤ cap := by
    intro t ht
    by_contra! hfail
    obtain ⟨r, hr, hfr, hr_first⟩ := first_level_hit hcont ht.1 hstart hfail.le
    have hrt : r < t := lt_of_le_of_ne hr.2 (by
      intro heq
      rw [heq] at hfr
      exact (ne_of_gt hfail) hfr)
    have hrt' : r < T := hrt.trans_le ht.2
    have hq := quadratic_upper_bound hr.1.le hder (a := a) (M := M) (fun s hs =>
      hloc s ⟨hs.1.le, hs.2.le.trans hrt'.le⟩ (hr_first s ⟨hs.1.le, hs.2⟩).le)
    exact (not_lt_of_ge (hfr.symm.le.trans hq)) (hmajor r ⟨hr.1, hrt'⟩)
  exact quadratic_upper_bound hT hder (fun t ht =>
    hloc t ⟨ht.1.le, ht.2.le⟩ (hstay t ⟨ht.1.le, ht.2.le⟩))

/-- Scalar estimate for the first ray, starting at `y`, in the generalized
local cocoercivity argument. -/
theorem norm_sq_le_of_localized_ray {f g : ℝ → ℝ} {G M Φ : ℝ}
    (hG : 0 < G) (hM : 0 < M) (hΦ : f 0 ≤ Φ)
    (hmin : ∀ t, 0 ≤ f t)
    (hder : ∀ t, HasDerivAt f (g t) t) (hg : Continuous g) (hneg : g 0 = -G)
    (hloc : ∀ t ∈ Icc 0 (G / M), f t ≤ f 0 → g t ≤ -G + M * t) :
    G ^ 2 ≤ 2 * M * Φ := by
  have hlen : 0 < G / M := by positivity
  have hstep : M * (G / M) = G := by field_simp
  have h := localized_descent hG hM.le hlen hstep.le hg hder hneg hloc
    (G / M) ⟨hlen.le, le_rfl⟩
  have hval : f 0 - G * (G / M) + M * (G / M) ^ 2 / 2 = f 0 - G ^ 2 / (2 * M) := by
    field_simp
    ring
  rw [hval] at h
  have haux : G ^ 2 / (2 * M) ≤ Φ := by linarith only [h, hΦ, hmin (G / M)]
  have hscaled := (div_le_iff₀ (show 0 < 2 * M by positivity)).1 haux
  nlinarith only [hscaled]

/-- Scalar tilted-ray estimate at `x` in the generalized local cocoercivity proof.
`A` is the dual norm of the gradient difference and `B` the dual norm of the
gradient at `y`. The inequality with `D` expresses minimality of the affine
tilt at `y`. -/
theorem cocoercivity_of_localized_ray {f g : ℝ → ℝ} {A B M Φ j D : ℝ}
    (hA : 0 < A) (hM : 0 < M) (hΦ : 0 < Φ) (hf₀ : f 0 ≤ Φ)
    (hB : B ^ 2 ≤ 2 * M * Φ) (hj : -B ≤ j)
    (hder : ∀ t, HasDerivAt f (g t) t) (hinit : g 0 = -A - j)
    (hloc : ∀ t ∈ Icc 0 (A / M), f t ≤ 2 * Φ → g t ≤ g 0 + M * t)
    (htilt : ∀ t ∈ Icc 0 (A / M), -D ≤ f t - f 0 + t * j) :
    A ^ 2 ≤ 2 * M * D := by
  let T := A / M
  have hT : 0 < T := by positivity
  have hMT : M * T = A := by dsimp [T]; field_simp
  have hcap : ∀ t ∈ Ioo 0 T, f 0 + g 0 * t + M * t ^ 2 / 2 < 2 * Φ := by
    intro t ht
    have hst := mul_le_mul_of_nonneg_right
      (show g 0 ≤ B - A by linarith only [hj, hinit]) ht.1.le
    have hquadratic : M * t ^ 2 ≤ A * t := by
      have h := mul_le_mul_of_nonneg_left ht.2.le hM.le
      rw [hMT] at h
      nlinarith only [mul_le_mul_of_nonneg_right h ht.1.le]
    have hfinish : (B - A) * T + M * T ^ 2 / 2 ≤ Φ := by
      have haux := sq_nonneg (A - B)
      have hscaled : T * ((B - A) + M * T / 2) * (2 * M) ≤ Φ * (2 * M) := by
        calc
          _ = 2 * B * A - A ^ 2 := by
            rw [hMT]
            calc
              T * (B - A + A / 2) * (2 * M) = (M * T) * (2 * B - A) := by ring
              _ = _ := by rw [hMT]; ring
          _ ≤ Φ * (2 * M) := by nlinarith only [haux, hB]
      have := le_of_mul_le_mul_right hscaled (show 0 < 2 * M by positivity)
      nlinarith only [this]
    have hcoef : B - A + M * T / 2 ≤ Φ / T := (le_div_iff₀ hT).2 (by
      nlinarith only [hfinish])
    have hq : (B - A) * t + M * t ^ 2 / 2 ≤ t / T * Φ := by
      calc
        _ ≤ t * (B - A + M * T / 2) := by
          nlinarith only [hquadratic, congrArg (fun z : ℝ => z * t) hMT]
        _ ≤ t * (Φ / T) := mul_le_mul_of_nonneg_left hcoef ht.1.le
        _ = _ := by ring
    have hratio : t / T < 1 := (div_lt_one hT).2 ht.2
    have hstrict := mul_lt_mul_of_pos_right hratio hΦ
    linarith only [hstrict, hq, hf₀, hst]
  have hq := quadratic_upper_bound_on_sublevel hT.le (by linarith only [hΦ, hf₀])
    hder hloc hcap
  have hlo := htilt T ⟨hT.le, le_rfl⟩
  have hval : A * T - M * T ^ 2 / 2 = A ^ 2 / (2 * M) := by
    dsimp [T]
    field_simp
    ring
  have haux : A ^ 2 / (2 * M) ≤ D := by
    rw [hinit] at hq
    nlinarith only [hlo, hq, hval]
  have hscaled := (div_le_iff₀ (show 0 < 2 * M by positivity)).1 haux
  nlinarith only [hscaled]

end A2ODA
