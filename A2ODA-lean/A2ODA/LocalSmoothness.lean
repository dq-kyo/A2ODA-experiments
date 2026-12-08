import A2ODA.Paper
import A2ODA.LineEstimates

/-!
# Generalized local cocoercivity

We work along lines, using the exact supporting affine model and the
norming direction supplied by the duality map.
-/

open Set

namespace A2ODA
namespace Input

variable {E D : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup D] [Module ℝ D]
variable (I : Input E D)

def normBall (center : E) (R : ℝ) : Set E := {x | I.geom.pNorm (x - center) ≤ R}

def GapLipschitzOn (xstar : E) (L H ν : ℝ) (s : Set E) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, I.geom.qNorm (I.g x - I.g y) ≤
    (L + H * (max (I.gap xstar x) (I.gap xstar y)) ^ ν) * I.geom.pNorm (x - y)

theorem gapLipschitz_of_cocoercive {xstar : E} (hmin : I.Minimizer xstar)
    {L H ν : ℝ} (hL : 0 ≤ L) (hH : 0 ≤ H) {s : Set E}
    (hco : I.CocoerciveOn xstar L H ν s) : I.GapLipschitzOn xstar L H ν s := by
  intro x hx y hy
  have hxy := hco x hx y hy
  have hyx := hco y hy x hx
  let M := L + H * (max (I.gap xstar x) (I.gap xstar y)) ^ ν
  have hM : 0 ≤ M := add_nonneg hL (mul_nonneg hH
    (Real.rpow_nonneg ((I.gap_nonneg hmin x).trans (le_max_left _ _)) _))
  rw [max_comm (I.gap xstar y) (I.gap xstar x)] at hyx
  exact I.lipschitz_of_cocoercive y x hM hyx hxy

structure LineSmooth : Prop where
  hasDeriv (x v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => I.f (x + s • v)) (I.geom.pair (I.g (x + t • v)) v) t
  continuous (x v : E) : Continuous (fun t : ℝ => I.geom.pair (I.g (x + t • v)) v)

theorem exists_norming_unit {u : D} (hu : 0 < I.geom.qNorm u) :
    ∃ v, I.geom.pNorm v = 1 ∧ I.geom.pair u v = I.geom.qNorm u := by
  refine ⟨(1 / I.geom.qNorm u) • I.geom.J u, ?_, ?_⟩
  · rw [I.geom.pNorm_smul, I.geom.J_norm, abs_of_nonneg (by positivity)]
    field_simp
  · rw [map_smul, smul_eq_mul, I.geom.J_pair]
    field_simp
    <;> ring

theorem gradient_zero_at_minimizer (hline : I.LineSmooth) {x : E} (hmin : I.Minimizer x) :
    I.g x = 0 := by
  let v := I.geom.J (I.g x)
  have hmin' : IsLocalMin (fun t : ℝ => I.f (x + t • v)) 0 := by
    apply IsMinOn.isLocalMin (s := Set.univ)
    · intro t _
      simpa only [zero_smul, add_zero] using hmin (x + t • v)
    · exact Filter.univ_mem
  have h := hmin'.hasDerivAt_eq_zero (hline.hasDeriv x v 0)
  simp only [zero_smul, add_zero, v, I.geom.J_pair] at h
  exact (I.geom.qNorm_zero_iff _).1 (by simpa using h)

theorem distance_of_ball (x y center : E) {R : ℝ} (hx : x ∈ I.normBall center R)
    (hy : y ∈ I.normBall center R) : I.geom.pNorm (x - y) ≤ 2 * R := by
  rw [show x - y = (x - center) - (y - center) by abel]
  exact (I.geom.pNorm_sub_le _ _).trans (by
    have h := add_le_add (show I.geom.pNorm (x - center) ≤ R from hx)
      (show I.geom.pNorm (y - center) ≤ R from hy)
    linarith)

theorem ray_mem_enlarged {x center v : E} {R t : ℝ}
    (hx : x ∈ I.normBall center R) (hv : I.geom.pNorm v = 1)
    (ht : 0 ≤ t) (hmax : t ≤ 2 * R) : x - t • v ∈ I.normBall center (3 * R) := by
  change I.geom.pNorm ((x - t • v) - center) ≤ 3 * R
  rw [show (x - t • v) - center = (x - center) - t • v by abel]
  refine (I.geom.pNorm_sub_le _ _).trans ?_
  rw [I.geom.pNorm_smul, abs_of_nonneg ht, hv, mul_one]
  linarith only [show I.geom.pNorm (x - center) ≤ R from hx, hmax]

theorem gap_ray_derivative (hline : I.LineSmooth) (x v xstar : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => I.gap xstar (x - s • v))
      (-(I.geom.pair (I.g (x - t • v)) v)) t := by
  have h := (hline.hasDeriv x (-v) t).sub_const (I.f xstar)
  simpa only [gap, smul_neg, ← sub_eq_add_neg, map_neg] using h

theorem gap_ray_derivative_cont (hline : I.LineSmooth) (x v : E) :
    Continuous (fun s : ℝ => -(I.geom.pair (I.g (x - s • v)) v)) := by
  simpa only [smul_neg, ← sub_eq_add_neg, map_neg] using hline.continuous x (-v)

theorem gap_ray_estimate {xstar x v : E} {L H ν C s : ℝ} {S : Set E}
    (hLip : I.GapLipschitzOn xstar L H ν S) (hH : 0 ≤ H) (hν : 0 ≤ ν) (_hC : 0 ≤ C)
    (hx : x ∈ S) (hxs : x - s • v ∈ S) (hv : I.geom.pNorm v = 1) (hs : 0 ≤ s)
    (hgap₀ : I.gap xstar x ≤ C) (hgap₁ : I.gap xstar (x - s • v) ≤ C)
    (hmin : I.Minimizer xstar) :
    -(I.geom.pair (I.g (x - s • v)) v) ≤
      -(I.geom.pair (I.g x) v) + (L + H * C ^ ν) * s := by
  let y := x - s • v
  have hnorm : I.geom.pNorm (x - y) = s := by
    rw [show x - y = s • v by dsimp [y]; abel, I.geom.pNorm_smul, hv, abs_of_nonneg hs, mul_one]
  have hpow := Real.rpow_le_rpow ((I.gap_nonneg hmin x).trans (le_max_left _ _))
    (max_le hgap₀ hgap₁) hν
  have hL := hLip x hx y hxs
  rw [hnorm] at hL
  have hL' := hL.trans (mul_le_mul_of_nonneg_right
    (add_le_add_left (mul_le_mul_of_nonneg_left hpow hH) _) hs)
  have hp := I.geom.abs_pair_le (I.g x - I.g y) v
  rw [hv, mul_one] at hp
  have hp' := (le_abs_self _).trans (hp.trans hL')
  simp only [map_sub, LinearMap.sub_apply] at hp'
  linarith only [hp']

/-- Local Lipschitz control on the ball of radius `3R` gives the
cocoercivity inequality on the ball of radius `R`. -/
theorem generalized_local_cocoercivity (hline : I.LineSmooth) (hconv : I.Supporting)
    {xstar : E} (hmin : I.Minimizer xstar) (center : E) {R L H ν : ℝ}
    (hR : 0 < R) (hstar : xstar ∈ I.normBall center R)
    (hL : 0 ≤ L) (hH : 0 ≤ H) (hν : 0 ≤ ν)
    (hLip : I.GapLipschitzOn xstar L H ν (I.normBall center (3 * R))) :
    I.CocoerciveOn xstar L ((2 : ℝ) ^ ν * H) ν (I.normBall center R) := by
  intro x hx y hy
  let Φ := max (I.gap xstar x) (I.gap xstar y)
  let M := L + H * Φ ^ ν
  let M' := L + H * (2 * Φ) ^ ν
  let a := I.geom.qNorm (I.g x - I.g y)
  let b := I.geom.qNorm (I.g y)
  have hΦ : 0 ≤ Φ := (I.gap_nonneg hmin _).trans (le_max_left _ _)
  have hM : 0 ≤ M := add_nonneg hL (mul_nonneg hH (Real.rpow_nonneg hΦ _))
  have hMle : M ≤ M' := add_le_add_left (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hΦ (by linarith) hν) hH) _
  have hMb : M' = L + ((2 : ℝ) ^ ν * H) * Φ ^ ν := by
    unfold M'
    rw [Real.mul_rpow (by norm_num) hΦ]
    ring
  have ha0 : 0 ≤ a := I.geom.qNorm_nonneg _
  rw [show I.g y - I.g x = -(I.g x - I.g y) by abel, I.geom.qNorm_neg]
  change a ^ 2 ≤ 2 * (L + ((2 : ℝ) ^ ν * H) * Φ ^ ν) * I.bregman x y
  rw [← hMb]
  by_cases haz : a = 0
  · rw [haz, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact mul_nonneg (mul_nonneg (by norm_num) (hM.trans hMle)) (I.bregman_nonneg hconv _ _)
  have ha := lt_of_le_of_ne ha0 (Ne.symm haz)
  have hΦpos : 0 < Φ := by
    by_contra! h
    have hx0 : I.gap xstar x = 0 := le_antisymm ((le_max_left _ _).trans h) (I.gap_nonneg hmin _)
    have hy0 : I.gap xstar y = 0 := le_antisymm ((le_max_right _ _).trans h) (I.gap_nonneg hmin _)
    have hmin_x : I.Minimizer x := fun z => by
      have h := hmin z
      dsimp [gap] at hx0
      linarith
    have hmin_y : I.Minimizer y := fun z => by
      have h := hmin z
      dsimp [gap] at hy0
      linarith
    exact haz (by simp [a, I.gradient_zero_at_minimizer hline hmin_x,
      I.gradient_zero_at_minimizer hline hmin_y])
  have hsub {z : E} (hz : z ∈ I.normBall center R) : z ∈ I.normBall center (3 * R) := by
    exact (show I.geom.pNorm (z - center) ≤ R from hz).trans (by linarith)
  have haR : a ≤ M * (2 * R) :=
    (hLip x (hsub hx) y (hsub hy)).trans
      (mul_le_mul_of_nonneg_left (I.distance_of_ball x y center hx hy) hM)
  have hMp : 0 < M := by
    by_contra! h
    have hzero : M = 0 := le_antisymm h hM
    rw [hzero, zero_mul] at haR
    exact (not_le_of_gt ha) haR
  have hM'p := hMp.trans_le hMle
  have hb : b ^ 2 ≤ 2 * M * Φ := by
    have hb0 : 0 ≤ b := I.geom.qNorm_nonneg _
    by_cases hzero : b = 0
    · rw [hzero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      positivity
    have hbp := lt_of_le_of_ne hb0 (Ne.symm hzero)
    obtain ⟨w, hw, hpair⟩ := I.exists_norming_unit hbp
    have hstar0 := I.gradient_zero_at_minimizer hline hmin
    have hbR : b ≤ M * (2 * R) := by
      have h := hLip y (hsub hy) xstar (hsub hstar)
      rw [hstar0, sub_zero, show I.gap xstar xstar = 0 by simp [gap],
        max_eq_left (I.gap_nonneg hmin y)] at h
      have hl := Real.rpow_le_rpow (I.gap_nonneg hmin y) (le_max_right (I.gap xstar x) _) hν
      apply h.trans
      exact (mul_le_mul_of_nonneg_right (add_le_add_left (mul_le_mul_of_nonneg_left hl hH) _)
        (I.geom.pNorm_nonneg _)).trans (mul_le_mul_of_nonneg_left
          (I.distance_of_ball y xstar center hy hstar) hM)
    have hlen : b / M ≤ 2 * R := (div_le_iff₀ hMp).2 (by simpa [mul_comm] using hbR)
    refine norm_sq_le_of_localized_ray hbp hMp (by simpa only [zero_smul, sub_zero] using
      (le_max_right (I.gap xstar x) (I.gap xstar y))) (fun _ => I.gap_nonneg hmin _)
      (I.gap_ray_derivative hline y w xstar) (I.gap_ray_derivative_cont hline y w) ?_ ?_
    · simpa only [zero_smul, sub_zero] using congrArg Neg.neg hpair
    · intro t ht hlevel
      rw [zero_smul, sub_zero] at hlevel
      have htR := ht.2.trans hlen
      have h := I.gap_ray_estimate hLip hH hν hΦ (hsub hy)
        (I.ray_mem_enlarged hy hw ht.1 htR) hw ht.1 (le_max_right _ _)
        (hlevel.trans (le_max_right _ _)) hmin
      rw [hpair] at h
      exact h
  obtain ⟨u, hu, hpair⟩ := I.exists_norming_unit ha
  have hlen : a / M' ≤ 2 * R := (div_le_iff₀ hM'p).2 (by
    calc
      _ ≤ M * (2 * R) := haR
      _ ≤ M' * (2 * R) := mul_le_mul_of_nonneg_right hMle (by positivity)
      _ = _ := mul_comm _ _)
  have hj : -b ≤ I.geom.pair (I.g y) u := by
    have h := I.geom.abs_pair_le (I.g y) u
    rw [hu, mul_one] at h
    exact (abs_le.mp h).1
  refine cocoercivity_of_localized_ray ha hM'p hΦpos (by
      simpa only [zero_smul, sub_zero] using (le_max_left (I.gap xstar x) (I.gap xstar y)))
    (hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMle (by norm_num)) hΦ))
    hj (I.gap_ray_derivative hline x u xstar) ?_ ?_ ?_
  · rw [zero_smul, sub_zero]
    simp only [map_sub, LinearMap.sub_apply] at hpair
    linarith only [hpair]
  · intro t ht hlevel
    have htR := ht.2.trans hlen
    have hxΦ : I.gap xstar x ≤ 2 * Φ := (le_max_left _ _).trans (by linarith)
    simpa only [zero_smul, sub_zero] using I.gap_ray_estimate hLip hH hν (by positivity)
      (hsub hx) (I.ray_mem_enlarged hx hu ht.1 htR) hu ht.1 hxΦ hlevel hmin
  · intro t _
    have ht := hconv y (x - t • u)
    rw [show (x - t • u) - y = (x - y) - t • u by abel, map_sub, map_smul, smul_eq_mul] at ht
    simp only [gap, zero_smul, sub_zero, bregman]
    linarith only [ht]

end Input
end A2ODA
