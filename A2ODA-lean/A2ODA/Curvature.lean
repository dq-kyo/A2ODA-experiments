import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Semicontinuous
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compactness lemmas for the curvature characterization

The closest-point set and the gap-dependent excess are expressed separately
from the particular gradient and norm used to define pointwise curvature.
-/

open Set Metric

namespace A2ODA

section NearestPoints

variable {X : Type*} [MetricSpace X] [ProperSpace X]

def nearestPoints (Ω minima : Set X) : Set X :=
  {z | ∃ x ∈ Ω, z ∈ minima ∧ infDist x minima = dist x z}

theorem nearestPoints_nonempty {Ω minima : Set X} (hΩ : Ω.Nonempty)
    (hclosed : IsClosed minima) (hne : minima.Nonempty) :
    (nearestPoints Ω minima).Nonempty := by
  obtain ⟨x, hx⟩ := hΩ
  obtain ⟨z, hz, heq⟩ := hclosed.exists_infDist_eq_dist hne x
  exact ⟨z, x, hx, hz, heq⟩

theorem isCompact_nearestPoints {Ω minima : Set X} (hΩ : IsCompact Ω)
    (hclosed : IsClosed minima) (hne : minima.Nonempty) :
    IsCompact (nearestPoints Ω minima) := by
  obtain ⟨z₀, hz₀⟩ := hne
  obtain ⟨R, hR⟩ := hΩ.isBounded.subset_closedBall z₀
  let graph : Set (X × X) :=
    (Ω ×ˢ (minima ∩ closedBall z₀ (2 * R))) ∩
      {w | infDist w.1 minima = dist w.1 w.2}
  have hg : IsCompact graph := (hΩ.prod ((isCompact_closedBall z₀ (2 * R)).inter_left hclosed)).inter_right
    (isClosed_eq ((continuous_infDist_pt minima).comp continuous_fst) (continuous_fst.dist continuous_snd))
  have heq : nearestPoints Ω minima = Prod.snd '' graph := by
    ext z
    constructor
    · rintro ⟨x, hx, hz, heq⟩
      have hxR := mem_closedBall.mp (hR hx)
      have hxz : dist x z ≤ dist x z₀ := heq.symm.le.trans (infDist_le_dist_of_mem hz₀)
      have hzR : dist z z₀ ≤ 2 * R := by
        have h := dist_triangle z x z₀
        rw [dist_comm z x] at h
        linarith
      exact ⟨(x, z), ⟨⟨hx, hz, mem_closedBall.mpr hzR⟩, heq⟩, rfl⟩
    · rintro ⟨⟨x, y⟩, ⟨⟨hx, hy, _⟩, heq⟩, rfl⟩
      exact ⟨x, hx, hy, heq⟩
  rw [heq]
  exact hg.image continuous_snd

end NearestPoints

section LocalModulus

open Filter
open scoped Topology

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

def LocalSlopeBound (F : X → Y) (x : X) (L : ℝ) : Prop :=
  0 ≤ L ∧ ∃ r > 0, ∀ u ∈ ball x r, ∀ v ∈ ball x r, dist (F u) (F v) ≤ L * dist u v

noncomputable def pointwiseModulus (F : X → Y) (x : X) : ℝ :=
  sInf {L | LocalSlopeBound F x L}

private theorem slopeBounds_bddBelow (F : X → Y) (x : X) :
    BddBelow {L | LocalSlopeBound F x L} := ⟨0, fun _ h => h.1⟩

theorem pointwiseModulus_nonneg {F : X → Y} {x : X} (h : ∃ L, LocalSlopeBound F x L) :
    0 ≤ pointwiseModulus F x :=
  le_csInf h (fun _ hb => hb.1)

theorem pointwiseModulus_le {F : X → Y} {x : X} {L : ℝ} (h : LocalSlopeBound F x L) :
    pointwiseModulus F x ≤ L :=
  csInf_le (slopeBounds_bddBelow F x) h

theorem localSlope_exists_of_modulus_lt {F : X → Y} {x : X} {L : ℝ}
    (h : ∃ C, LocalSlopeBound F x C) (hL : pointwiseModulus F x < L) :
    LocalSlopeBound F x L := by
  obtain ⟨C, hC, hlt⟩ := exists_lt_of_csInf_lt h hL
  rcases hC with ⟨hCn, r, hr, hLip⟩
  exact ⟨hCn.trans hlt.le, r, hr, fun u hu v hv =>
    (hLip u hu v hv).trans (mul_le_mul_of_nonneg_right hlt.le dist_nonneg)⟩

theorem pointwiseModulus_upperSemicontinuous {F : X → Y}
    (h : ∀ x, ∃ L, LocalSlopeBound F x L) :
    UpperSemicontinuous (pointwiseModulus F) := by
  intro x L hx
  let C := (pointwiseModulus F x + L) / 2
  have hC : pointwiseModulus F x < C := by dsimp [C]; linarith
  have hCL : C < L := by dsimp [C]; linarith
  obtain ⟨hn, r, hr, hLip⟩ := localSlope_exists_of_modulus_lt (h x) hC
  filter_upwards [ball_mem_nhds x (show 0 < r / 2 by positivity)] with y hy
  have hsub : ball y (r / 2) ⊆ ball x r := by
    apply ball_subset_ball'
    have hd := mem_ball.mp hy
    linarith
  exact (pointwiseModulus_le (show LocalSlopeBound F y C from ⟨hn, r / 2, by positivity,
    fun u hu v hv => hLip u (hsub hu) v (hsub hv)⟩)).trans_lt hCL

/-- Uniform local control of the increments on an interval gives endpoint
control, by continuous induction. -/
theorem interval_distance_of_local_bound {F : ℝ → Y} {a b L : ℝ} (hab : a ≤ b)
    (hF : Continuous F)
    (hlocal : ∀ t ∈ Icc a b, ∃ ε > 0, ∀ s ∈ Icc a b, t ≤ s → s - t < ε →
      dist (F s) (F t) ≤ L * (s - t)) :
    dist (F b) (F a) ≤ L * (b - a) := by
  let s := {t : ℝ | dist (F t) (F a) ≤ L * (t - a)}
  have hclosed : IsClosed (s ∩ Icc a b) := IsClosed.inter
    (isClosed_le (hF.dist continuous_const) (continuous_const.mul (continuous_id.sub continuous_const)))
    isClosed_Icc
  have ha : a ∈ s := by simp [s]
  apply hclosed.Icc_subset_of_forall_exists_gt ha _ (right_mem_Icc.mpr hab)
  rintro t ⟨hts, htab⟩ v htv
  have htv' : t < v := htv
  obtain ⟨ε, hε, hnear⟩ := hlocal t ⟨htab.1, htab.2.le⟩
  let u := t + (min ε (min (v - t) (b - t))) / 2
  have hu : t < u := by
    have h := lt_min hε (lt_min (sub_pos.mpr htv') (sub_pos.mpr htab.2))
    dsimp [u]
    linarith
  have huv : u ≤ v := by
    have h := (min_le_right ε (min (v - t) (b - t))).trans (min_le_left _ _)
    dsimp [u]
    linarith
  have hub : u ≤ b := by
    have h := (min_le_right ε (min (v - t) (b - t))).trans (min_le_right _ _)
    dsimp [u]
    linarith only [h, htab.2]
  have hdist : u - t < ε := by
    have h := min_le_left ε (min (v - t) (b - t))
    dsimp [u]
    linarith
  refine ⟨u, ⟨?_, hu, huv⟩⟩
  change dist (F u) (F a) ≤ L * (u - a)
  calc
    _ ≤ dist (F u) (F t) + dist (F t) (F a) := dist_triangle _ _ _
    _ ≤ L * (u - t) + L * (t - a) :=
      add_le_add (hnear u ⟨htab.1.trans hu.le, hub⟩ hu.le hdist) hts
    _ = _ := by ring

theorem continuous_of_localSlope {F : X → Y} (hloc : ∀ x, ∃ L, LocalSlopeBound F x L) :
    Continuous F := by
  apply continuous_iff_continuousAt.2
  intro x
  obtain ⟨L, _, r, hr, h⟩ := hloc x
  exact continuousAt_of_locally_lipschitz hr L (fun y hy => h y hy x (mem_ball_self hr))

/-- Local modulus bounds globalize along a constant-speed or Lipschitz path. -/
theorem pointwiseModulus_path_bound {F : X → Y} (hloc : ∀ x, ∃ L, LocalSlopeBound F x L)
    {z : ℝ → X} {K L : ℝ} (hK : 0 ≤ K) (hz : Continuous z)
    (hspeed : ∀ s t, dist (z s) (z t) ≤ K * |s - t|)
    (hmod : ∀ t ∈ Icc (0 : ℝ) 1, pointwiseModulus F (z t) ≤ L) :
    dist (F (z 1)) (F (z 0)) ≤ L * K := by
  have hL : 0 ≤ L := (pointwiseModulus_nonneg (hloc (z 0))).trans (hmod 0 ⟨le_rfl, zero_le_one⟩)
  have heps (ε : ℝ) (hε : 0 < ε) : dist (F (z 1)) (F (z 0)) ≤ (L + ε) * K := by
    have hcont := (continuous_of_localSlope hloc).comp hz
    have h := interval_distance_of_local_bound (F := F ∘ z) (L := (L + ε) * K) zero_le_one hcont
      (fun t ht => by
        have hLt : pointwiseModulus F (z t) < L + ε := (hmod t ht).trans_lt (by linarith)
        obtain ⟨hC, r, hr, hbound⟩ := localSlope_exists_of_modulus_lt (hloc (z t)) hLt
        refine ⟨r / (K + 1), by positivity, fun s _ hts hdiff => ?_⟩
        have hs := hspeed s t
        rw [abs_of_nonneg (sub_nonneg.mpr hts)] at hs
        have hy : z s ∈ ball (z t) r := by
          have h := (lt_div_iff₀ (show 0 < K + 1 by positivity)).1 hdiff
          have h' := sub_nonneg.mpr hts
          exact hs.trans_lt (by nlinarith only [h, h'])
        calc
          _ ≤ (L + ε) * dist (z s) (z t) := hbound _ hy _ (mem_ball_self hr)
          _ ≤ (L + ε) * (K * (s - t)) := mul_le_mul_of_nonneg_left hs hC
          _ = _ := by ring)
    simpa only [Function.comp_apply, sub_zero, mul_one] using h
  by_cases hk : K = 0
  · simpa only [hk, mul_zero] using heps 1 zero_lt_one
  · by_contra! h
    let ε := (dist (F (z 1)) (F (z 0)) - L * K) / (2 * K)
    have hK' := lt_of_le_of_ne hK (Ne.symm hk)
    have hε : 0 < ε := div_pos (sub_pos.mpr h) (by positivity)
    have he : ε * (2 * K) = dist (F (z 1)) (F (z 0)) - L * K := by
      dsimp [ε]
      exact div_mul_cancel₀ _ (by positivity)
    nlinarith only [heps ε hε, he, h]

end LocalModulus

section DerivativeNorm

open Filter
open scoped Topology NNReal

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- At a point where the gradient is strictly differentiable, the
pointwise two-point Lipschitz modulus is the Hessian operator norm. -/
theorem pointwiseModulus_eq_derivative_norm {F : X → Y} {x : X} {A : X →L[ℝ] Y}
    (hF : HasStrictFDerivAt F A x) : pointwiseModulus F x = ‖A‖ := by
  have hisBound {K : ℝ≥0} (hs : ∃ s ∈ 𝓝 x, LipschitzOnWith K F s) :
      LocalSlopeBound F x K := by
    obtain ⟨s, hs, hLip⟩ := hs
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hs
    exact ⟨K.coe_nonneg, r, hr, fun u hu v hv =>
      lipschitzOnWith_iff_dist_le_mul.mp hLip u (hsub hu) v (hsub hv)⟩
  apply le_antisymm
  · by_contra! h
    let b := ((pointwiseModulus F x + ‖A‖) / 2).toNNReal
    have hpos : 0 ≤ (pointwiseModulus F x + ‖A‖) / 2 := by
      linarith only [norm_nonneg A, h]
    have hb : (b : ℝ) = (pointwiseModulus F x + ‖A‖) / 2 := Real.coe_toNNReal _ hpos
    have hb' : ‖A‖₊ < b := by
      change ‖A‖ < (b : ℝ)
      rw [hb]
      linarith only [h]
    have hlocal := hisBound (hF.exists_lipschitzOnWith_of_nnnorm_lt b hb')
    have hle := pointwiseModulus_le hlocal
    rw [hb] at hle
    linarith only [h, hle]
  · obtain ⟨K, hK⟩ := hF.exists_lipschitzOnWith
    unfold pointwiseModulus
    have hne : ({L : ℝ | LocalSlopeBound F x L} : Set ℝ).Nonempty :=
      ⟨(K : ℝ), hisBound hK⟩
    apply le_csInf hne
    rintro L ⟨hL, r, hr, hLip⟩
    have hlip : LipschitzOnWith L.toNNReal F (ball x r) := by
      apply lipschitzOnWith_iff_dist_le_mul.2
      simpa only [Real.coe_toNNReal L hL] using hLip
    exact (hF.hasFDerivAt.le_of_lipschitzOn (ball_mem_nhds x hr) hlip).trans_eq
      (Real.coe_toNNReal L hL)

end DerivativeNorm

section Excess

variable {X : Type*} [TopologicalSpace X]

/-- Supremum of the excess on the sublevel set, with the empty case zero. -/
noncomputable def excessModulus (Ω : Set X) (gap curvature : X → ℝ) (Γ t : ℝ) : ℝ :=
  sSup (insert 0 ((fun x => max (curvature x - Γ) 0) '' {x ∈ Ω | gap x ≤ t}))

private theorem excessValues_bdd {Ω : Set X} {curvature gap : X → ℝ} {Γ t C : ℝ}
    (hC : ∀ x ∈ Ω, curvature x ≤ C) :
    BddAbove (insert 0 ((fun x => max (curvature x - Γ) 0) '' {x ∈ Ω | gap x ≤ t})) := by
  refine ⟨max (C - Γ) 0, ?_⟩
  rintro a (rfl | ⟨x, hx, rfl⟩)
  · exact le_max_right _ _
  · exact max_le_max (sub_le_sub_right (hC x hx.1) _) le_rfl

theorem excessModulus_nonneg {Ω : Set X} {curvature gap : X → ℝ} {Γ t C : ℝ}
    (hC : ∀ x ∈ Ω, curvature x ≤ C) : 0 ≤ excessModulus Ω gap curvature Γ t :=
  le_csSup (excessValues_bdd hC) (mem_insert _ _)

theorem excessModulus_mono {Ω : Set X} {curvature gap : X → ℝ} {Γ C : ℝ}
    (hC : ∀ x ∈ Ω, curvature x ≤ C) : Monotone (excessModulus Ω gap curvature Γ) := by
  intro s t hst
  apply csSup_le ⟨0, mem_insert _ _⟩
  intro z hz
  apply le_csSup (excessValues_bdd hC)
  rcases hz with h | ⟨x, hx, rfl⟩
  · simpa only [h] using (mem_insert (0 : ℝ) _)
  · exact mem_insert_of_mem _ ⟨x, ⟨hx.1, hx.2.trans hst⟩, rfl⟩

theorem curvature_le_add_excess {Ω : Set X} {curvature gap : X → ℝ} {Γ C : ℝ}
    (hC : ∀ x ∈ Ω, curvature x ≤ C) {x : X} (hx : x ∈ Ω) :
    curvature x ≤ Γ + excessModulus Ω gap curvature Γ (gap x) := by
  have h : max (curvature x - Γ) 0 ≤ excessModulus Ω gap curvature Γ (gap x) :=
    le_csSup (excessValues_bdd hC) (mem_insert_of_mem _ ⟨x, ⟨hx, le_rfl⟩, rfl⟩)
  linarith only [h, le_max_left (curvature x - Γ) 0]

theorem excessModulus_at_zero {Ω : Set X} {curvature gap : X → ℝ} {Γ C : ℝ}
    (hC : ∀ x ∈ Ω, curvature x ≤ C) (hgap : ∀ x ∈ Ω, 0 ≤ gap x)
    (hzero : ∀ x ∈ Ω, gap x = 0 → curvature x ≤ Γ) :
    excessModulus Ω gap curvature Γ 0 = 0 := by
  apply le_antisymm _ (excessModulus_nonneg hC)
  apply csSup_le ⟨0, mem_insert _ _⟩
  rintro a (rfl | ⟨x, hx, rfl⟩)
  · exact le_rfl
  · exact max_le (sub_nonpos.mpr (hzero x hx.1 (le_antisymm hx.2 (hgap x hx.1)))) le_rfl

/-- Epsilon-delta form of the right limit of the excess modulus at zero. -/
theorem excessModulus_small {Ω : Set X} {curvature gap : X → ℝ} {Γ : ℝ}
    (hΩ : IsCompact Ω) (hcont : Continuous gap) (husc : UpperSemicontinuous curvature)
    (hgap : ∀ x ∈ Ω, 0 ≤ gap x)
    (hzero : ∀ x ∈ Ω, gap x = 0 → curvature x ≤ Γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t < δ, excessModulus Ω gap curvature Γ t ≤ ε := by
  let K := Ω ∩ {x | Γ + ε ≤ curvature x}
  have hK : IsCompact K := hΩ.inter_right (husc.isClosed_preimage _)
  obtain ⟨δ, hδ, hmin⟩ : ∃ δ > 0, ∀ x ∈ K, δ ≤ gap x := by
    by_cases hne : K.Nonempty
    · obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hne hcont.continuousOn
      have hg := hgap x hx.1
      have hgapPos : 0 < gap x := by
        by_contra! h
        have hc := hzero x hx.1 (le_antisymm h hg)
        have hz : Γ + ε ≤ curvature x := hx.2
        linarith
      exact ⟨gap x, hgapPos, fun y hy => hmin hy⟩
    · exact ⟨1, zero_lt_one, fun x hx => False.elim (hne ⟨x, hx⟩)⟩
  refine ⟨δ, hδ, fun t ht => ?_⟩
  apply csSup_le ⟨0, mem_insert _ _⟩
  rintro a (rfl | ⟨x, hx, rfl⟩)
  · exact hε.le
  · apply max_le _ hε.le
    by_contra! hlt
    have hxK : x ∈ K := ⟨hx.1, by change Γ + ε ≤ curvature x; linarith⟩
    exact (not_le_of_gt (hx.2.trans_lt ht)) (hmin x hxK)

/-- Quantitative excess-curvature bound under curvature growth and a gap
error bound, with the exponent `η / r`. -/
theorem excessModulus_of_power_growth {Ω : Set X} {curvature gap : X → ℝ}
    {Γ M κ η r : ℝ} (hM : 0 ≤ M) (hκ : 0 < κ) (hη : 0 ≤ η) (hr : 0 < r)
    (hgrowth : ∀ x ∈ Ω, ∃ d : ℝ, 0 ≤ d ∧
      curvature x - Γ ≤ M * d ^ η ∧ κ * d ^ r ≤ gap x)
    {t : ℝ} (ht : 0 ≤ t) :
    excessModulus Ω gap curvature Γ t ≤ M * κ ^ (-(η / r)) * t ^ (η / r) := by
  have hν : 0 ≤ η / r := div_nonneg hη hr.le
  have hbound : 0 ≤ M * κ ^ (-(η / r)) * t ^ (η / r) := by positivity
  apply csSup_le ⟨0, mem_insert _ _⟩
  rintro a (rfl | ⟨x, hx, rfl⟩)
  · exact hbound
  · obtain ⟨d, hd, hc, hh⟩ := hgrowth x hx.1
    have hdiv : d ^ r ≤ t / κ := (le_div_iff₀ hκ).2 (by
      have h := hh.trans hx.2
      linarith only [h, mul_comm κ (d ^ r)])
    have hp := Real.rpow_le_rpow (Real.rpow_nonneg hd _) hdiv hν
    rw [← Real.rpow_mul hd, show r * (η / r) = η by field_simp [hr.ne'],
      Real.div_rpow ht hκ.le, div_eq_mul_inv, ← Real.rpow_neg hκ.le] at hp
    apply max_le _ hbound
    exact hc.trans ((mul_le_mul_of_nonneg_left hp hM).trans_eq (by ring))

noncomputable def excessPowerConstant (Ω : Set X) (gap curvature : X → ℝ)
    (Γ ε ν : ℝ) : ℝ :=
  sSup (insert 0 ((fun x => max (curvature x - Γ - ε) 0 / gap x ^ ν) ''
    {x ∈ Ω | 0 < gap x}))

/-- Slack in the constant term allows a power bound for any fixed
nonnegative exponent. The supremum defining its coefficient is finite. -/
theorem excessModulus_with_slack {Ω : Set X} {curvature gap : X → ℝ} {Γ C ν : ℝ}
    (hΩ : IsCompact Ω) (hcont : Continuous gap) (husc : UpperSemicontinuous curvature)
    (hgap : ∀ x ∈ Ω, 0 ≤ gap x) (hC : ∀ x ∈ Ω, curvature x ≤ C)
    (hzero : ∀ x ∈ Ω, gap x = 0 → curvature x ≤ Γ) (hν : 0 ≤ ν)
    {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : 0 ≤ t) :
    BddAbove ((fun x => max (curvature x - Γ - ε) 0 / gap x ^ ν) ''
      {x ∈ Ω | 0 < gap x}) ∧
    0 ≤ excessPowerConstant Ω gap curvature Γ ε ν ∧
      excessModulus Ω gap curvature Γ t ≤ ε + excessPowerConstant Ω gap curvature Γ ε ν * t ^ ν := by
  obtain ⟨δ, hδ, hδsmall⟩ := excessModulus_small hΩ hcont husc hgap hzero hε
  let values := insert 0 ((fun x => max (curvature x - Γ - ε) 0 / gap x ^ ν) '' {x ∈ Ω | 0 < gap x})
  let K := max (C - Γ - ε) 0
  have hnear (x : X) (hx : x ∈ Ω) (hxδ : gap x < δ) :
      max (curvature x - Γ - ε) 0 = 0 := by
    have h := (curvature_le_add_excess hC hx).trans (add_le_add_left (hδsmall (gap x) hxδ) _)
    apply max_eq_right
    linarith
  have hbdd : BddAbove values := by
    refine ⟨K / δ ^ ν, ?_⟩
    rintro a (rfl | ⟨x, hx, rfl⟩)
    · positivity
    · by_cases hxδ : gap x < δ
      · change max (curvature x - Γ - ε) 0 / gap x ^ ν ≤ K / δ ^ ν
        rw [hnear x hx.1 hxδ, zero_div]
        positivity
      · exact div_le_div₀ (le_max_right _ _)
          (max_le_max (by linarith only [hC x hx.1]) le_rfl) (by positivity)
          (Real.rpow_le_rpow hδ.le (le_of_not_gt hxδ) hν)
  have hH : 0 ≤ excessPowerConstant Ω gap curvature Γ ε ν := le_csSup hbdd (mem_insert _ _)
  refine ⟨hbdd.mono (subset_insert _ _), hH, csSup_le ⟨0, mem_insert _ _⟩ ?_⟩
  rintro a (rfl | ⟨x, hx, rfl⟩)
  · positivity
  · apply max_le _ (by positivity)
    by_cases hz : 0 < gap x
    · have hratio : max (curvature x - Γ - ε) 0 / gap x ^ ν ≤
          excessPowerConstant Ω gap curvature Γ ε ν :=
        le_csSup hbdd (mem_insert_of_mem _ ⟨x, ⟨hx.1, hz⟩, rfl⟩)
      have h := (div_le_iff₀ (Real.rpow_pos_of_pos hz _)).1 hratio
      have h' := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hz.le hx.2 hν) hH
      linarith only [h, h', le_max_left (curvature x - Γ - ε) 0]
    · have h := hzero x hx.1 (le_antisymm (le_of_not_gt hz) (hgap x hx.1))
      have hnon := mul_nonneg hH (Real.rpow_nonneg ht ν)
      linarith only [h, hε, hnon]

end Excess

section Qualitative

variable {E D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup D]

def LipschitzOnCompacts (F : E → D) : Prop :=
  ∀ s : Set E, IsCompact s → Convex ℝ s →
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ s, ∀ y ∈ s, dist (F x) (F y) ≤ L * dist x y

theorem localSlope_on_compact {F : E → D} (hF : LipschitzOnCompacts F)
    {s : Set E} (hs : IsCompact s) : ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ s, LocalSlopeBound F x L := by
  obtain ⟨R, hR⟩ := hs.isBounded.subset_closedBall (0 : E)
  let t := closedBall (0 : E) (R + 1)
  obtain ⟨L, hL, h⟩ := hF t (isCompact_closedBall _ _) (convex_closedBall _ _)
  refine ⟨L, hL, fun x hx => ⟨hL, 1, zero_lt_one, ?_⟩⟩
  have hsub : ball x 1 ⊆ t := by
    intro u hu
    apply mem_closedBall.2
    have h₁ := dist_triangle u x (0 : E)
    have h₂ := mem_ball.1 hu
    have h₃ := mem_closedBall.1 (hR hx)
    linarith
  exact fun u hu v hv => h u (hsub hu) v (hsub hv)

theorem localSlope_everywhere {F : E → D} (hF : LipschitzOnCompacts F) (x : E) :
    ∃ L, LocalSlopeBound F x L := by
  obtain ⟨L, _, hL⟩ := localSlope_on_compact hF (isCompact_singleton (x := x))
  exact ⟨L, hL x (mem_singleton x)⟩

theorem upperSemicontinuous_exists_max {X : Type*} [TopologicalSpace X]
    {s : Set X} {f : X → ℝ} {C : ℝ} (hs : IsCompact s) (hne : s.Nonempty)
    (husc : UpperSemicontinuous f) (hbound : ∀ x ∈ s, 0 ≤ f x ∧ f x ≤ C) :
    ∃ z ∈ s, ∀ x ∈ s, f x ≤ f z := by
  let K := (s ×ˢ Icc (0 : ℝ) C) ∩ {y : X × ℝ | y.2 ≤ f y.1}
  have hclosed : IsClosed {y : X × ℝ | y.2 ≤ f y.1} := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro y hy
    have hlt : f y.1 < y.2 := lt_of_not_ge hy
    let m := (f y.1 + y.2) / 2
    have hm₁ : f y.1 < m := by dsimp [m]; linarith
    have hm₂ : m < y.2 := by dsimp [m]; linarith
    filter_upwards [(continuous_fst.tendsto y).eventually (husc y.1 m hm₁),
      (continuous_snd.tendsto y).eventually (lt_mem_nhds hm₂)] with w hw₁ hw₂
    exact not_le_of_gt (hw₁.trans hw₂)
  have hK : IsCompact K := (hs.prod isCompact_Icc).inter_right hclosed
  have hneK : K.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨(x, f x), ⟨⟨hx, hbound x hx⟩, by change f x ≤ f x; exact le_rfl⟩⟩
  obtain ⟨⟨z, v⟩, hz, hmax⟩ := hK.exists_isMaxOn hneK continuous_snd.continuousOn
  refine ⟨z, hz.1.1, ?_⟩
  intro x hx
  have h : (x, f x) ∈ K := ⟨⟨hx, hbound x hx⟩, by change f x ≤ f x; exact le_rfl⟩
  exact (show f x ≤ v from hmax h).trans hz.2

/-- Curvature characterization with `Γ` attained at a nearest minimizer
of some point in the compact convex domain. -/
theorem qualitative_curvature {F : E → D} (hF : LipschitzOnCompacts F)
    {Ω : Set E} (hΩ : IsCompact Ω) (hne : Ω.Nonempty) (hconv : Convex ℝ Ω)
    {gap : E → ℝ} (hcont : Continuous gap) (hgapconv : ConvexOn ℝ Ω gap)
    (hgap : ∀ x, 0 ≤ gap x) (hstar : {x | gap x = 0}.Nonempty) :
    ∃ z ∈ nearestPoints Ω {x | gap x = 0},
      (∀ w ∈ nearestPoints Ω {x | gap x = 0}, pointwiseModulus F w ≤ pointwiseModulus F z) ∧
      (let Γ := pointwiseModulus F z
       let ω := excessModulus Ω gap (pointwiseModulus F) Γ
       (∀ t, 0 ≤ ω t) ∧ Monotone ω ∧ ω 0 = 0 ∧
         (∀ ε > 0, ∃ δ > 0, ∀ t < δ, ω t ≤ ε) ∧
         (∀ x ∈ Ω, pointwiseModulus F x ≤ Γ + ω (gap x)) ∧
         ∀ x ∈ Ω, ∀ y ∈ Ω, dist (F y) (F x) ≤
           (Γ + ω (max (gap x) (gap y))) * dist y x) := by
  let minima := {x | gap x = 0}
  have hclosed : IsClosed minima := isClosed_eq hcont continuous_const
  have hPn := nearestPoints_nonempty hne hclosed hstar
  have hPc := isCompact_nearestPoints hΩ hclosed hstar
  have hlocal := localSlope_everywhere hF
  have hUS := pointwiseModulus_upperSemicontinuous hlocal
  obtain ⟨C₀, _, hC⟩ := localSlope_on_compact hF hPc
  obtain ⟨z, hz, hmax⟩ := upperSemicontinuous_exists_max hPc hPn hUS
    (C := C₀) (fun x hx => ⟨pointwiseModulus_nonneg (hlocal x), pointwiseModulus_le (hC x hx)⟩)
  let Γ := pointwiseModulus F z
  let ω := excessModulus Ω gap (pointwiseModulus F) Γ
  obtain ⟨C₁, _, hb⟩ := localSlope_on_compact hF hΩ
  have hbound (x : E) (hx : x ∈ Ω) : pointwiseModulus F x ≤ C₁ := pointwiseModulus_le (hb x hx)
  have hzero (x : E) (hx : x ∈ Ω) (hg : gap x = 0) : pointwiseModulus F x ≤ Γ := by
    have hxmin : x ∈ minima := hg
    have hdist : infDist x minima = dist x x := by
      rw [dist_self]
      exact le_antisymm ((infDist_le_dist_of_mem hxmin).trans_eq (dist_self _)) infDist_nonneg
    exact hmax x ⟨x, hx, hxmin, hdist⟩
  refine ⟨z, hz, hmax, fun _ => excessModulus_nonneg hbound, excessModulus_mono hbound,
    excessModulus_at_zero hbound (fun x _ => hgap x) hzero,
    (fun ε hε => excessModulus_small hΩ hcont hUS (fun x _ => hgap x) hzero hε),
    (fun x hx => curvature_le_add_excess hbound hx), ?_⟩
  intro x hx y hy
  let path (t : ℝ) := x + t • (y - x)
  have hpath (t : ℝ) : path t = (1 - t) • x + t • y := by dsimp [path]; module
  have hcontPath : Continuous path := continuous_const.add (continuous_id.smul continuous_const)
  have hdist (s t : ℝ) : dist (path s) (path t) = dist y x * |s - t| := by
    rw [dist_eq_norm, show path s - path t = (s - t) • (y - x) by dsimp [path]; module,
      norm_smul, Real.norm_eq_abs, dist_eq_norm, mul_comm]
  have hmod (t : ℝ) (ht : t ∈ Icc 0 1) :
      pointwiseModulus F (path t) ≤ Γ + ω (max (gap x) (gap y)) := by
    have ha : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hn : 1 - t + t = 1 := by ring
    have hp : path t ∈ Ω := by rw [hpath]; exact hconv hx hy ha ht.1 hn
    have hg : gap (path t) ≤ max (gap x) (gap y) := by
      rw [hpath]
      refine (hgapconv.2 hx hy ha ht.1 hn).trans ?_
      simp only [smul_eq_mul]
      have h := add_le_add (mul_le_mul_of_nonneg_left (le_max_left (gap x) (gap y)) ha)
        (mul_le_mul_of_nonneg_left (le_max_right (gap x) (gap y)) ht.1)
      linarith only [h]
    exact (curvature_le_add_excess hbound hp).trans
      (add_le_add_left (excessModulus_mono hbound hg) _)
  have h := pointwiseModulus_path_bound hlocal (K := dist y x) dist_nonneg hcontPath
    (fun s t => (hdist s t).le) hmod
  have hzero' : path 0 = x := by simp [path]
  have hone : path 1 = y := by rw [hpath]; simp
  rw [hzero', hone] at h
  exact h

/-- Quantitative curvature and gradient bounds for the same maximum over
nearest minimizers as in the qualitative characterization. -/
theorem quantitative_curvature {F : E → D} (hF : LipschitzOnCompacts F)
    {Ω : Set E} (hΩ : IsCompact Ω) (hne : Ω.Nonempty) (hconv : Convex ℝ Ω)
    {gap : E → ℝ} (hcont : Continuous gap) (hgapconv : ConvexOn ℝ Ω gap)
    (hgap : ∀ x, 0 ≤ gap x) (hstar : {x | gap x = 0}.Nonempty) :
    ∃ z ∈ nearestPoints Ω {x | gap x = 0},
      (∀ w ∈ nearestPoints Ω {x | gap x = 0}, pointwiseModulus F w ≤ pointwiseModulus F z) ∧
      (let Γ := pointwiseModulus F z
       let ω := excessModulus Ω gap (pointwiseModulus F) Γ
       (∀ {M κ η r : ℝ}, 0 ≤ M → 0 < κ → 0 < η → η ≤ 1 → 2 ≤ r →
         (∀ x ∈ Ω, ∃ w, gap w = 0 ∧ infDist x {w | gap w = 0} = dist x w ∧
           pointwiseModulus F x - pointwiseModulus F w ≤ M * dist x w ^ η ∧
           κ * dist x w ^ r ≤ gap x) →
         (∀ t ≥ 0, ω t ≤ M * κ ^ (-(η / r)) * t ^ (η / r)) ∧
         (∀ x ∈ Ω, ∀ y ∈ Ω, dist (F y) (F x) ≤
           (Γ + M * κ ^ (-(η / r)) * max (gap x) (gap y) ^ (η / r)) * dist y x)) ∧
       (∀ {ε ν : ℝ}, 0 < ε → 0 ≤ ν → ν < 1 →
         let H := excessPowerConstant Ω gap (pointwiseModulus F) Γ ε ν
         BddAbove ((fun x => max (pointwiseModulus F x - Γ - ε) 0 / gap x ^ ν) ''
           {x ∈ Ω | 0 < gap x}) ∧
         (∀ t ≥ 0, ω t ≤ ε + H * t ^ ν) ∧
         ∀ x ∈ Ω, ∀ y ∈ Ω, dist (F y) (F x) ≤
           (Γ + ε + H * max (gap x) (gap y) ^ ν) * dist y x)) := by
  obtain ⟨z, hz, hmax, _, _, hω₀, _, hcurv, hgrad⟩ :=
    qualitative_curvature hF hΩ hne hconv hcont hgapconv hgap hstar
  let Γ := pointwiseModulus F z
  let ω := excessModulus Ω gap (pointwiseModulus F) Γ
  refine ⟨z, hz, hmax, ?_, ?_⟩
  · intro M κ η r hM hκ hη _ hr hgrowth
    have hω (t : ℝ) (ht : 0 ≤ t) : ω t ≤ M * κ ^ (-(η / r)) * t ^ (η / r) := by
      apply excessModulus_of_power_growth hM hκ hη.le (lt_of_lt_of_le (by norm_num) hr) _ ht
      intro x hx
      obtain ⟨w, hw, hnear, hcur, hlow⟩ := hgrowth x hx
      have hΓ := hmax w ⟨x, hx, hw, hnear⟩
      exact ⟨dist x w, dist_nonneg, (sub_le_sub_left hΓ _).trans hcur, hlow⟩
    refine ⟨hω, fun x hx y hy => (hgrad x hx y hy).trans ?_⟩
    exact mul_le_mul_of_nonneg_right
      (add_le_add_left (hω _ ((hgap x).trans (le_max_left _ _))) _) dist_nonneg
  · intro ε ν hε hν _
    obtain ⟨C, _, hC⟩ := localSlope_on_compact hF hΩ
    have hbound (x : E) (hx : x ∈ Ω) : pointwiseModulus F x ≤ C :=
      pointwiseModulus_le (hC x hx)
    have hzero (x : E) (hx : x ∈ Ω) (h : gap x = 0) : pointwiseModulus F x ≤ Γ := by
      simpa only [h, hω₀, add_zero] using hcurv x hx
    have hs (t : ℝ) (ht : 0 ≤ t) := excessModulus_with_slack hΩ hcont
      (pointwiseModulus_upperSemicontinuous (localSlope_everywhere hF))
      (fun x _ => hgap x) hbound hzero hν hε ht
    refine ⟨(hs 0 le_rfl).1, fun t ht => (hs t ht).2.2, fun x hx y hy => (hgrad x hx y hy).trans ?_⟩
    rw [add_assoc]
    exact mul_le_mul_of_nonneg_right
      (add_le_add_left (hs _ ((hgap x).trans (le_max_left _ _))).2.2 _) dist_nonneg

end Qualitative
end A2ODA
