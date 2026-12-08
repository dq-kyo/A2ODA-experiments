import A2ODA.LocalSmoothness

/-!
# Objective assumptions for the coordinate algorithm

This connects the abstract affine support and line-derivative checks
to the differentiable convex objective stated in the paper.
-/

open Set
open scoped ENNReal

namespace A2ODA

noncomputable def gradientFunctional {n : ℕ} (u : Vec n) : Vec n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (pairingLinear u)

theorem lineSmooth_of_fderiv {n : ℕ} {p q : ℝ≥0∞}
    (hpq : p.HolderConjugate q) (hqFinite : q ≠ ⊤)
    (I : Input (Vec n) (Vec n)) (hgeom : I.geom = coordinateGeometry n hpq hqFinite)
    (hder : ∀ x, HasFDerivAt I.f (gradientFunctional (I.g x)) x)
    (hcont : Continuous I.g) : I.LineSmooth where
  hasDeriv x v t := by
    have hline : HasDerivAt (fun s : ℝ => x + s • v) v t := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const v).const_add x
    have h := (hder (x + t • v)).comp_hasDerivAt t hline
    simpa only [Function.comp_def, gradientFunctional, LinearMap.coe_toContinuousLinearMap',
      hgeom, coordinateGeometry, pairingLinear_apply] using h
  continuous x v := by
    have hline : Continuous (fun t : ℝ => x + t • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simp only [hgeom, coordinateGeometry, pairingLinear_apply, pairing]
    exact continuous_finset_sum _ (fun i _ =>
      ((continuous_apply i).comp (hcont.comp hline)).mul continuous_const)

theorem supporting_of_convex_line {E D : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup D] [Module ℝ D] (I : Input E D)
    (hline : I.LineSmooth) (hconv : ConvexOn ℝ univ I.f) : I.Supporting := by
  intro x y
  let ψ : ℝ → ℝ := fun t => I.f (x + t • (y - x))
  let d : ℝ → ℝ := fun t => I.geom.pair (I.g (x + t • (y - x))) (y - x)
  have hψ : ConvexOn ℝ univ ψ := by
    have h := hconv.comp_affineMap (AffineMap.lineMap x y)
    simpa only [preimage_univ, Function.comp_def, AffineMap.lineMap_apply_module', add_comm x, ψ] using h
  have hd (t : ℝ) : HasDerivAt ψ (d t) t := hline.hasDeriv x (y - x) t
  have hψcont : Continuous ψ := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope ψ d zero_lt_one
    hψcont.continuousOn (fun s _ => hd s)
  have hmono := hψ.monotoneOn_deriv (fun t _ => (hd t).differentiableAt)
  have h := hmono (mem_univ (0 : ℝ)) (mem_univ t) ht.1.le
  rw [(hd 0).deriv, (hd t).deriv, he] at h
  simp only [ψ, d, zero_smul, add_zero, one_smul, add_sub_cancel_left,
    sub_zero, div_one] at h
  rw [show x + (y - x) = y by abel] at h
  linarith

theorem coordinate_ball_compact {n : ℕ} {p q : ℝ≥0∞}
    (hpq : p.HolderConjugate q) (hqFinite : q ≠ ⊤)
    (I : Input (Vec n) (Vec n)) (hgeom : I.geom = coordinateGeometry n hpq hqFinite)
    (xstar : Vec n) : IsCompact (I.ball xstar) := by
  letI : p.HolderConjugate q := hpq
  letI : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  let e := PiLp.continuousLinearEquiv p ℝ (fun _ : Fin n => ℝ)
  have he : I.ball xstar = e '' Metric.closedBall (e.symm I.x0) (I.α * I.radiusBound xstar) := by
    ext x
    have hx : x ∈ I.ball xstar ↔ e.symm x ∈ Metric.closedBall (e.symm I.x0) (I.α * I.radiusBound xstar) := by
      unfold Input.ball
      simp only [mem_setOf_eq, Metric.mem_closedBall, dist_eq_norm, ← map_sub,
        hgeom, coordinateGeometry]
      rfl
    rw [hx]
    constructor
    · intro h
      exact ⟨e.symm x, h, e.apply_symm_apply x⟩
    · rintro ⟨y, hy, rfl⟩
      simpa only [e.symm_apply_apply] using hy
  rw [he]
  exact (isCompact_closedBall _ _).image e.continuous

theorem coordinate_ball_convex {n : ℕ} {p q : ℝ≥0∞}
    (hpq : p.HolderConjugate q) (hqFinite : q ≠ ⊤)
    (I : Input (Vec n) (Vec n)) (hgeom : I.geom = coordinateGeometry n hpq hqFinite)
    (xstar : Vec n) : Convex ℝ (I.ball xstar) := by
  letI : p.HolderConjugate q := hpq
  letI : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  let e := PiLp.continuousLinearEquiv p ℝ (fun _ : Fin n => ℝ)
  have he : I.ball xstar = e.symm ⁻¹' Metric.closedBall (e.symm I.x0) (I.α * I.radiusBound xstar) := by
    ext x
    unfold Input.ball
    simp only [mem_setOf_eq, mem_preimage, Metric.mem_closedBall, dist_eq_norm, ← map_sub,
      hgeom, coordinateGeometry]
    rfl
  rw [he]
  exact (convex_closedBall _ _).linear_preimage e.symm.toLinearMap

end A2ODA
