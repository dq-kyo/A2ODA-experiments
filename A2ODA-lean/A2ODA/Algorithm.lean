import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import A2ODA.Weights
import A2ODA.Certificates

namespace A2ODA

variable {E D : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup D] [Module ℝ D]

/-- Primal and dual norm laws used by the algorithm and its potential analysis. -/
structure Geometry (E D : Type*) [AddCommGroup E] [Module ℝ E] [AddCommGroup D]
    [Module ℝ D] where
  pNorm : E → ℝ
  qNorm : D → ℝ
  pair : D →ₗ[ℝ] E →ₗ[ℝ] ℝ
  J : D → E
  pNorm_nonneg : ∀ x, 0 ≤ pNorm x
  qNorm_nonneg : ∀ u, 0 ≤ qNorm u
  pNorm_zero : pNorm 0 = 0
  qNorm_zero_iff : ∀ u, qNorm u = 0 ↔ u = 0
  pNorm_add_le : ∀ x y, pNorm (x + y) ≤ pNorm x + pNorm y
  qNorm_add_le : ∀ u v, qNorm (u + v) ≤ qNorm u + qNorm v
  pNorm_smul : ∀ (a : ℝ) x, pNorm (a • x) = |a| * pNorm x
  qNorm_smul : ∀ (a : ℝ) u, qNorm (a • u) = |a| * qNorm u
  abs_pair_le : ∀ u x, |pair u x| ≤ qNorm u * pNorm x
  J_norm : ∀ u, pNorm (J u) = qNorm u
  J_pair : ∀ u, pair u (J u) = qNorm u ^ 2

namespace Geometry

variable (G : Geometry E D)

@[simp] theorem qNorm_zero : G.qNorm 0 = 0 := (G.qNorm_zero_iff 0).2 rfl

@[simp] theorem pNorm_neg (x : E) : G.pNorm (-x) = G.pNorm x := by
  rw [← neg_one_smul ℝ x, G.pNorm_smul]
  norm_num

@[simp] theorem qNorm_neg (u : D) : G.qNorm (-u) = G.qNorm u := by
  rw [← neg_one_smul ℝ u, G.qNorm_smul]
  norm_num

theorem pNorm_sub_comm (x y : E) : G.pNorm (x - y) = G.pNorm (y - x) := by
  rw [← G.pNorm_neg (y - x), neg_sub]

theorem pNorm_sub_le (x y : E) : G.pNorm (x - y) ≤ G.pNorm x + G.pNorm y := by
  simpa only [G.pNorm_neg, sub_eq_add_neg] using G.pNorm_add_le x (-y)

theorem qNorm_sub_le (u v : D) : G.qNorm (u - v) ≤ G.qNorm u + G.qNorm v := by
  simpa only [G.qNorm_neg, sub_eq_add_neg] using G.qNorm_add_le u (-v)

end Geometry

/-- The larger root in the safeguard update. -/
noncomputable def rootScale (ρ χ t : ℝ) : ℝ :=
  (χ + Real.sqrt (χ ^ 2 + 2 * (ρ * t) ^ 2)) / (2 * ρ ^ 2)

theorem rootScale_le_iff {ρ χ t γ : ℝ} (hρ : 0 < ρ) (hγ : 0 < γ) :
    rootScale ρ χ t ≤ γ ↔ χ + t ^ 2 / (2 * γ) ≤ ρ ^ 2 * γ := by
  let d := Real.sqrt (χ ^ 2 + 2 * (ρ * t) ^ 2)
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hd_sq : d ^ 2 = χ ^ 2 + 2 * (ρ * t) ^ 2 := Real.sq_sqrt (by positivity)
  have hρ' : 0 < 2 * ρ ^ 2 := by positivity
  have hγ' : 0 < 2 * γ := by positivity
  let b := (2 * ρ ^ 2) * γ - χ
  have hfactor : b ^ 2 - d ^ 2 = (2 * ρ ^ 2) * ((ρ ^ 2 * γ - χ) * (2 * γ) - t ^ 2) := by
    rw [hd_sq]
    dsimp [b]
    ring
  change (χ + d) / (2 * ρ ^ 2) ≤ γ ↔ _
  rw [div_le_iff₀ hρ']
  constructor
  · intro h
    have hdb : d ≤ b := by dsimp [b]; linarith
    have hsq : d ^ 2 ≤ b ^ 2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hdb) (show 0 ≤ b + d by linarith)]
    have hprod : 0 ≤ (2 * ρ ^ 2) * ((ρ ^ 2 * γ - χ) * (2 * γ) - t ^ 2) := by
      rw [← hfactor]
      linarith
    have hlin : t ^ 2 / (2 * γ) ≤ ρ ^ 2 * γ - χ := by
      apply (div_le_iff₀ hγ').2
      by_contra! hneg
      have hbad := mul_neg_of_pos_of_neg hρ' (sub_neg.mpr hneg)
      linarith
    linarith
  · intro h
    have hlin : t ^ 2 / (2 * γ) ≤ ρ ^ 2 * γ - χ := by linarith
    have hχ : χ ≤ ρ ^ 2 * γ := by
      have ht : 0 ≤ t ^ 2 / (2 * γ) := by positivity
      linarith
    have hb : 0 ≤ b := by
      dsimp [b]
      nlinarith only [hχ, show 0 ≤ ρ ^ 2 * γ by positivity]
    have hsq : d ^ 2 ≤ b ^ 2 := by
      have hprod := mul_nonneg hρ'.le (sub_nonneg.mpr ((div_le_iff₀ hγ').mp hlin))
      rw [← hfactor] at hprod
      linarith
    have hdb : d ≤ b := by
      by_contra! hneg
      nlinarith only [hsq, mul_pos (sub_pos.mpr hneg) (show 0 < d + b by linarith)]
    dsimp [b] at hdb
    linarith

/-- The safeguard ratio constant in the bounded-iterates theorem. -/
noncomputable def radiusConstant (m θ : ℝ) : ℝ :=
  1 + (1 + 1 / θ) * (1 + 1 / m) ^ (m - 1)

structure Input (E D : Type*) [AddCommGroup E] [Module ℝ E] [AddCommGroup D]
    [Module ℝ D] where
  geom : Geometry E D
  f : E → ℝ
  g : E → D
  x0 : E
  m : ℝ
  θ : ℝ
  α : ℝ
  gamma1 : ℝ

structure Input.Valid (I : Input E D) : Prop where
  m_ge : 2 ≤ I.m
  theta_pos : 0 < I.θ
  theta_lt : I.θ < 1
  alpha_gt : Real.sqrt 2 * radiusConstant I.m I.θ < I.α
  gamma1_pos : 0 < I.gamma1
  g0_ne : I.g I.x0 ≠ 0

def Input.Supporting (I : Input E D) : Prop :=
  ∀ x y, I.f x + I.geom.pair (I.g x) (y - x) ≤ I.f y

def Input.Minimizer (I : Input E D) (xstar : E) : Prop := ∀ x, I.f xstar ≤ I.f x

/-- State after iteration `k`; `nextGamma` stores the scale for iteration `k+1`. -/
structure State (E D : Type*) where
  x : E
  y : E
  s : D
  stilde : D
  A : ℝ
  c : ℝ
  rho : ℝ
  nextGamma : ℝ

namespace Input

variable (I : Input E D)

noncomputable def weight (k : ℕ) : ℝ := averagingWeight I.m k

def initial : State E D := ⟨I.x0, I.x0, 0, 0, 0, 0, 0, I.gamma1⟩

noncomputable def step (k : ℕ) (u : State E D) : State E D :=
  let weightK := I.weight k
  let Ak := u.A + weightK
  let skPred := u.s + weightK • I.g u.x
  let yk := I.x0 + (1 / u.nextGamma) • I.geom.J (-skPred)
  let xk := (u.A / Ak) • u.x + (weightK / Ak) • yk
  let ρk := max u.rho (I.geom.pNorm (yk - I.x0) / I.α)
  let sk := u.s + weightK • I.g xk
  let ck := u.c + weightK * (I.f xk + I.geom.pair (I.g xk) (I.x0 - xk))
  let χk := Ak * I.f xk - ck
  ⟨xk, yk, sk, skPred, Ak, ck, ρk,
    max (I.θ * u.nextGamma) (rootScale ρk χk (I.geom.qNorm sk))⟩

noncomputable def state : ℕ → State E D
  | 0 => I.initial
  | k + 1 => I.step (k + 1) (state k)

noncomputable def x (k : ℕ) : E := (I.state k).x
noncomputable def y (k : ℕ) : E := (I.state k).y
noncomputable def s (k : ℕ) : D := (I.state k).s
noncomputable def stilde (k : ℕ) : D := (I.state k).stilde
noncomputable def A (k : ℕ) : ℝ := (I.state k).A
noncomputable def c (k : ℕ) : ℝ := (I.state k).c
noncomputable def rho (k : ℕ) : ℝ := (I.state k).rho
noncomputable def gamma (k : ℕ) : ℝ := (I.state (k - 1)).nextGamma
noncomputable def chi (k : ℕ) : ℝ := I.A k * I.f (I.x k) - I.c k
noncomputable def potential (k : ℕ) : ℝ :=
  I.chi k + I.geom.qNorm (I.s k) ^ 2 / (2 * I.gamma (k + 1))

@[simp] theorem x_zero : I.x 0 = I.x0 := rfl
@[simp] theorem y_zero : I.y 0 = I.x0 := rfl
@[simp] theorem s_zero : I.s 0 = 0 := rfl
@[simp] theorem A_zero : I.A 0 = 0 := rfl
@[simp] theorem c_zero : I.c 0 = 0 := rfl
@[simp] theorem rho_zero : I.rho 0 = 0 := rfl
@[simp] theorem gamma_one : I.gamma 1 = I.gamma1 := rfl

theorem A_succ (k : ℕ) : I.A (k + 1) = I.A k + I.weight (k + 1) := rfl
theorem stilde_succ (k : ℕ) : I.stilde (k + 1) = I.s k + I.weight (k + 1) • I.g (I.x k) := rfl
theorem y_succ (k : ℕ) : I.y (k + 1) =
    I.x0 + (1 / I.gamma (k + 1)) • I.geom.J (-I.stilde (k + 1)) := rfl
theorem x_succ (k : ℕ) : I.x (k + 1) = (I.A k / I.A (k + 1)) • I.x k +
    (I.weight (k + 1) / I.A (k + 1)) • I.y (k + 1) := rfl
theorem rho_succ (k : ℕ) : I.rho (k + 1) = max (I.rho k)
    (I.geom.pNorm (I.y (k + 1) - I.x0) / I.α) := rfl
theorem s_succ (k : ℕ) : I.s (k + 1) = I.s k + I.weight (k + 1) • I.g (I.x (k + 1)) := rfl
theorem c_succ (k : ℕ) : I.c (k + 1) = I.c k + I.weight (k + 1) *
    (I.f (I.x (k + 1)) + I.geom.pair (I.g (I.x (k + 1))) (I.x0 - I.x (k + 1))) := rfl
theorem gamma_succ_succ (k : ℕ) : I.gamma (k + 2) = max (I.θ * I.gamma (k + 1))
    (rootScale (I.rho (k + 1)) (I.chi (k + 1)) (I.geom.qNorm (I.s (k + 1)))) := rfl

theorem A_eq_cumulativeWeight (k : ℕ) : I.A k = cumulativeWeight I.m k := by
  induction k with
  | zero => simp [cumulativeWeight]
  | succ k ih => rw [I.A_succ, cumulativeWeight_succ, ih, weight]

theorem theta_upper (hI : I.Valid) : 1 ≤ 1 / I.θ :=
  (le_div_iff₀ hI.theta_pos).2 (by simpa using hI.theta_lt.le)

theorem radiusConstant_gt_two (hI : I.Valid) : 2 < radiusConstant I.m I.θ := by
  have hm : 0 < I.m := by linarith [hI.m_ge]
  have hθ := hI.theta_pos
  have hw : 1 ≤ (1 + 1 / I.m) ^ (I.m - 1) :=
    Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) (by linarith [hI.m_ge])
  have haux := mul_le_mul_of_nonneg_left hw (show 0 ≤ 1 + 1 / I.θ by positivity)
  unfold radiusConstant
  linarith [I.theta_upper hI]

theorem alpha_pos (hI : I.Valid) : 0 < I.α := by
  have hC : 0 ≤ radiusConstant I.m I.θ := by linarith [I.radiusConstant_gt_two hI]
  exact (mul_nonneg (Real.sqrt_nonneg _) hC).trans_lt hI.alpha_gt

theorem radius_denom_pos (hI : I.Valid) : 0 < I.α ^ 2 - 2 * radiusConstant I.m I.θ ^ 2 := by
  have hC : 0 ≤ radiusConstant I.m I.θ := by linarith [I.radiusConstant_gt_two hI]
  have hsq : (Real.sqrt 2 * radiusConstant I.m I.θ) ^ 2 =
      2 * radiusConstant I.m I.θ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hsum : 0 < I.α + Real.sqrt 2 * radiusConstant I.m I.θ :=
    add_pos_of_pos_of_nonneg (I.alpha_pos hI) (mul_nonneg (Real.sqrt_nonneg _) hC)
  nlinarith only [mul_pos (sub_pos.mpr hI.alpha_gt) hsum, hsq]

theorem weight_pos (hI : I.Valid) {k : ℕ} (hk : 1 ≤ k) : 0 < I.weight k :=
  averagingWeight_pos hI.m_ge hk

@[simp] theorem weight_one : I.weight 1 = 1 := by
  simp [weight, averagingWeight]

@[simp] theorem A_one : I.A 1 = 1 := by rw [show (1 : ℕ) = 0 + 1 from rfl, I.A_succ]; simp

theorem x_one : I.x 1 = I.y 1 := by rw [show (1 : ℕ) = 0 + 1 from rfl, I.x_succ]; simp

theorem y_one : I.y 1 = I.x0 + (1 / I.gamma1) • I.geom.J (-I.g I.x0) := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, I.y_succ, I.stilde_succ]
  simp

theorem A_nonneg (hI : I.Valid) (k : ℕ) : 0 ≤ I.A k := by
  induction k with
  | zero => simp
  | succ k ih => rw [I.A_succ]; exact add_nonneg ih (I.weight_pos hI (by omega)).le

theorem A_pos (hI : I.Valid) (k : ℕ) : 0 < I.A (k + 1) := by
  rw [I.A_succ]
  exact add_pos_of_nonneg_of_pos (I.A_nonneg hI k) (I.weight_pos hI (by omega))

theorem x_displacement (hI : I.Valid) (k : ℕ) : I.x (k + 1) - I.x k =
    (I.weight (k + 1) / I.A (k + 1)) • (I.y (k + 1) - I.x k) := by
  let a := I.A k / I.A (k + 1)
  let b := I.weight (k + 1) / I.A (k + 1)
  have hsum : a + b = 1 := by
    dsimp [a, b]
    rw [← add_div, ← I.A_succ, div_self (I.A_pos hI k).ne']
  calc
    _ = a • I.x k + b • I.y (k + 1) - (a + b) • I.x k := by
      rw [hsum, one_smul, I.x_succ]
    _ = _ := by module

theorem x_step_balance (hI : I.Valid) (k : ℕ) :
    I.A k • (I.x (k + 1) - I.x k) = I.weight (k + 1) • (I.y (k + 1) - I.x (k + 1)) := by
  have hdis := I.x_displacement hI k
  have hscaled : I.A (k + 1) • (I.x (k + 1) - I.x k) =
      I.weight (k + 1) • (I.y (k + 1) - I.x k) := by
    have hcoef : I.A (k + 1) * (I.weight (k + 1) / I.A (k + 1)) = I.weight (k + 1) := by
      field_simp [(I.A_pos hI k).ne'] <;> ring
    rw [hdis, smul_smul, hcoef]
  calc
    _ = I.A (k + 1) • (I.x (k + 1) - I.x k) -
        I.weight (k + 1) • (I.x (k + 1) - I.x k) := by rw [I.A_succ]; module
    _ = I.weight (k + 1) • (I.y (k + 1) - I.x k) -
        I.weight (k + 1) • (I.x (k + 1) - I.x k) := by rw [hscaled]
    _ = _ := by module

theorem gamma_floor (k : ℕ) : I.θ * I.gamma (k + 1) ≤ I.gamma (k + 2) := by
  rw [I.gamma_succ_succ]
  exact le_max_left _ _

theorem gamma_pos (hI : I.Valid) (k : ℕ) : 0 < I.gamma (k + 1) := by
  induction k with
  | zero => simpa using hI.gamma1_pos
  | succ k ih => exact (mul_pos hI.theta_pos ih).trans_le (I.gamma_floor k)

theorem rho_mono : Monotone I.rho := by
  apply monotone_nat_of_le_succ
  intro k
  rw [I.rho_succ]
  exact le_max_left _ _

theorem rho_nonneg (k : ℕ) : 0 ≤ I.rho k := by
  simpa using I.rho_mono (Nat.zero_le k)

theorem y_norm (hI : I.Valid) (k : ℕ) :
    I.geom.pNorm (I.y (k + 1) - I.x0) = I.geom.qNorm (I.stilde (k + 1)) / I.gamma (k + 1) := by
  have hγ := I.gamma_pos hI k
  rw [I.y_succ, add_sub_cancel_left, I.geom.pNorm_smul, I.geom.J_norm, I.geom.qNorm_neg,
    abs_of_nonneg (by positivity : 0 ≤ 1 / I.gamma (k + 1))]
  ring

theorem rho_one (hI : I.Valid) : I.rho 1 = I.geom.qNorm (I.g I.x0) / (I.α * I.gamma1) := by
  have hp := I.alpha_pos hI
  have hg := hI.gamma1_pos
  rw [show (1 : ℕ) = 0 + 1 from rfl, I.rho_succ, I.y_norm hI, I.stilde_succ]
  simp only [Nat.zero_add, I.rho_zero, I.s_zero, I.weight_one, I.x_zero, one_smul, zero_add,
    I.gamma_one, max_eq_right (div_nonneg (div_nonneg (I.geom.qNorm_nonneg _) hg.le) hp.le)]
  rw [div_div, mul_comm I.gamma1 I.α]

theorem rho_pos (hI : I.Valid) (k : ℕ) : 0 < I.rho (k + 1) := by
  have hne : I.geom.qNorm (I.g I.x0) ≠ 0 := fun h => hI.g0_ne ((I.geom.qNorm_zero_iff _).1 h)
  have hp : 0 < I.geom.qNorm (I.g I.x0) := lt_of_le_of_ne (I.geom.qNorm_nonneg _) hne.symm
  have hbase : 0 < I.rho 1 := by
    rw [I.rho_one hI]
    exact div_pos hp (mul_pos (I.alpha_pos hI) hI.gamma1_pos)
  exact hbase.trans_le (I.rho_mono (by omega : 1 ≤ k + 1))

@[simp] theorem potential_zero : I.potential 0 = 0 := by simp [potential, chi]

theorem potential_budget (hI : I.Valid) (k : ℕ) : I.potential k ≤ I.rho k ^ 2 * I.gamma (k + 1) := by
  cases k with
  | zero => simp
  | succ k =>
    unfold potential
    apply (rootScale_le_iff (I.rho_pos hI k) (I.gamma_pos hI (k + 1))).1
    rw [I.gamma_succ_succ]
    exact le_max_right _ _

/-- The accumulated affine model evaluated at a comparison point. -/
theorem affine_lower (hI : I.Valid) (hconv : I.Supporting) (z : E) (k : ℕ) :
    I.c k + I.geom.pair (I.s k) (z - I.x0) ≤ I.A k * I.f z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [I.c_succ, I.s_succ, I.A_succ, map_add, LinearMap.add_apply, map_smul,
      LinearMap.smul_apply, smul_eq_mul]
    have hpair : I.geom.pair (I.g (I.x (k + 1))) (I.x0 - I.x (k + 1)) +
        I.geom.pair (I.g (I.x (k + 1))) (z - I.x0) =
        I.geom.pair (I.g (I.x (k + 1))) (z - I.x (k + 1)) := by
      rw [← map_add]
      congr 1
      abel
    have hlin := mul_le_mul_of_nonneg_left (hconv (I.x (k + 1)) z)
      (I.weight_pos hI (by omega : 1 ≤ k + 1)).le
    rw [← hpair] at hlin
    nlinarith only [ih, hlin]

theorem chi_lower (hI : I.Valid) (hconv : I.Supporting) (z : E) (k : ℕ) :
    I.A k * (I.f (I.x k) - I.f z) + I.geom.pair (I.s k) (z - I.x0) ≤ I.chi k := by
  dsimp [chi]
  nlinarith only [I.affine_lower hI hconv z k]

private noncomputable def envelope (R r : ℝ) : ℝ := R + Real.sqrt (R ^ 2 + 2 * r ^ 2)

private theorem envelope_nonneg {R : ℝ} (hR : 0 ≤ R) (r : ℝ) : 0 ≤ envelope R r :=
  add_nonneg hR (Real.sqrt_nonneg _)

private theorem envelope_mono {R r r' : ℝ} (hr : 0 ≤ r) (hle : r ≤ r') :
    envelope R r ≤ envelope R r' := by
  unfold envelope
  apply add_le_add_left (Real.sqrt_le_sqrt ?_) _
  nlinarith only [mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ r + r' by linarith)]

private theorem scalar_envelope {R r c : ℝ} (hR : 0 ≤ R) (hr : 0 ≤ r) (hc : 0 ≤ c)
    (h : 2 * c * R ≤ (1 - 2 * c ^ 2) * r) : c * envelope R r ≤ r := by
  let d := Real.sqrt (R ^ 2 + 2 * r ^ 2)
  have hd := Real.sq_sqrt (show 0 ≤ R ^ 2 + 2 * r ^ 2 by positivity)
  have hb : 0 ≤ r - c * R := by nlinarith only [h, mul_nonneg (sq_nonneg c) hr, mul_nonneg hc hR]
  have hcd : 0 ≤ c * d := mul_nonneg hc (Real.sqrt_nonneg _)
  have hsq : (c * d) ^ 2 ≤ (r - c * R) ^ 2 := by
    rw [mul_pow, show d ^ 2 = R ^ 2 + 2 * r ^ 2 from hd]
    nlinarith only [mul_le_mul_of_nonneg_right h hr]
  have hle : c * d ≤ r - c * R := by
    by_contra! hbad
    nlinarith only [hsq, mul_pos (sub_pos.mpr hbad) (show 0 < c * d + (r - c * R) by linarith)]
  change c * (R + d) ≤ r
  nlinarith only [hle]

noncomputable def distance (xstar : E) : ℝ := I.geom.pNorm (I.x0 - xstar)

theorem pair_distance_lower (u : D) (xstar : E) :
    -(I.geom.qNorm u * I.distance xstar) ≤ I.geom.pair u (xstar - I.x0) := by
  have hp := (abs_le.mp (I.geom.abs_pair_le u (xstar - I.x0))).1
  rw [I.geom.pNorm_sub_comm xstar I.x0] at hp
  exact hp

private theorem scaled_gradient_bound (hI : I.Valid) (hconv : I.Supporting)
    {xstar : E} (hmin : I.Minimizer xstar) (k : ℕ) :
    I.geom.qNorm (I.s k) / I.gamma (k + 1) ≤ envelope (I.distance xstar) (I.rho k) := by
  let R := I.distance xstar
  let γ := I.gamma (k + 1)
  let ρ := I.rho k
  let n := I.geom.qNorm (I.s k)
  let t := n / γ
  have hγ : 0 < γ := I.gamma_pos hI k
  have hpair : -n * R ≤ I.geom.pair (I.s k) (xstar - I.x0) := by
    simpa only [neg_mul] using I.pair_distance_lower (I.s k) xstar
  have hgap := mul_nonneg (I.A_nonneg hI k) (sub_nonneg.mpr (hmin (I.x k)))
  have hχ : -n * R ≤ I.chi k := by
    linarith only [hgap, hpair, I.chi_lower hI hconv xstar k]
  have hbudget : I.chi k + n ^ 2 / (2 * γ) ≤ ρ ^ 2 * γ := I.potential_budget hI k
  have hn : n = t * γ := by dsimp [t]; field_simp [hγ.ne']
  have hquad : n ^ 2 / (2 * γ) = t ^ 2 * γ / 2 := by rw [hn]; field_simp [hγ.ne'] <;> ring
  have hlin : -t * γ * R + (t ^ 2 * γ / 2) ≤ ρ ^ 2 * γ := by
    nlinarith only [hbudget, hχ, hquad, congrArg (fun u : ℝ => -u * R) hn]
  have hscaled : t ^ 2 / 2 - R * t ≤ ρ ^ 2 := by
    apply (mul_le_mul_right hγ).mp
    nlinarith only [hlin]
  let d := Real.sqrt (R ^ 2 + 2 * ρ ^ 2)
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hd_sq : d ^ 2 = R ^ 2 + 2 * ρ ^ 2 := Real.sq_sqrt (by positivity)
  change t ≤ R + d
  by_contra! hbad
  nlinarith only [hscaled, hd_sq, mul_pos (show 0 < t - R - d by linarith)
    (show 0 < t - R + d by linarith)]

noncomputable def radiusBound (xstar : E) : ℝ :=
  max (I.geom.qNorm (I.g I.x0) / (I.α * I.gamma1))
    (2 * I.α * radiusConstant I.m I.θ * I.distance xstar /
      (I.α ^ 2 - 2 * radiusConstant I.m I.θ ^ 2))

def ball (xstar : E) : Set E := {z | I.geom.pNorm (z - I.x0) ≤ I.α * I.radiusBound xstar}

theorem y_radius (hI : I.Valid) (k : ℕ) : I.geom.pNorm (I.y k - I.x0) ≤ I.α * I.rho k := by
  cases k with
  | zero => simp [I.geom.pNorm_zero]
  | succ k =>
    rw [mul_comm]
    apply (div_le_iff₀ (I.alpha_pos hI)).1
    rw [I.rho_succ]
    exact le_max_right _ _

theorem x_radius (hI : I.Valid) (k : ℕ) : I.geom.pNorm (I.x k - I.x0) ≤ I.α * I.rho k := by
  induction k with
  | zero => simp [I.geom.pNorm_zero]
  | succ k ih =>
    let a := I.A k / I.A (k + 1)
    let b := I.weight (k + 1) / I.A (k + 1)
    have hsum : a + b = 1 := by
      dsimp [a, b]
      rw [← add_div, ← I.A_succ, div_self (I.A_pos hI k).ne']
    have ha : 0 ≤ a := div_nonneg (I.A_nonneg hI k) (I.A_pos hI k).le
    have hb : 0 ≤ b := div_nonneg (I.weight_pos hI (by omega)).le (I.A_pos hI k).le
    have hdecomp : I.x (k + 1) - I.x0 = a • (I.x k - I.x0) + b • (I.y (k + 1) - I.x0) := by
      calc
        _ = a • I.x k + b • I.y (k + 1) - (a + b) • I.x0 := by
          rw [hsum, one_smul, I.x_succ]
        _ = _ := by module
    rw [hdecomp]
    calc
      _ ≤ a * I.geom.pNorm (I.x k - I.x0) + b * I.geom.pNorm (I.y (k + 1) - I.x0) := by
        simpa only [I.geom.pNorm_smul, abs_of_nonneg ha, abs_of_nonneg hb] using
          I.geom.pNorm_add_le (a • (I.x k - I.x0)) (b • (I.y (k + 1) - I.x0))
      _ ≤ a * (I.α * I.rho (k + 1)) + b * (I.α * I.rho (k + 1)) := by
        exact add_le_add (mul_le_mul_of_nonneg_left
          (ih.trans (mul_le_mul_of_nonneg_left (I.rho_mono (by omega)) (I.alpha_pos hI).le)) ha)
          (mul_le_mul_of_nonneg_left (I.y_radius hI (k + 1)) hb)
      _ = I.α * I.rho (k + 1) := by rw [← add_mul, hsum, one_mul]

private theorem y_envelope (hI : I.Valid) (hconv : I.Supporting)
    {xstar : E} (hmin : I.Minimizer xstar) (k : ℕ) :
    I.geom.pNorm (I.y (k + 2) - I.x0) ≤ radiusConstant I.m I.θ *
      envelope (I.distance xstar) (I.rho (k + 1)) := by
  let R := I.distance xstar
  let b := I.weight (k + 2) / I.weight (k + 1)
  let w := (1 + 1 / I.m) ^ (I.m - 1)
  let C := radiusConstant I.m I.θ
  let B := envelope R (I.rho (k + 1))
  have hγ := I.gamma_pos hI (k + 1)
  have hγ' := I.gamma_pos hI k
  have hθ := hI.theta_pos
  have hWeight := I.weight_pos hI (by omega : 1 ≤ k + 1)
  have hb : 0 ≤ b := div_nonneg (I.weight_pos hI (by omega : 1 ≤ k + 2)).le hWeight.le
  have hm : 0 < I.m := by linarith [hI.m_ge]
  have hw : 0 ≤ w := Real.rpow_nonneg (by positivity) _
  have hB : 0 ≤ B := envelope_nonneg (I.geom.pNorm_nonneg _) _
  have heq : b * I.weight (k + 1) = I.weight (k + 2) := div_mul_cancel₀ _ hWeight.ne'
  have hpred : I.stilde (k + 2) = (1 + b) • I.s (k + 1) - b • I.s k := by
    rw [I.stilde_succ (k + 1), ← heq, mul_smul, I.s_succ k]
    module
  have hnorm : I.geom.qNorm (I.stilde (k + 2)) ≤
      (1 + b) * I.geom.qNorm (I.s (k + 1)) + b * I.geom.qNorm (I.s k) := by
    rw [hpred]
    simpa only [I.geom.qNorm_smul, abs_of_nonneg hb, abs_of_nonneg (by linarith : 0 ≤ 1 + b)] using
      I.geom.qNorm_sub_le ((1 + b) • I.s (k + 1)) (b • I.s k)
  have hs : I.geom.qNorm (I.s (k + 1)) / I.gamma (k + 2) ≤ B :=
    I.scaled_gradient_bound hI hconv hmin (k + 1)
  have hprev : I.geom.qNorm (I.s k) / I.gamma (k + 2) ≤
      (I.geom.qNorm (I.s k) / I.gamma (k + 1)) / I.θ := by
    calc
      _ ≤ I.geom.qNorm (I.s k) / (I.θ * I.gamma (k + 1)) :=
        div_le_div_of_nonneg_left (I.geom.qNorm_nonneg _) (mul_pos hI.theta_pos hγ') (I.gamma_floor k)
      _ = _ := by rw [div_div, mul_comm I.θ (I.gamma (k + 1))]
  have hbound : I.geom.pNorm (I.y (k + 2) - I.x0) ≤
      (1 + b) * B + b * (I.geom.qNorm (I.s k) / I.gamma (k + 2)) := by
    rw [I.y_norm hI (k + 1)]
    calc
      _ ≤ ((1 + b) * I.geom.qNorm (I.s (k + 1)) + b * I.geom.qNorm (I.s k)) /
          I.gamma (k + 2) := div_le_div_of_nonneg_right hnorm hγ.le
      _ = (1 + b) * (I.geom.qNorm (I.s (k + 1)) / I.gamma (k + 2)) +
          b * (I.geom.qNorm (I.s k) / I.gamma (k + 2)) := by ring
      _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left hs (by linarith)) _
  cases k with
  | zero =>
    have hb' : b ≤ 2 * w := by
      change I.weight 2 / I.weight 1 ≤ 2 * w
      rw [I.weight_one, div_one]
      exact averagingWeight_two_le hI.m_ge
    have hC : 1 + b ≤ C := by
      dsimp [C, radiusConstant]
      nlinarith only [hb', mul_le_mul_of_nonneg_right (I.theta_upper hI) hw]
    calc
      _ ≤ (1 + b) * B := by simpa using hbound
      _ ≤ C * B := mul_le_mul_of_nonneg_right hC hB
  | succ k =>
    have hb' : b ≤ w := averagingWeight_ratio_ge_three hI.m_ge (by omega : 3 ≤ k + 1 + 2)
    have hsb : I.geom.qNorm (I.s (k + 1)) / I.gamma (k + 1 + 2) ≤ B / I.θ :=
      hprev.trans (div_le_div_of_nonneg_right ((I.scaled_gradient_bound hI hconv hmin (k + 1)).trans
        (envelope_mono (I.rho_nonneg _) (I.rho_mono (by omega)))) hI.theta_pos.le)
    calc
      _ ≤ (1 + b) * B + b * (I.geom.qNorm (I.s (k + 1)) / I.gamma (k + 1 + 2)) := hbound
      _ ≤ (1 + b) * B + b * (B / I.θ) := add_le_add_left (mul_le_mul_of_nonneg_left hsb hb) _
      _ = (1 + (1 + 1 / I.θ) * b) * B := by ring
      _ ≤ C * B := by
        apply mul_le_mul_of_nonneg_right _ hB
        exact add_le_add_left (mul_le_mul_of_nonneg_left hb' (by positivity : 0 ≤ 1 + 1 / I.θ)) 1

theorem rho_le_radiusBound (hI : I.Valid) (hconv : I.Supporting)
    {xstar : E} (hmin : I.Minimizer xstar) (k : ℕ) : I.rho k ≤ I.radiusBound xstar := by
  let R := I.distance xstar
  let C := radiusConstant I.m I.θ
  let r := I.radiusBound xstar
  let c := C / I.α
  have hα := I.alpha_pos hI
  have hC : 0 ≤ C := (by norm_num : (0 : ℝ) ≤ 2).trans (I.radiusConstant_gt_two hI).le
  have hR : 0 ≤ R := I.geom.pNorm_nonneg _
  have hbase : I.rho 1 ≤ r := by rw [I.rho_one hI]; exact le_max_left _ _
  have hr : 0 ≤ r := (I.rho_nonneg 1).trans hbase
  have hp := I.radius_denom_pos hI
  have hle : 2 * I.α * C * R ≤ (I.α ^ 2 - 2 * C ^ 2) * r := by
    rw [mul_comm (I.α ^ 2 - 2 * C ^ 2)]
    exact (div_le_iff₀ hp).mp (le_max_right _ _)
  have hlinear : 2 * c * R ≤ (1 - 2 * c ^ 2) * r := by
    apply (mul_le_mul_right (show 0 < I.α ^ 2 by positivity)).mp
    have hl : (2 * c * R) * I.α ^ 2 = 2 * I.α * C * R := by
      dsimp [c]
      field_simp [hα.ne']
      <;> ring
    have hr' : ((1 - 2 * c ^ 2) * r) * I.α ^ 2 = (I.α ^ 2 - 2 * C ^ 2) * r := by
      dsimp [c]
      field_simp [hα.ne']
      <;> ring
    rwa [hl, hr']
  have hfixed : C * envelope R r ≤ r * I.α := by
    apply (div_le_iff₀ hα).mp
    calc
      _ = c * envelope R r := by dsimp [c]; ring
      _ ≤ _ := scalar_envelope hR hr (div_nonneg hC hα.le) hlinear
  have hsucc (k : ℕ) (ih : I.rho (k + 1) ≤ r) : I.rho (k + 2) ≤ r := by
    rw [I.rho_succ (k + 1)]
    apply max_le ih
    apply (div_le_iff₀ hα).2
    exact (I.y_envelope hI hconv hmin k).trans
      ((mul_le_mul_of_nonneg_left (envelope_mono (I.rho_nonneg _) ih) hC).trans hfixed)
  cases k with
  | zero => simpa using hr
  | succ k =>
    induction k with
    | zero => exact hbase
    | succ k ih => exact hsucc k ih

theorem four_distance_le_radius (hI : I.Valid) (xstar : E) :
    4 * I.distance xstar ≤ I.α * I.radiusBound xstar := by
  let R := I.distance xstar
  let C := radiusConstant I.m I.θ
  let S := I.α ^ 2 - 2 * C ^ 2
  have hα := I.alpha_pos hI
  have hC : 2 < C := I.radiusConstant_gt_two hI
  have hC0 : 0 ≤ C := (by norm_num : (0 : ℝ) ≤ 2).trans hC.le
  have hR : 0 ≤ R := I.geom.pNorm_nonneg _
  have hS : 0 < S := I.radius_denom_pos hI
  have hcurve : 2 * C * R ≤ I.α * (2 * I.α * C * R / S) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hS).2
    dsimp [S]
    nlinarith only [mul_nonneg (show 0 ≤ 2 * C * R by positivity) (show 0 ≤ 2 * C ^ 2 by positivity)]
  exact (show 4 * R ≤ 2 * C * R by nlinarith only [mul_le_mul_of_nonneg_right hC.le hR]).trans
    (hcurve.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hα.le))

structure Bounded (xstar : E) : Prop where
  rho_pos : ∀ k, 0 < I.rho (k + 1)
  rho_le : ∀ k, I.rho k ≤ I.radiusBound xstar
  potential_le : ∀ k, I.potential k ≤ I.rho k ^ 2 * I.gamma (k + 1)
  x_radius : ∀ k, I.geom.pNorm (I.x k - I.x0) ≤ I.α * I.rho k
  y_radius : ∀ k, I.geom.pNorm (I.y k - I.x0) ≤ I.α * I.rho k
  x_mem : ∀ k, I.x k ∈ I.ball xstar
  y_mem : ∀ k, I.y k ∈ I.ball xstar
  star_mem : xstar ∈ I.ball xstar

/-- Boundedness and the Lyapunov-potential certificate from Algorithm 1. -/
theorem boundedIterates (hI : I.Valid) (hconv : I.Supporting)
    {xstar : E} (hmin : I.Minimizer xstar) : I.Bounded xstar where
  rho_pos := I.rho_pos hI
  rho_le := I.rho_le_radiusBound hI hconv hmin
  potential_le := I.potential_budget hI
  x_radius := I.x_radius hI
  y_radius := I.y_radius hI
  x_mem k := (I.x_radius hI k).trans (mul_le_mul_of_nonneg_left
    (I.rho_le_radiusBound hI hconv hmin k) (I.alpha_pos hI).le)
  y_mem k := (I.y_radius hI k).trans (mul_le_mul_of_nonneg_left
    (I.rho_le_radiusBound hI hconv hmin k) (I.alpha_pos hI).le)
  star_mem := by
    change I.geom.pNorm (xstar - I.x0) ≤ I.α * I.radiusBound xstar
    rw [I.geom.pNorm_sub_comm xstar I.x0]
    have hR : 0 ≤ I.distance xstar := I.geom.pNorm_nonneg _
    exact (show I.distance xstar ≤ 4 * I.distance xstar by
      linarith).trans (I.four_distance_le_radius hI xstar)

/-- Objective-gap bound at horizon `k + 1` from an upper bound on the next scale. -/
theorem finite_gap (hI : I.Valid) (hconv : I.Supporting) {xstar : E}
    (hmin : I.Minimizer xstar) (k : ℕ) {G : ℝ} (hscale : I.gamma (k + 2) ≤ G) :
    I.f (I.x (k + 1)) - I.f xstar ≤
    (I.distance xstar ^ 2 / 2 + I.radiusBound xstar ^ 2) * G / I.A (k + 1) := by
  refine finite_gap_of_certificate (χ := I.chi (k + 1)) (s := I.geom.qNorm (I.s (k + 1)))
    (I.A_pos hI k) (I.gamma_pos hI (k + 1)) (I.rho_nonneg (k + 1))
    (I.rho_le_radiusBound hI hconv hmin (k + 1)) hscale ?_ (I.potential_budget hI (k + 1))
  linarith only [I.chi_lower hI hconv xstar (k + 1), I.pair_distance_lower (I.s (k + 1)) xstar]

end Input

end A2ODA
