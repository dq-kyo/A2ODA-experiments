import A2ODA.Algorithm
import A2ODA.Geometry

/-!
# A²ODA in finite-dimensional p-norm geometry

The norm and the duality map used by the recursive algorithm are the
coordinate definitions of the paper, including the endpoint `p = ∞`.
-/

open scoped ENNReal

namespace A2ODA

noncomputable def coordinateGeometry (n : ℕ) {p q : ℝ≥0∞}
    (hpq : p.HolderConjugate q) (hqFinite : q ≠ ⊤) : Geometry (Vec n) (Vec n) := by
  letI : p.HolderConjugate q := hpq
  have hp : 1 ≤ p := ENNReal.HolderConjugate.one_le p q
  have hq : 1 ≤ q := ENNReal.HolderConjugate.one_le q p
  exact {
    pNorm := lpnorm p
    qNorm := lpnorm q
    pair := pairingLinear
    J := dualMap q
    pNorm_nonneg := lpnorm_nonneg hp
    qNorm_nonneg := lpnorm_nonneg hq
    pNorm_zero := lpnorm_zero hp
    qNorm_zero_iff := lpnorm_eq_zero_iff hq
    pNorm_add_le := lpnorm_add_le hp
    qNorm_add_le := lpnorm_add_le hq
    pNorm_smul := lpnorm_smul hp
    qNorm_smul := lpnorm_smul hq
    abs_pair_le := fun u x => by
      rw [pairingLinear_apply, pairing_comm u x, mul_comm]
      exact abs_pairing_le_lpnorm hpq x u
    J_norm := dualMap_norm hpq hqFinite
    J_pair := fun u => by
      rw [pairingLinear_apply, pairing_comm u]
      exact dualMap_pairing hq hqFinite u
  }

end A2ODA
