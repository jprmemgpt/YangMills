/-
  YangMills/HomologyFloor.lean
  Bucket B — Dual-Book Spec (v1.2), Rung 2: Homology Floor
  Lean-readiness tier: [EXACT-FINITE-ALGEBRA - Lean-ready]

  Provenance:
    Derived from the R69 dual-side Z_2 scaffold book (Bucket B handoff spec).
    Extends the jprmemgpt/YangMills formalization chain.

  Scope Notice:
    This module certifies the exact finite geometric-series identity, bounds,
    and monotonicity of the homology floor (1 - x^(L^2)) / (1 + x^(L^2))
    for 0 ≤ x < 1 and L ≥ 1, including the L ∈ {2, 3, 4} witnesses.
    It makes no claim regarding physical 4D continuum Yang-Mills theory.
-/

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

namespace YangMills.DualBook

/-- The homology floor ratio `(1 - x^(L^2)) / (1 + x^(L^2))`. -/
noncomputable def homologyFloor (x : ℝ) (L : ℕ) : ℝ :=
  (1 - x ^ (L ^ 2)) / (1 + x ^ (L ^ 2))

/-- Finite geometric-series factorization of the numerator `1 - x^(L^2)`. -/
theorem homologyFloor_num_geom_sum (x : ℝ) (L : ℕ) :
    1 - x ^ (L ^ 2) = (1 - x) * ∑ k ∈ Finset.range (L ^ 2), x ^ k := by
  have h := geom_sum_mul x (L ^ 2)
  linarith

/-- Exact defect-fraction decomposition: `h(x, L) = 1 - 2 * x^(L^2) / (1 + x^(L^2))`. -/
theorem homologyFloor_eq_one_sub (x : ℝ) (L : ℕ) (hden : 1 + x ^ (L ^ 2) ≠ 0) :
    homologyFloor x L = 1 - (2 * x ^ (L ^ 2)) / (1 + x ^ (L ^ 2)) := by
  unfold homologyFloor
  field_simp [hden]
  ring

/-- Strict positivity and unit upper bound for `0 ≤ x < 1` and `L ≥ 1`. -/
theorem homologyFloor_bounds (x : ℝ) (L : ℕ) (hx0 : 0 ≤ x) (hx1 : x < 1) (hL : 1 ≤ L) :
    0 < homologyFloor x L ∧ homologyFloor x L ≤ 1 := by
  have hL2 : 1 ≤ L ^ 2 := by nlinarith
  have hpow_nonneg : 0 ≤ x ^ (L ^ 2) := pow_nonneg hx0 (L ^ 2)
  have hpow_lt_one : x ^ (L ^ 2) < 1 := pow_lt_one₀ hx0 hx1 (by omega)
  have hden_pos : 0 < 1 + x ^ (L ^ 2) := by linarith
  unfold homologyFloor
  constructor
  · exact div_pos (by linarith) hden_pos
  · rw [div_le_one hden_pos]
    linarith

/-- Monotonicity in `L`: for `0 ≤ x < 1` and `L₁ ≤ L₂`, `h(x, L₁) ≤ h(x, L₂)`. -/
theorem homologyFloor_mono (x : ℝ) {L₁ L₂ : ℕ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hL : L₁ ≤ L₂) :
    homologyFloor x L₁ ≤ homologyFloor x L₂ := by
  have hsq : L₁ ^ 2 ≤ L₂ ^ 2 := Nat.pow_le_pow_left hL 2
  have hpow : x ^ (L₂ ^ 2) ≤ x ^ (L₁ ^ 2) := pow_le_pow_of_le_one hx0 hx1 hsq
  have hden1 : 0 < 1 + x ^ (L₁ ^ 2) := by linarith [pow_nonneg hx0 (L₁ ^ 2)]
  have hden2 : 0 < 1 + x ^ (L₂ ^ 2) := by linarith [pow_nonneg hx0 (L₂ ^ 2)]
  unfold homologyFloor
  rw [div_le_div_iff₀ hden1 hden2]
  nlinarith

/-- Exact witness forms for `L ∈ {2, 3, 4}` (`L^2 ∈ {4, 9, 16}`). -/
theorem homologyFloor_L2 (x : ℝ) : homologyFloor x 2 = (1 - x ^ 4) / (1 + x ^ 4) := by
  unfold homologyFloor; norm_num

theorem homologyFloor_L3 (x : ℝ) : homologyFloor x 3 = (1 - x ^ 9) / (1 + x ^ 9) := by
  unfold homologyFloor; norm_num

theorem homologyFloor_L4 (x : ℝ) : homologyFloor x 4 = (1 - x ^ 16) / (1 + x ^ 16) := by
  unfold homologyFloor; norm_num

#print axioms homologyFloor_num_geom_sum
#print axioms homologyFloor_eq_one_sub
#print axioms homologyFloor_bounds
#print axioms homologyFloor_mono

end YangMills.DualBook
