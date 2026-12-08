/-
R291 — THE R290 POLYNOMIAL-VALUE UNIQUENESS SEAM (the atoms are unmixable)

YangMills/DualBook/AtomIndep.lean — namespace AtomIndep — baseline 82b7253 (R290, 106/106)
— +1 import to FullComposite expecting 107/107.

THE STONE. R290's own receipt names this seam as the optional converse rung, and
Gemini's green handoff lists it third of three: linear independence over ℤ of the
97 atoms

    atom w (p, q) := (q + p) ^ (96 - w) * (q - p) ^ w,   w = 0, ..., 96,

so that polynomial VALUES alone — a table agreement at every integer pair
(p, q) — uniquely determine the table coefficients, with no character
hypothesis. Zero new data teeth. One idea, carried to its most irreducible form:

THE DIAGONAL. Specialize p := 1 - u, q := u + 1. Then q + p = 2 and
q - p = 2 * u, so atom w collapses along the whole diagonal to

    atom w (1 - u, u + 1) = 2 ^ (96 - w) * (2 * u) ^ w = 2 ^ 96 * u ^ w.

A coefficient table d whose weighted atom sum vanishes at EVERY (p, q) vanishes
in particular at every diagonal point, so the polynomial

    P(u) := ∑ w' ∈ range 97, monomial w' (d w' * 2 ^ 96)

evaluates to zero at every integer u. ℤ is an infinite domain, so P is the zero
polynomial (`Polynomial.funext`). Its coefficient at each w < 97 is d w * 2 ^ 96
(`coeff_diag`), and 2 ^ 96 ≠ 0 in ℤ, so d w = 0: the atoms are linearly
independent — each one so pointed in its own direction that no blend of its
sisters can stand in for it.

COROLLARIES. `r291_table_unique`: two tables agreeing at every (p, q) agree
coefficientwise. `r291_class_tables_unique`: the same, per corner class, so the
class tables of the dual book are pinned by their polynomial values alone.

HOUSE RULES. 0 errors, 0 warnings, 0 sorry, standard axioms
[propext, Classical.choice, Quot.sound] only. No decide, no data: every proof is
first principles (ring identities, one Finset regrouping, polynomial extension
over an infinite domain). Import Mathlib only — this module leans on nothing
else in the project.
-/

import Mathlib

namespace AtomIndep

/-! ## Section A — the diagonal collapse -/

/-- The diagonal specialization `p := 1 - u, q := u + 1` collapses atom `w` to
`2 ^ 96 * u ^ w`: the diagonal touches every atom's two faces at once, and both
turn out to be powers of 2 and u alone. -/
theorem atom_diag (w : ℕ) (hw : w ≤ 96) (u : ℤ) :
    ((u + 1) + (1 - u)) ^ (96 - w) * ((u + 1) - (1 - u)) ^ w
      = (2 ^ 96 : ℤ) * u ^ w := by
  have e1 : ((u + 1) + (1 - u)) = 2 := by ring
  have e2 : ((u + 1) - (1 - u)) = 2 * u := by ring
  rw [e1, e2, mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hw]

/-- Re-armor: inside `range 97` the weight bound comes as `w < 97`. -/
theorem hw96 {w : ℕ} (hw : w < 97) : w ≤ 96 := Nat.lt_succ_iff.mp hw

/-! ## Section B — the diagonal polynomial -/

/-- Evaluating the monomial-sum carried by `f` at `u` gives the honest power
sum: each monomial evaluates to coefficient times power. -/
theorem eval_diag_sum (f : ℕ → ℤ) (u : ℤ) :
    (∑ w ∈ Finset.range 97, Polynomial.monomial w (f w)).eval u
      = ∑ w ∈ Finset.range 97, f w * u ^ w := by
  have h := map_sum (Polynomial.evalRingHom u) (fun w => Polynomial.monomial w (f w)) (Finset.range 97)
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_monomial] at h
  exact h

/-- The diagonal polynomial's coefficient at `w` is `d w * K`. Parameterized
over `K` so the rewrite never meets a beta-redex: the sum is spelled with
`d w' * K` at every index, matching the theorem's own statement shape. -/
theorem coeff_diag (d : ℕ → ℤ) (K : ℤ) (w : ℕ) (hw : w < 97) :
    (∑ w' ∈ Finset.range 97, Polynomial.monomial w' (d w' * K)).coeff w
      = d w * K := by
  have hsum : (∑ w' ∈ Finset.range 97, Polynomial.monomial w' (d w' * K)).coeff w
      = ∑ w' ∈ Finset.range 97, (Polynomial.monomial w' (d w' * K)).coeff w := by
    simp
  rw [hsum,
    Finset.sum_eq_single_of_mem w (Finset.mem_range.mpr hw)
      (fun w' _ hne => by simp [Polynomial.coeff_monomial, hne])]
  simp [Polynomial.coeff_monomial]

/-! ## Section C — the atoms are unmixable -/

/-- R291 MAIN: linear independence over ℤ of the 97 atoms
`(q + p) ^ (96 - w) * (q - p) ^ w`. Any coefficient table whose weighted atom
sum vanishes at every integer pair `(p, q)` is the zero table: along the
diagonal the sum is a polynomial in `u` vanishing on all of ℤ, hence zero, and
its coefficients are `d w * 2 ^ 96`. -/
theorem r291_atoms_indep (d : ℕ → ℤ)
    (h : ∀ p q : ℤ, ∑ w ∈ Finset.range 97,
      d w * ((q + p) ^ (96 - w) * (q - p) ^ w) = 0) :
    ∀ w, w < 97 → d w = 0 := by
  intro w hw
  -- The diagonal polynomial vanishes at every integer u.
  have hEval : ∀ u : ℤ,
      (∑ w' ∈ Finset.range 97, Polynomial.monomial w' (d w' * (2 ^ 96 : ℤ))).eval u
        = 0 := by
    intro u
    have h1 : ∑ w' ∈ Finset.range 97, d w' * ((2 ^ 96 : ℤ) * u ^ w') = 0 := by
      rw [← h (1 - u) (u + 1)]
      exact Finset.sum_congr rfl fun w' hw' =>
        by rw [atom_diag w' (hw96 (Finset.mem_range.mp hw')) u]
    rw [eval_diag_sum]
    show ∑ w' ∈ Finset.range 97, (d w' * (2 ^ 96 : ℤ)) * u ^ w' = 0
    rw [Finset.sum_congr rfl fun w' _ => mul_assoc (d w') (2 ^ 96 : ℤ) (u ^ w')]
    exact h1
  -- ℤ is infinite, so a polynomial vanishing on all of ℤ is zero.
  have hP : (∑ w' ∈ Finset.range 97, Polynomial.monomial w' (d w' * (2 ^ 96 : ℤ)))
      = 0 := by
    apply Polynomial.funext
    intro u
    rw [hEval u, Polynomial.eval_zero]
  -- Coefficient extraction: d w * 2 ^ 96 = 0, and 2 ^ 96 never vanishes in ℤ.
  have hc : (0 : ℤ) = d w * (2 ^ 96 : ℤ) := by
    have h2 := coeff_diag d (2 ^ 96 : ℤ) w hw
    rw [hP, Polynomial.coeff_zero] at h2
    exact h2
  rcases mul_eq_zero.mp hc.symm with h3 | h4
  · exact h3
  · exact absurd h4 (pow_ne_zero 96 two_ne_zero)

/-! ## Section D — uniqueness corollaries -/

/-- Table uniqueness: two tables whose weighted atom sums agree at every
integer pair `(p, q)` agree coefficientwise — polynomial values alone pin the
table, no character hypothesis. -/
theorem r291_table_unique (z z' : ℕ → ℤ)
    (h : ∀ p q : ℤ, ∑ w ∈ Finset.range 97,
      z w * ((q + p) ^ (96 - w) * (q - p) ^ w)
        = ∑ w ∈ Finset.range 97, z' w * ((q + p) ^ (96 - w) * (q - p) ^ w)) :
    ∀ w, w < 97 → z w = z' w := by
  intro w hw
  have hd : ∀ p q : ℤ, ∑ w ∈ Finset.range 97,
      (z w - z' w) * ((q + p) ^ (96 - w) * (q - p) ^ w) = 0 := by
    intro p q
    rw [Finset.sum_congr rfl
        (fun w _ => sub_mul (z w) (z' w) ((q + p) ^ (96 - w) * (q - p) ^ w)),
      Finset.sum_sub_distrib, h p q, sub_self]
  have h0 : z w - z' w = 0 :=
    r291_atoms_indep (fun w => z w - z' w) hd w hw
  exact sub_eq_zero.mp h0

/-- Class-table uniqueness: the same law per corner class of the dual book —
the 64 class tables are pinned by their polynomial values alone. -/
theorem r291_class_tables_unique (z z' : (Fin 6 → ZMod 2) → ℕ → ℤ)
    (h : ∀ p q : ℤ, ∀ c : Fin 6 → ZMod 2, ∑ w ∈ Finset.range 97,
      z c w * ((q + p) ^ (96 - w) * (q - p) ^ w)
        = ∑ w ∈ Finset.range 97, z' c w * ((q + p) ^ (96 - w) * (q - p) ^ w)) :
    ∀ c w, w < 97 → z c w = z' c w := by
  intro c w hw
  exact r291_table_unique (z c) (z' c) (fun p q => h p q c) w hw

/-! ## The notary -/

#print axioms atom_diag
#print axioms hw96
#print axioms eval_diag_sum
#print axioms coeff_diag
#print axioms r291_atoms_indep
#print axioms r291_table_unique
#print axioms r291_class_tables_unique

end AtomIndep
