/-
  R326 — THE UNITARY ORBIT BOUND.
  The weight caveat of R325 is closed: for unitary links (each `U x μ * (U x μ).conjTranspose = 1`
  and each supplied inverse link unitary too) every plaquette is unitary, the orbit
  bound `Re (trace P) ≤ N` holds entrywise and in aggregate, and the nonabelian
  Wilson action is nonnegative for `β ≥ 0`. The SU(N) corner is carded:
  determinant-one unitaries inherit the bound unchanged.

  Standing caveats (next stones): OS reflection positivity / the transfer matrix
  and the infinite-volume limit are NOT claimed here.
-/

import YangMills.DualBook.NonabelianWilson

noncomputable section
namespace UnitaryOrbit
open NonabelianWilson

/-! ### The monoid telescope (the R325 copy) -/

/-- Monoid telescope step: a canceling pair annihilates in place. -/
private theorem cancel_pair {M : Type} [Monoid M] {a b c : M} (h : b * c = 1) :
    a * b * c = a := by
  rw [mul_assoc, h, mul_one]

/-! ### The adjoint of a product (private bridge) -/

/-- The adjoint of a product reverses. -/
private theorem ct_mul {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    (A * B).conjTranspose = B.conjTranspose * A.conjTranspose :=
  Matrix.conjTranspose_mul A B

/-! ### The per-entry orbit bound -/

/-- A unitary matrix has every diagonal entry at most 1 in norm: the row is a
    unit vector and the diagonal entry is one summand of it. -/
theorem r326_diag_abs_le_one {N : ℕ} (P : Matrix (Fin N) (Fin N) ℂ)
    (hP : P * P.conjTranspose = 1) (i : Fin N) : ‖P i i‖ ≤ 1 := by
  have h1 : (P * P.conjTranspose) i i = 1 := by rw [hP]; simp
  rw [Matrix.mul_apply] at h1
  have hre : ∀ z : ℂ, (z * star z).re = ‖z‖ ^ 2 := by
    intro z
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
  have h2 : (∑ j : Fin N, (P i j * star (P i j)).re) = 1 := by
    have hsum := congrArg Complex.re h1
    simpa [Matrix.conjTranspose_apply, Complex.re_sum] using hsum
  have hle : (P i i * star (P i i)).re ≤ 1 := by
    have hnn : ∀ j ∈ (Finset.univ : Finset (Fin N)),
        0 ≤ (P i j * star (P i j)).re := by
      intro j _
      rw [hre]
      positivity
    have hsingle := Finset.single_le_sum hnn (Finset.mem_univ i)
    rw [h2] at hsingle
    exact hsingle
  rw [hre] at hle
  by_contra hcase
  push Not at hcase
  nlinarith [norm_nonneg (P i i)]

/-! ### The orbit bound -/

/-- The trace bridge: the trace is the diagonal sum. -/
private theorem trace_diag {N : ℕ} (P : Matrix (Fin N) (Fin N) ℂ) :
    P.trace = ∑ i : Fin N, P i i := by
  simp [Matrix.trace]

/-- THE UNITARY ORBIT BOUND: for `P` unitary, `Re (trace P) ≤ N`. -/
theorem r326_trace_re_le_card {N : ℕ} (P : Matrix (Fin N) (Fin N) ℂ)
    (hP : P * P.conjTranspose = 1) :
    P.trace.re ≤ (Fintype.card (Fin N) : ℝ) := by
  have hentry : ∀ i : Fin N, (P i i).re ≤ 1 := fun i =>
    le_trans (Complex.re_le_norm (P i i)) (r326_diag_abs_le_one P hP i)
  rw [trace_diag, Complex.re_sum]
  calc ∑ i : Fin N, (P i i).re
      ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ => hentry i
    _ = (Fintype.card (Fin N) : ℝ) := by simp

/-! ### The plaquette lift -/

/-- A product of unitary links with unitary supplied inverses is unitary:
    the plaquette never leaves the orbit. -/
theorem r326_plaq_unitary {L N : ℕ}
    {U Uinv : (Fin 4 → ZMod L) → Fin 4 → Matrix (Fin N) (Fin N) ℂ}
    (hU : ∀ (x : Fin 4 → ZMod L) (μ : Fin 4), U x μ * (U x μ).conjTranspose = 1)
    (hUi : ∀ (x : Fin 4 → ZMod L) (μ : Fin 4), Uinv x μ * (Uinv x μ).conjTranspose = 1)
    (x : Fin 4 → ZMod L) (μ ν : Fin 4) :
    plaq U Uinv x μ ν * (plaq U Uinv x μ ν).conjTranspose = 1 := by
  simp only [plaq, ct_mul, ← mul_assoc]
  rw [cancel_pair (hUi x ν), cancel_pair (hUi (shift x ν) μ),
      cancel_pair (hU (shift x μ) ν), hU x μ]

/-! ### The payoff: action nonnegativity -/

/-- THE PAYOFF: with unitary links the nonabelian Wilson action is nonnegative for
    `β ≥ 0` — the weight caveat of R325 is closed. -/
theorem r326_action_nonneg {L : ℕ} [NeZero L] {N : ℕ}
    {U Uinv : (Fin 4 → ZMod L) → Fin 4 → Matrix (Fin N) (Fin N) ℂ}
    (hU : ∀ (x : Fin 4 → ZMod L) (μ : Fin 4), U x μ * (U x μ).conjTranspose = 1)
    (hUi : ∀ (x : Fin 4 → ZMod L) (μ : Fin 4), Uinv x μ * (Uinv x μ).conjTranspose = 1)
    (β : ℝ) (hβ : 0 ≤ β) : 0 ≤ action U Uinv β := by
  have hterm : ∀ (x : Fin 4 → ZMod L) (p : Fin 4 × Fin 4),
      (0 : ℝ) ≤ (Fintype.card (Fin N) : ℝ) - (plaq U Uinv x p.1 p.2).trace.re := fun x p =>
    sub_nonneg.mpr (r326_trace_re_le_card _ (r326_plaq_unitary hU hUi x p.1 p.2))
  have hplane : ∀ x : Fin 4 → ZMod L, (0 : ℝ) ≤ ∑ p ∈ planes,
      ((Fintype.card (Fin N) : ℝ) - (plaq U Uinv x p.1 p.2).trace.re) :=
    fun x => Finset.sum_nonneg fun p _ => hterm x p
  simp only [action]
  exact mul_nonneg hβ (Finset.sum_nonneg fun x _ => hplane x)

/-! ### The SU(N) corner -/

/-- SU(N) card: determinant-one unitaries inherit the orbit bound unchanged. -/
theorem r326_su_trace_re_le_card {N : ℕ} (P : Matrix (Fin N) (Fin N) ℂ)
    (hP : P * P.conjTranspose = 1) (_hdet : P.det = 1) :
    P.trace.re ≤ (Fintype.card (Fin N) : ℝ) :=
  r326_trace_re_le_card P hP

end UnitaryOrbit

end
