/-
  R325 — THE NONABELIAN WILSON LIFT.
  The abelian U(1) links of R324 lifted to nonabelian matrix-valued links on
  the same periodic 4D hypercube: the gauge acts by conjugation, and the
  trace carries the invariant.

  Weight caveat (standing): the nonnegativity of the action is NOT claimed
  here — it needs the unitary orbit bound `Re (trace P) ≤ N`, owed to the next
  stone. The OS reflection positivity / transfer matrix and the
  infinite-volume limit are NOT claimed here.
-/

import Mathlib

noncomputable section

namespace NonabelianWilson

/-! ### The lattice -/

/-- One unit step on the periodic position lattice, wrapping by `ZMod L`. -/
def shift {L : ℕ} (x : Fin 4 → ZMod L) (μ : Fin 4) : Fin 4 → ZMod L :=
  fun k => if k = μ then x μ + 1 else x k

/-- The corner law: the lattice closes. -/
theorem r325_corner {L : ℕ} (x : Fin 4 → ZMod L) (μ ν : Fin 4) :
    shift (shift x μ) ν = shift (shift x ν) μ := by
  funext k
  by_cases hkμ : k = μ
  · by_cases hkν : k = ν
    · rcases hkμ with rfl; rcases hkν with rfl; rfl
    · have hmn : μ ≠ ν := hkμ ▸ hkν
      simp [shift, hkμ, hmn]
  · by_cases hkν : k = ν
    · have hnm : ν ≠ μ := hkν ▸ hkμ
      simp [shift, hkν, hnm]
    · simp [shift, hkμ, hkν]

/-! ### The nonabelian link and gauge structure -/

variable {L N : ℕ}

/-- The gauge-conjugated link: `Ug x μ = g x * U x μ * ginv (shift x μ)`. -/
def Ug (g ginv : (Fin 4 → ZMod L) → Matrix (Fin N) (Fin N) ℂ)
    (U : (Fin 4 → ZMod L) → Fin 4 → Matrix (Fin N) (Fin N) ℂ)
    (x : Fin 4 → ZMod L) (μ : Fin 4) : Matrix (Fin N) (Fin N) ℂ :=
  g x * U x μ * ginv (shift x μ)

/-- The supplied inverse of the conjugated link. -/
def Uginv (g ginv : (Fin 4 → ZMod L) → Matrix (Fin N) (Fin N) ℂ)
    (Uinv : (Fin 4 → ZMod L) → Fin 4 → Matrix (Fin N) (Fin N) ℂ)
    (x : Fin 4 → ZMod L) (μ : Fin 4) : Matrix (Fin N) (Fin N) ℂ :=
  g (shift x μ) * Uinv x μ * ginv x

/-- The plaquette: the four-link loop around the `(μ, ν)` square. -/
def plaq (U Uinv : (Fin 4 → ZMod L) → Fin 4 → Matrix (Fin N) (Fin N) ℂ)
    (x : Fin 4 → ZMod L) (μ ν : Fin 4) : Matrix (Fin N) (Fin N) ℂ :=
  U x μ * U (shift x μ) ν * Uinv (shift x ν) μ * Uinv x ν

/-- Monoid telescope step: a canceling pair annihilates in place. -/
private theorem cancel_pair {M : Type} [Monoid M] {a b c : M} (h : b * c = 1) :
    a * b * c = a := by
  rw [mul_assoc, h, mul_one]

/-- The conjugated link's supplied inverse is honest. -/
theorem r325_ug_mul_inv {g ginv : (Fin 4 → ZMod L) → Matrix (Fin N) (Fin N) ℂ}
    {U Uinv : (Fin 4 → ZMod L) → Fin 4 → Matrix (Fin N) (Fin N) ℂ}
    (hU : ∀ (x : Fin 4 → ZMod L) (μ : Fin 4), U x μ * Uinv x μ = 1)
    (hg : ∀ x : Fin 4 → ZMod L, g x * ginv x = 1)
    (hgi : ∀ x : Fin 4 → ZMod L, ginv x * g x = 1)
    (x : Fin 4 → ZMod L) (μ : Fin 4) :
    Ug g ginv U x μ * Uginv g ginv Uinv x μ = 1 := by
  simp only [Ug, Uginv, ← mul_assoc]
  rw [cancel_pair (hgi (shift x μ)), cancel_pair (hU x μ), hg x]

/-- The conjugated link's supplied inverse is honest on the other side. -/
theorem r325_ug_inv_mul {g ginv : (Fin 4 → ZMod L) → Matrix (Fin N) (Fin N) ℂ}
    {U Uinv : (Fin 4 → ZMod L) → Fin 4 → Matrix (Fin N) (Fin N) ℂ}
    (hUi : ∀ (x : Fin 4 → ZMod L) (μ : Fin 4), Uinv x μ * U x μ = 1)
    (hg : ∀ x : Fin 4 → ZMod L, g x * ginv x = 1)
    (hgi : ∀ x : Fin 4 → ZMod L, ginv x * g x = 1)
    (x : Fin 4 → ZMod L) (μ : Fin 4) :
    Uginv g ginv Uinv x μ * Ug g ginv U x μ = 1 := by
  simp only [Ug, Uginv, ← mul_assoc]
  rw [cancel_pair (hgi x), cancel_pair (hUi x μ), hg (shift x μ)]

/-- The plaquette transforms by conjugation: the nonabelian telescope. -/
theorem r325_plaq_covariance {g ginv : (Fin 4 → ZMod L) → Matrix (Fin N) (Fin N) ℂ}
    {U Uinv : (Fin 4 → ZMod L) → Fin 4 → Matrix (Fin N) (Fin N) ℂ}
    (_hg : ∀ x : Fin 4 → ZMod L, g x * ginv x = 1)
    (hgi : ∀ x : Fin 4 → ZMod L, ginv x * g x = 1)
    (x : Fin 4 → ZMod L) (μ ν : Fin 4) :
    plaq (Ug g ginv U) (Uginv g ginv Uinv) x μ ν = g x * plaq U Uinv x μ ν * ginv x := by
  simp only [plaq, Ug, Uginv]
  rw [r325_corner x μ ν]
  simp only [← mul_assoc]
  rw [cancel_pair (hgi (shift x μ)), cancel_pair (hgi (shift (shift x ν) μ)),
      cancel_pair (hgi (shift x ν))]

/-- The traced plaquette is gauge-invariant. -/
theorem r325_trace_gauge {g ginv : (Fin 4 → ZMod L) → Matrix (Fin N) (Fin N) ℂ}
    {U Uinv : (Fin 4 → ZMod L) → Fin 4 → Matrix (Fin N) (Fin N) ℂ}
    (hg : ∀ x : Fin 4 → ZMod L, g x * ginv x = 1)
    (hgi : ∀ x : Fin 4 → ZMod L, ginv x * g x = 1)
    (x : Fin 4 → ZMod L) (μ ν : Fin 4) :
    (plaq (Ug g ginv U) (Uginv g ginv Uinv) x μ ν).trace
      = (plaq U Uinv x μ ν).trace := by
  rw [r325_plaq_covariance hg hgi x μ ν, Matrix.trace_mul_comm, ← mul_assoc, hgi x, one_mul]

/-! ### The action -/

/-- The six oriented `(μ, ν)` planes of the 4D hypercube. -/
def planes : Finset (Fin 4 × Fin 4) :=
  Finset.univ.filter (fun p => p.1 < p.2)

/-- The nonabelian Wilson action: `β * ∑ sites ∑ planes (N - Re (trace (plaq)))`. -/
def action {L : ℕ} [NeZero L] {N : ℕ}
    (U Uinv : (Fin 4 → ZMod L) → Fin 4 → Matrix (Fin N) (Fin N) ℂ) (β : ℝ) : ℝ :=
  β * ∑ x : (Fin 4 → ZMod L), ∑ p ∈ planes,
    ((Fintype.card (Fin N) : ℝ) - (plaq U Uinv x p.1 p.2).trace.re)

/-- Gauge invariance of the action. -/
theorem r325_action_gauge {L : ℕ} [NeZero L] {N : ℕ}
    {g ginv : (Fin 4 → ZMod L) → Matrix (Fin N) (Fin N) ℂ}
    {U Uinv : (Fin 4 → ZMod L) → Fin 4 → Matrix (Fin N) (Fin N) ℂ}
    (hg : ∀ x : Fin 4 → ZMod L, g x * ginv x = 1)
    (hgi : ∀ x : Fin 4 → ZMod L, ginv x * g x = 1)
    (β : ℝ) :
    action (Ug g ginv U) (Uginv g ginv Uinv) β = action U Uinv β := by
  simp only [action, r325_trace_gauge hg hgi]

/-- Gauge invariance of the Boltzmann weight. -/
theorem r325_boltzmann_gauge {L : ℕ} [NeZero L] {N : ℕ}
    {g ginv : (Fin 4 → ZMod L) → Matrix (Fin N) (Fin N) ℂ}
    {U Uinv : (Fin 4 → ZMod L) → Fin 4 → Matrix (Fin N) (Fin N) ℂ}
    (hg : ∀ x : Fin 4 → ZMod L, g x * ginv x = 1)
    (hgi : ∀ x : Fin 4 → ZMod L, ginv x * g x = 1)
    (β : ℝ) :
    Real.exp (action (Ug g ginv U) (Uginv g ginv Uinv) β) = Real.exp (action U Uinv β) :=
  congrArg _ (r325_action_gauge hg hgi β)

/-! ### The scalar corner: the abelian embedding -/

/-- Scalar matrices commute with every matrix. -/
private theorem scalar_comm (c : ℂ) {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    Matrix.diagonal (fun _ : Fin N => c) * A = A * Matrix.diagonal (fun _ : Fin N => c) := by
  ext i j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]

/-- A nonzero scalar matrix is a unit, with its scalar inverse. -/
private theorem scalar_inv (c : ℂ) (hc : c ≠ 0) {N : ℕ} :
    Matrix.diagonal (fun _ : Fin N => c) * Matrix.diagonal (fun _ : Fin N => c⁻¹) = 1 := by
  ext i j
  rw [Matrix.diagonal_mul, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases h : i = j
  · simp [h, mul_inv_cancel₀ hc]
  · simp [h]

/-- Scalar gauges act trivially on every link. -/
theorem r325_scalar_link (c : ℂ) (hc : c ≠ 0) {L N : ℕ}
    (U : (Fin 4 → ZMod L) → Fin 4 → Matrix (Fin N) (Fin N) ℂ)
    (x : Fin 4 → ZMod L) (μ : Fin 4) :
    Ug (fun _ => Matrix.diagonal (fun _ => c)) (fun _ => Matrix.diagonal (fun _ => c⁻¹)) U x μ
      = U x μ := by
  simp only [Ug]
  rw [scalar_comm c, mul_assoc, scalar_inv c hc, mul_one]

/-- Scalar gauges act trivially on every inverse link too. -/
theorem r325_scalar_uginv (c : ℂ) (hc : c ≠ 0) {L N : ℕ}
    (Uinv : (Fin 4 → ZMod L) → Fin 4 → Matrix (Fin N) (Fin N) ℂ)
    (x : Fin 4 → ZMod L) (μ : Fin 4) :
    Uginv (fun _ => Matrix.diagonal (fun _ => c)) (fun _ => Matrix.diagonal (fun _ => c⁻¹)) Uinv x μ
      = Uinv x μ := by
  simp only [Uginv]
  rw [scalar_comm c, mul_assoc, scalar_inv c hc, mul_one]

/-- The scalar bridge: a scalar gauge leaves the whole plaquette invariant. -/
theorem r325_scalar_plaq (c : ℂ) (hc : c ≠ 0) {L N : ℕ}
    {U Uinv : (Fin 4 → ZMod L) → Fin 4 → Matrix (Fin N) (Fin N) ℂ}
    (x : Fin 4 → ZMod L) (μ ν : Fin 4) :
    plaq (Ug (fun _ => Matrix.diagonal (fun _ => c)) (fun _ => Matrix.diagonal (fun _ => c⁻¹)) U)
        (Uginv (fun _ => Matrix.diagonal (fun _ => c)) (fun _ => Matrix.diagonal (fun _ => c⁻¹)) Uinv)
        x μ ν
      = plaq U Uinv x μ ν := by
  simp only [plaq, r325_scalar_link c hc, r325_scalar_uginv c hc]

end NonabelianWilson

end
