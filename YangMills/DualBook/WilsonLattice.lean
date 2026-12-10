/-
  R324 — THE CONCRETE WILSON LATTICE.
  The first stone of the true 4D lift: abelian U(1) Wilson lattice gauge
  theory on the periodic 4D hypercube of side length `L` in `ℂ`.

  Weight caveat: finite abelian U(1) slice on a periodic `L⁴` hypercube.
  The nonabelian 4D lift, infinite-spectrum Wilson/Balaban/OS machinery,
  and infinite-volume limit are NOT claimed here.
-/

import Mathlib

namespace WilsonLattice

noncomputable section

/-! ### The lattice -/

/-- One unit step on the periodic position lattice, wrapping by `ZMod L`. -/
def shift {L : ℕ} (x : Fin 4 → ZMod L) (μ : Fin 4) : Fin 4 → ZMod L :=
  fun k => if k = μ then x μ + 1 else x k

/-- The corner law: the lattice closes. -/
theorem r324_corner {L : ℕ} (x : Fin 4 → ZMod L) (μ ν : Fin 4) :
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

/-! ### The gauge structure -/

/-- The gauge-transformed link amplitude: `Ug x μ = g x * U x μ * (g (shift x μ))⁻¹`. -/
def Ug {L : ℕ} (g : (Fin 4 → ZMod L) → ℂ) (U : (Fin 4 → ZMod L) → Fin 4 → ℂ)
    (x : Fin 4 → ZMod L) (μ : Fin 4) : ℂ :=
  g x * U x μ * (g (shift x μ))⁻¹

/-- The plaquette: the four-link loop around the `(μ, ν)` square. -/
def plaq {L : ℕ} (U : (Fin 4 → ZMod L) → Fin 4 → ℂ)
    (x : Fin 4 → ZMod L) (μ ν : Fin 4) : ℂ :=
  U x μ * U (shift x μ) ν * (U (shift x ν) μ)⁻¹ * (U x ν)⁻¹

/-- Unit-modulus gauges and unitary fields are nowhere zero. -/
private theorem nonzero_of_norm_one {z : ℂ} (h : ‖z‖ = 1) : z ≠ 0 := by
  intro h0
  have h1 : ‖z‖ = 1 := h
  rw [h0] at h1
  simp at h1

/-- The plaquette is gauge-invariant: the exact abelian telescope. -/
theorem r324_plaq_gauge {L : ℕ} {g : (Fin 4 → ZMod L) → ℂ}
    {U : (Fin 4 → ZMod L) → Fin 4 → ℂ}
    (hg : ∀ x : Fin 4 → ZMod L, ‖g x‖ = 1)
    (hU : ∀ (x : Fin 4 → ZMod L) (μ : Fin 4), ‖U x μ‖ = 1)
    (x : Fin 4 → ZMod L) (μ ν : Fin 4) :
    plaq (Ug g U) x μ ν = plaq U x μ ν := by
  have ha : g x ≠ 0 := nonzero_of_norm_one (hg x)
  have hb : g (shift x μ) ≠ 0 := nonzero_of_norm_one (hg _)
  have hc : g (shift (shift x ν) μ) ≠ 0 := nonzero_of_norm_one (hg _)
  have hd : g (shift x ν) ≠ 0 := nonzero_of_norm_one (hg _)
  have hu1 : U x μ ≠ 0 := nonzero_of_norm_one (hU _ _)
  have hu2 : U (shift x μ) ν ≠ 0 := nonzero_of_norm_one (hU _ _)
  have hu3 : U (shift x ν) μ ≠ 0 := nonzero_of_norm_one (hU _ _)
  have hu4 : U x ν ≠ 0 := nonzero_of_norm_one (hU _ _)
  simp only [plaq, Ug]
  rw [r324_corner x μ ν]
  field_simp

/-- Unitary fields give unitary plaquettes. -/
theorem r324_plaq_unit {L : ℕ} {U : (Fin 4 → ZMod L) → Fin 4 → ℂ}
    (hU : ∀ (x : Fin 4 → ZMod L) (μ : Fin 4), ‖U x μ‖ = 1)
    (x : Fin 4 → ZMod L) (μ ν : Fin 4) :
    ‖plaq U x μ ν‖ = 1 := by
  simp only [plaq, norm_mul, norm_inv, hU]
  norm_num

/-! ### The action -/

/-- The six oriented `(μ, ν)` planes of the 4D hypercube. -/
def planes : Finset (Fin 4 × Fin 4) :=
  Finset.univ.filter (fun p => p.1 < p.2)

/-- The abelian Wilson action: `β * ∑ sites ∑ planes (1 - Re (plaq))`. -/
def action {L : ℕ} [NeZero L] (U : (Fin 4 → ZMod L) → Fin 4 → ℂ) (β : ℝ) : ℝ :=
  β * ∑ x : (Fin 4 → ZMod L), ∑ p ∈ planes, (1 - (plaq U x p.1 p.2).re)

/-- Gauge invariance of the action. -/
theorem r324_action_gauge {L : ℕ} [NeZero L] {g : (Fin 4 → ZMod L) → ℂ}
    {U : (Fin 4 → ZMod L) → Fin 4 → ℂ}
    (hg : ∀ x : Fin 4 → ZMod L, ‖g x‖ = 1)
    (hU : ∀ (x : Fin 4 → ZMod L) (μ : Fin 4), ‖U x μ‖ = 1)
    (β : ℝ) :
    action (Ug g U) β = action U β := by
  simp only [action, r324_plaq_gauge hg hU]

/-- Gauge invariance of the Boltzmann weight. -/
theorem r324_boltzmann_gauge {L : ℕ} [NeZero L] {g : (Fin 4 → ZMod L) → ℂ}
    {U : (Fin 4 → ZMod L) → Fin 4 → ℂ}
    (hg : ∀ x : Fin 4 → ZMod L, ‖g x‖ = 1)
    (hU : ∀ (x : Fin 4 → ZMod L) (μ : Fin 4), ‖U x μ‖ = 1)
    (β : ℝ) :
    Real.exp (action (Ug g U) β) = Real.exp (action U β) :=
  congrArg _ (r324_action_gauge hg hU β)

/-- The action is nonnegative on unitary fields. -/
theorem r324_action_nonneg {L : ℕ} [NeZero L] {U : (Fin 4 → ZMod L) → Fin 4 → ℂ}
    (hU : ∀ (x : Fin 4 → ZMod L) (μ : Fin 4), ‖U x μ‖ = 1)
    {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ action U β := by
  have key : ∀ (x : Fin 4 → ZMod L) (p : Fin 4 × Fin 4),
      p ∈ planes → 0 ≤ 1 - (plaq U x p.1 p.2).re := by
    intro x p _
    have h1 : ‖plaq U x p.1 p.2‖ = 1 := r324_plaq_unit hU x p.1 p.2
    have h2 : (plaq U x p.1 p.2).re ≤ ‖plaq U x p.1 p.2‖ :=
      Complex.re_le_norm _
    linarith
  unfold action
  apply mul_nonneg hβ
  apply Finset.sum_nonneg
  intro x _
  apply Finset.sum_nonneg
  intro p hp
  exact key x p hp

end

end WilsonLattice
