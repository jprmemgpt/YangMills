/-
  R328 — THE TIME-REFLECTION SEAM + THE CHARACTER BRIDGE.

  The two carded R328 seams, in their most irreducible form:

  1. THE TIME-REFLECTION INVARIANCE of the nonabelian Wilson action
     (R325): the reflection of the periodic hypercube in the time
     hyperplane — sites `(y, t) ↦ (y, -t)`, spatial links carried to
     `(y, -t)`, time links carried to the INVERSE link at the reflected
     base `(y, -t-1)` — leaves the action exactly invariant for unitary
     links. The spatial planes are a pure relabeling through the site
     involution `(y, t) ↦ (y, -t)` (no unitarity); the mixed planes pair
     a trace-cyclic rotation (no unitarity) with the plane swap
     `(μ, ν) ↦ (ν, μ)`, whose real trace the unitary orbit bound (R326)
     reads the same. This is the reflection-invariance half of OS
     reflection positivity at the skeleton level.

  2. THE CHARACTER BRIDGE into `TransferMatrix.gramKernel`: a slice
     kernel admitting a character expansion with nonnegative
     coefficients over Gram-form channels has a Gram representation —
     its quadratic form is a sum of squared moduli, nonnegative by the
     R327 Gram law, generalized here to an arbitrary middle index. This
     is the kernel-level bridge the OS argument invokes; the character
     expansion of the Wilson weight itself (Wilson's expansion,
     `c_λ(β) ≥ 0` for the compact group) is a standing card, NOT claimed
     here.

  Standing caveats (unchanged since R324): OS reflection positivity is
  NOT claimed whole — the Gram positivity of the slice kernel rides the
  character-expansion hypothesis; the infinite-volume limit remains a
  standing caveat.
-/

import YangMills.DualBook.TransferMatrix

noncomputable section
namespace TimeReflection
open NonabelianWilson UnitaryOrbit TransferMatrix

/-! ### The two site reflections -/

/-- The site involution: negate the time coordinate (the fourth
direction, the last index). -/
def reflT {L : ℕ} (x : Fin 4 → ZMod L) : Fin 4 → ZMod L :=
  fun k => if k = Fin.last 3 then -(x (Fin.last 3)) else x k

/-- The link-base reflection: the reflected time link at `(y, t)` is
the inverse link at `(y, -t-1)`, so its base site is reflected with the
`-t-1` map. -/
def reflS {L : ℕ} (x : Fin 4 → ZMod L) : Fin 4 → ZMod L :=
  fun k => if k = Fin.last 3 then -(x (Fin.last 3) + 1) else x k

private theorem reflT_invol {L : ℕ} (x : Fin 4 → ZMod L) :
    reflT (reflT x) = x := by
  funext k
  unfold reflT
  by_cases hk : k = Fin.last 3
  · subst hk; simp only [↓reduceIte, neg_neg]
  · simp only [hk, ↓reduceIte]

private theorem reflS_invol {L : ℕ} (x : Fin 4 → ZMod L) :
    reflS (reflS x) = x := by
  funext k
  unfold reflS
  by_cases hk : k = Fin.last 3
  · subst hk; simp only [↓reduceIte]; ring
  · simp only [hk, ↓reduceIte]

/-- Both reflections commute with spatial shifts (a spatial shift never
touches the time coordinate). -/
private theorem reflT_shift_spatial {L : ℕ} (x : Fin 4 → ZMod L) {μ : Fin 4}
    (hμ : μ ≠ Fin.last 3) : reflT (shift x μ) = shift (reflT x) μ := by
  funext k
  unfold reflT shift
  by_cases hk : k = Fin.last 3
  · subst hk; simp only [↓reduceIte, hμ.symm]
  · by_cases hkm : k = μ
    · subst hkm; simp only [↓reduceIte, hμ]
    · simp only [↓reduceIte, hk, hkm]

private theorem reflS_shift_spatial {L : ℕ} (x : Fin 4 → ZMod L) {μ : Fin 4}
    (hμ : μ ≠ Fin.last 3) : reflS (shift x μ) = shift (reflS x) μ := by
  funext k
  unfold reflS shift
  by_cases hk : k = Fin.last 3
  · subst hk; simp only [↓reduceIte, hμ.symm]
  · by_cases hkm : k = μ
    · subst hkm; simp only [↓reduceIte, hμ]
    · simp only [↓reduceIte, hk, hkm]

/-- The two reflections meet the time shift: shifting in time then
reflecting sites is reflecting the link base, and vice versa. -/
private theorem reflT_shift_last {L : ℕ} (x : Fin 4 → ZMod L) :
    reflT (shift x (Fin.last 3)) = reflS x := by
  funext k
  unfold reflT reflS shift
  by_cases hk : k = Fin.last 3
  · subst hk; simp only [↓reduceIte]
  · simp only [↓reduceIte, hk]

private theorem reflS_shift_last {L : ℕ} (x : Fin 4 → ZMod L) :
    shift (reflS x) (Fin.last 3) = reflT x := by
  funext k
  unfold reflT reflS shift
  by_cases hk : k = Fin.last 3
  · subst hk; simp only [↓reduceIte]; ring
  · simp only [↓reduceIte, hk]

/-! ### The reflected field (the OS covariant reflection) -/

/-- The time-reflected field: spatial links ride the site involution
`reflT`; time links ride the INVERSE link at the reflected base
`reflS` — the covariant reflection of a 1-form under `t ↦ -t`. -/
def reflU {L : ℕ} {N : ℕ}
    (U Uinv : (Fin 4 → ZMod L) → Fin 4 → Matrix (Fin N) (Fin N) ℂ)
    (x : Fin 4 → ZMod L) (μ : Fin 4) : Matrix (Fin N) (Fin N) ℂ :=
  if μ = Fin.last 3 then Uinv (reflS x) μ else U (reflT x) μ

/-- The reflected inverse field: the honest inverse of `reflU`. -/
def reflUinv {L : ℕ} {N : ℕ}
    (U Uinv : (Fin 4 → ZMod L) → Fin 4 → Matrix (Fin N) (Fin N) ℂ)
    (x : Fin 4 → ZMod L) (μ : Fin 4) : Matrix (Fin N) (Fin N) ℂ :=
  if μ = Fin.last 3 then U (reflS x) μ else Uinv (reflT x) μ

private theorem reflU_last {L : ℕ} {N : ℕ}
    (U Uinv : (Fin 4 → ZMod L) → Fin 4 → Matrix (Fin N) (Fin N) ℂ)
    (x : Fin 4 → ZMod L) :
    reflU U Uinv x (Fin.last 3) = Uinv (reflS x) (Fin.last 3) := by
  simp only [reflU, ↓reduceIte]

private theorem reflU_spatial {L : ℕ} {N : ℕ}
    (U Uinv : (Fin 4 → ZMod L) → Fin 4 → Matrix (Fin N) (Fin N) ℂ)
    (x : Fin 4 → ZMod L) {μ : Fin 4} (hμ : μ ≠ Fin.last 3) :
    reflU U Uinv x μ = U (reflT x) μ := by
  simp only [reflU, hμ, ↓reduceIte]

private theorem reflUinv_last {L : ℕ} {N : ℕ}
    (U Uinv : (Fin 4 → ZMod L) → Fin 4 → Matrix (Fin N) (Fin N) ℂ)
    (x : Fin 4 → ZMod L) :
    reflUinv U Uinv x (Fin.last 3) = U (reflS x) (Fin.last 3) := by
  simp only [reflUinv, ↓reduceIte]

private theorem reflUinv_spatial {L : ℕ} {N : ℕ}
    (U Uinv : (Fin 4 → ZMod L) → Fin 4 → Matrix (Fin N) (Fin N) ℂ)
    (x : Fin 4 → ZMod L) {μ : Fin 4} (hμ : μ ≠ Fin.last 3) :
    reflUinv U Uinv x μ = Uinv (reflT x) μ := by
  simp only [reflUinv, hμ, ↓reduceIte]

/-- The reflected pair is an honest link pair. -/
theorem r328_refl_pair {L : ℕ} {N : ℕ}
    {U Uinv : (Fin 4 → ZMod L) → Fin 4 → Matrix (Fin N) (Fin N) ℂ}
    (hU : ∀ (x : Fin 4 → ZMod L) (μ : Fin 4), U x μ * Uinv x μ = 1)
    (hUi : ∀ (x : Fin 4 → ZMod L) (μ : Fin 4), Uinv x μ * U x μ = 1)
    (x : Fin 4 → ZMod L) (μ : Fin 4) :
    reflU U Uinv x μ * reflUinv U Uinv x μ = 1 := by
  by_cases hμ : μ = Fin.last 3
  · rw [hμ, reflU_last, reflUinv_last]; exact hUi (reflS x) (Fin.last 3)
  · rw [reflU_spatial _ _ _ hμ, reflUinv_spatial _ _ _ hμ]; exact hU (reflT x) μ

/-! ### The plaquette under reflection -/

/-- The trace moves a loop's starting corner: the four-factor cycle. -/
private theorem trace4_cycle {N : ℕ} (a b c d : Matrix (Fin N) (Fin N) ℂ) :
    (a * b * c * d).trace = (d * a * b * c).trace := by
  have h : d * a * b * c = d * (a * b * c) := by
    rw [Matrix.mul_assoc d a b, Matrix.mul_assoc d (a * b) c]
  rw [h, Matrix.trace_mul_comm (a * b * c) d]

/-- SEAM 1a — spatial planes: the reflected plaquette is the original
plaquette at the reflected site, a pure relabeling (no unitarity). -/
theorem r328_reflU_plaq_spatial {L : ℕ} {N : ℕ}
    (U Uinv : (Fin 4 → ZMod L) → Fin 4 → Matrix (Fin N) (Fin N) ℂ)
    (x : Fin 4 → ZMod L) {μ ν : Fin 4}
    (hμ : μ ≠ Fin.last 3) (hν : ν ≠ Fin.last 3) :
    plaq (reflU U Uinv) (reflUinv U Uinv) x μ ν
      = plaq U Uinv (reflT x) μ ν := by
  simp only [plaq, reflU_spatial _ _ _ hμ, reflUinv_spatial _ _ _ hμ,
    reflU_spatial _ _ _ hν, reflUinv_spatial _ _ _ hν,
    reflT_shift_spatial x hμ, reflT_shift_spatial x hν]

/-- SEAM 1b — mixed planes: the reflected plaquette's trace is the
trace-cyclic rotation of the original plaquette's trace at the reflected
link base (no unitarity — the trace moves the loop's start). -/
theorem r328_reflU_plaq_mixed_trace {L : ℕ} {N : ℕ}
    (U Uinv : (Fin 4 → ZMod L) → Fin 4 → Matrix (Fin N) (Fin N) ℂ)
    (x : Fin 4 → ZMod L) {μ : Fin 4} (hμ : μ ≠ Fin.last 3) :
    (plaq (reflU U Uinv) (reflUinv U Uinv) x μ (Fin.last 3)).trace
      = (plaq U Uinv (reflS x) (Fin.last 3) μ).trace := by
  simp only [plaq, reflU_spatial _ _ _ hμ, reflU_last, reflUinv_spatial _ _ _ hμ,
    reflUinv_last, reflT_shift_last x, reflS_shift_spatial x hμ, reflS_shift_last x]
  exact trace4_cycle _ _ _ _

/-- SEAM 1c — the plane swap: for unitary links the swapped-plane
plaquette is the conjugate transpose of the original (the reversed
loop), so the real trace reads the same. -/
theorem r328_plaq_swap {L : ℕ} {N : ℕ}
    {U Uinv : (Fin 4 → ZMod L) → Fin 4 → Matrix (Fin N) (Fin N) ℂ}
    (hU : ∀ (x : Fin 4 → ZMod L) (μ : Fin 4), U x μ * Uinv x μ = 1)
    (hUi : ∀ (x : Fin 4 → ZMod L) (μ : Fin 4), Uinv x μ * U x μ = 1)
    (hUu : ∀ (x : Fin 4 → ZMod L) (μ : Fin 4), U x μ * (U x μ).conjTranspose = 1)
    (hUiu : ∀ (x : Fin 4 → ZMod L) (μ : Fin 4), Uinv x μ * (Uinv x μ).conjTranspose = 1)
    (x : Fin 4 → ZMod L) (μ ν : Fin 4) :
    plaq U Uinv x ν μ = (plaq U Uinv x μ ν).conjTranspose := by
  have hUd : ∀ (z : Fin 4 → ZMod L) (δ : Fin 4),
      (Uinv z δ).conjTranspose = U z δ := fun z δ => by
    calc (Uinv z δ).conjTranspose
        = 1 * (Uinv z δ).conjTranspose := (Matrix.one_mul _).symm
      _ = (U z δ * Uinv z δ) * (Uinv z δ).conjTranspose := by rw [hU z δ]
      _ = U z δ * (Uinv z δ * (Uinv z δ).conjTranspose) := Matrix.mul_assoc _ _ _
      _ = U z δ := by rw [hUiu z δ, Matrix.mul_one]
  have hUd' : ∀ (z : Fin 4 → ZMod L) (δ : Fin 4),
      (U z δ).conjTranspose = Uinv z δ := fun z δ => by
    calc (U z δ).conjTranspose
        = 1 * (U z δ).conjTranspose := (Matrix.one_mul _).symm
      _ = (Uinv z δ * U z δ) * (U z δ).conjTranspose := by rw [hUi z δ]
      _ = Uinv z δ * (U z δ * (U z δ).conjTranspose) := Matrix.mul_assoc _ _ _
      _ = Uinv z δ := by rw [hUu z δ, Matrix.mul_one]
  simp only [plaq]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  simp only [hUd, hUd']

theorem r328_plaq_swap_trace {L : ℕ} {N : ℕ}
    {U Uinv : (Fin 4 → ZMod L) → Fin 4 → Matrix (Fin N) (Fin N) ℂ}
    (hU : ∀ (x : Fin 4 → ZMod L) (μ : Fin 4), U x μ * Uinv x μ = 1)
    (hUi : ∀ (x : Fin 4 → ZMod L) (μ : Fin 4), Uinv x μ * U x μ = 1)
    (hUu : ∀ (x : Fin 4 → ZMod L) (μ : Fin 4), U x μ * (U x μ).conjTranspose = 1)
    (hUiu : ∀ (x : Fin 4 → ZMod L) (μ : Fin 4), Uinv x μ * (Uinv x μ).conjTranspose = 1)
    (x : Fin 4 → ZMod L) (μ ν : Fin 4) :
    (plaq U Uinv x ν μ).trace.re = (plaq U Uinv x μ ν).trace.re := by
  rw [r328_plaq_swap hU hUi hUu hUiu x μ ν, Matrix.trace_conjTranspose,
    Complex.star_def, Complex.conj_re]

/-! ### The action invariance (the seam-1 payoff) -/

private def reflT_equiv {L : ℕ} : (Fin 4 → ZMod L) ≃ (Fin 4 → ZMod L) where
  toFun := reflT
  invFun := reflT
  left_inv := reflT_invol
  right_inv := reflT_invol

private def reflS_equiv {L : ℕ} : (Fin 4 → ZMod L) ≃ (Fin 4 → ZMod L) where
  toFun := reflS
  invFun := reflS
  left_inv := reflS_invol
  right_inv := reflS_invol

/-- The plane sum splits over the mixed/spatial planes. -/
private theorem planes_split {M : Type} [AddCommMonoid M] (F : (Fin 4 × Fin 4) → M) :
    ∑ p ∈ planes, F p
      = ∑ p ∈ planes.filter (fun q => q.2 ≠ Fin.last 3), F p
        + ∑ p ∈ planes.filter (fun q => q.2 = Fin.last 3), F p := by
  classical
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : p.2 = Fin.last 3
  · simp only [hp, ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
  · simp only [hp, ne_eq, not_false_eq_true, ↓reduceIte, add_zero]

/-- THE SEAM-1 PAYOFF — TIME-REFLECTION INVARIANCE: the nonabelian
Wilson action of the periodic hypercube is exactly invariant under the
OS time reflection, for unitary links. -/
theorem r328_action_refl {L : ℕ} [NeZero L] {N : ℕ}
    {U Uinv : (Fin 4 → ZMod L) → Fin 4 → Matrix (Fin N) (Fin N) ℂ}
    (hU : ∀ (x : Fin 4 → ZMod L) (μ : Fin 4), U x μ * Uinv x μ = 1)
    (hUi : ∀ (x : Fin 4 → ZMod L) (μ : Fin 4), Uinv x μ * U x μ = 1)
    (hUu : ∀ (x : Fin 4 → ZMod L) (μ : Fin 4), U x μ * (U x μ).conjTranspose = 1)
    (hUiu : ∀ (x : Fin 4 → ZMod L) (μ : Fin 4), Uinv x μ * (Uinv x μ).conjTranspose = 1)
    (β : ℝ) :
    action (reflU U Uinv) (reflUinv U Uinv) β = action U Uinv β := by
  simp only [action]
  have hsplit : ∑ x : Fin 4 → ZMod L, ∑ p ∈ planes,
      ((Fintype.card (Fin N) : ℝ) - (plaq (reflU U Uinv) (reflUinv U Uinv) x p.1 p.2).trace.re)
      = ∑ x : Fin 4 → ZMod L, ∑ p ∈ planes,
      ((Fintype.card (Fin N) : ℝ) - (plaq U Uinv x p.1 p.2).trace.re) := by
    -- the spatial piece: pure relabeling through reflT
    have e2 : ∀ x : Fin 4 → ZMod L, ∑ p ∈ planes.filter (fun q => q.2 ≠ Fin.last 3),
        ((Fintype.card (Fin N) : ℝ) - (plaq (reflU U Uinv) (reflUinv U Uinv) x p.1 p.2).trace.re)
        = ∑ p ∈ planes.filter (fun q => q.2 ≠ Fin.last 3),
        ((Fintype.card (Fin N) : ℝ) - (plaq U Uinv (reflT x) p.1 p.2).trace.re) := by
      intro x
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.mem_filter] at hp
      have hlt : p.1 < p.2 := by
        have h := hp.1
        simp only [planes, Finset.mem_filter, Finset.mem_univ, true_and] at h
        exact h
      have hp1 : p.1 ≠ Fin.last 3 := by
        intro h
        rw [h] at hlt
        exact (not_lt.mpr (Fin.le_last p.2)) hlt
      rw [r328_reflU_plaq_spatial U Uinv x hp1 hp.2]
    have e3 : ∑ x : Fin 4 → ZMod L, ∑ p ∈ planes.filter (fun q => q.2 ≠ Fin.last 3),
        ((Fintype.card (Fin N) : ℝ) - (plaq U Uinv (reflT x) p.1 p.2).trace.re)
        = ∑ x : Fin 4 → ZMod L, ∑ p ∈ planes.filter (fun q => q.2 ≠ Fin.last 3),
        ((Fintype.card (Fin N) : ℝ) - (plaq U Uinv x p.1 p.2).trace.re) :=
      Fintype.sum_equiv reflT_equiv _ _ (fun _ => rfl)
    -- the mixed piece: trace rotation + plane swap, relabeled through reflS
    have e4 : ∀ x : Fin 4 → ZMod L, ∑ p ∈ planes.filter (fun q => q.2 = Fin.last 3),
        ((Fintype.card (Fin N) : ℝ) - (plaq (reflU U Uinv) (reflUinv U Uinv) x p.1 p.2).trace.re)
        = ∑ p ∈ planes.filter (fun q => q.2 = Fin.last 3),
        ((Fintype.card (Fin N) : ℝ) - (plaq U Uinv (reflS x) p.1 p.2).trace.re) := by
      intro x
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.mem_filter] at hp
      have hlt : p.1 < p.2 := by
        have h := hp.1
        simp only [planes, Finset.mem_filter, Finset.mem_univ, true_and] at h
        exact h
      have hpm : p.2 = Fin.last 3 := hp.2
      rw [hpm] at hlt ⊢
      rw [r328_reflU_plaq_mixed_trace U Uinv x (ne_of_lt hlt),
        r328_plaq_swap_trace hU hUi hUu hUiu (reflS x) p.1 (Fin.last 3)]
    have e5 : ∑ x : Fin 4 → ZMod L, ∑ p ∈ planes.filter (fun q => q.2 = Fin.last 3),
        ((Fintype.card (Fin N) : ℝ) - (plaq U Uinv (reflS x) p.1 p.2).trace.re)
        = ∑ x : Fin 4 → ZMod L, ∑ p ∈ planes.filter (fun q => q.2 = Fin.last 3),
        ((Fintype.card (Fin N) : ℝ) - (plaq U Uinv x p.1 p.2).trace.re) :=
      Fintype.sum_equiv reflS_equiv _ _ (fun _ => rfl)
    calc ∑ x : Fin 4 → ZMod L, ∑ p ∈ planes,
          ((Fintype.card (Fin N) : ℝ) - (plaq (reflU U Uinv) (reflUinv U Uinv) x p.1 p.2).trace.re)
        = ∑ x : Fin 4 → ZMod L,
            (∑ p ∈ planes.filter (fun q => q.2 ≠ Fin.last 3),
              ((Fintype.card (Fin N) : ℝ) - (plaq (reflU U Uinv) (reflUinv U Uinv) x p.1 p.2).trace.re)
            + ∑ p ∈ planes.filter (fun q => q.2 = Fin.last 3),
              ((Fintype.card (Fin N) : ℝ) - (plaq (reflU U Uinv) (reflUinv U Uinv) x p.1 p.2).trace.re)) :=
          Finset.sum_congr rfl fun x _ =>
            planes_split fun p =>
              (Fintype.card (Fin N) : ℝ) - (plaq (reflU U Uinv) (reflUinv U Uinv) x p.1 p.2).trace.re
      _ = ∑ x : Fin 4 → ZMod L,
            (∑ p ∈ planes.filter (fun q => q.2 ≠ Fin.last 3),
              ((Fintype.card (Fin N) : ℝ) - (plaq U Uinv (reflT x) p.1 p.2).trace.re)
            + ∑ p ∈ planes.filter (fun q => q.2 = Fin.last 3),
              ((Fintype.card (Fin N) : ℝ) - (plaq U Uinv (reflS x) p.1 p.2).trace.re)) :=
          Finset.sum_congr rfl fun x _ => by rw [e2 x, e4 x]
      _ = ∑ x : Fin 4 → ZMod L,
            (∑ p ∈ planes.filter (fun q => q.2 ≠ Fin.last 3),
              ((Fintype.card (Fin N) : ℝ) - (plaq U Uinv x p.1 p.2).trace.re)
            + ∑ p ∈ planes.filter (fun q => q.2 = Fin.last 3),
              ((Fintype.card (Fin N) : ℝ) - (plaq U Uinv x p.1 p.2).trace.re)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, e3, e5]
      _ = ∑ x : Fin 4 → ZMod L, ∑ p ∈ planes,
          ((Fintype.card (Fin N) : ℝ) - (plaq U Uinv x p.1 p.2).trace.re) :=
          Finset.sum_congr rfl fun x _ =>
            (planes_split fun p =>
              (Fintype.card (Fin N) : ℝ) - (plaq U Uinv x p.1 p.2).trace.re).symm
  rw [hsplit]

/-! ### Seam 2: the character bridge into `TransferMatrix.gramKernel` -/

section CharacterBridge
variable {S T : Type} [Fintype S] [Fintype T]

/-- The two-index Gram kernel: the transfer form `B†B` with a general
middle index. -/
def gramKernelT (B : S → T → ℝ) : S → S → ℂ :=
  fun a b => ∑ c : T, (B a c : ℂ) * (B b c : ℂ)

/-- THE BRIDGE INTO `TransferMatrix.gramKernel`: at the matching middle
index the two-index Gram kernel IS the R327 Gram kernel. -/
theorem r328_gramT_bridge (W : S → S → ℝ) : gramKernelT W = gramKernel S W := rfl

private theorem conj_sum_realT {f : S → ℂ} {g : S → ℝ} :
    star (∑ a : S, star (f a) * (g a : ℂ)) = ∑ a : S, f a * (g a : ℂ) := by
  rw [star_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [star_mul', star_star, Complex.star_def, Complex.conj_ofReal, mul_comm]

/-- THE GRAM FORM, GENERAL INDEX: the quadratic form of a two-index Gram
kernel is a sum of squared moduli. -/
theorem r328_gramT_form (B : S → T → ℝ) (f : S → ℂ) :
    ∑ a : S, ∑ b : S, star (f a) * f b * gramKernelT B a b
      = ∑ c : T, (∑ a : S, star (f a) * (B a c : ℂ))
              * star (∑ a : S, star (f a) * (B a c : ℂ)) := by
  have hpush : ∑ a : S, ∑ b : S, star (f a) * f b * gramKernelT B a b
      = ∑ a : S, ∑ b : S, ∑ c : T,
        (star (f a) * (B a c : ℂ)) * (f b * (B b c : ℂ)) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [gramKernelT, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  have hstep : ∑ a : S, ∑ b : S, ∑ c : T,
        (star (f a) * (B a c : ℂ)) * (f b * (B b c : ℂ))
      = ∑ c : T, ∑ a : S, ∑ b : S,
        (star (f a) * (B a c : ℂ)) * (f b * (B b c : ℂ)) := by
    calc ∑ a : S, ∑ b : S, ∑ c : T,
          (star (f a) * (B a c : ℂ)) * (f b * (B b c : ℂ))
        = ∑ a : S, ∑ c : T, ∑ b : S,
          (star (f a) * (B a c : ℂ)) * (f b * (B b c : ℂ)) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ c : T, ∑ a : S, ∑ b : S,
          (star (f a) * (B a c : ℂ)) * (f b * (B b c : ℂ)) :=
          Finset.sum_comm
  have hpull : ∑ c : T, ∑ a : S, ∑ b : S,
        (star (f a) * (B a c : ℂ)) * (f b * (B b c : ℂ))
      = ∑ c : T, (∑ a : S, star (f a) * (B a c : ℂ))
          * (∑ b : S, f b * (B b c : ℂ)) := by
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_mul_sum]
  rw [hpush, hstep, hpull]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [conj_sum_realT]

/-- THE GRAM POSITIVITY, GENERAL INDEX: a transfer kernel of Gram form
is positive semidefinite — `⟨f, T f⟩` is a real nonnegative number. -/
theorem r328_gramT_pos (B : S → T → ℝ) (f : S → ℂ) :
    0 ≤ (∑ a : S, ∑ b : S, star (f a) * f b * gramKernelT B a b).re := by
  rw [r328_gramT_form B f]
  simp only [Complex.re_sum]
  refine Finset.sum_nonneg fun c _ => ?_
  have hre : ∀ z : ℂ, (z * star z).re = ‖z‖ ^ 2 := by
    intro z
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
  rw [hre]
  positivity

variable {C : Type} [Fintype C]

/-- THE SEAM-2 PAYOFF — THE CHARACTER BRIDGE: a kernel admitting a
character expansion with nonnegative coefficients over Gram-form
channels is positive semidefinite. This is the kernel-level bridge the
OS reflection-positivity argument invokes; the expansion of the Wilson
weight itself is a standing card. -/
theorem r328_char_gram (w : C → ℝ) (hw : ∀ r, 0 ≤ w r) (V : C → S → T → ℝ)
    (K : S → S → ℝ)
    (hK : ∀ a b, K a b = ∑ r : C, ∑ c : T, w r * (V r a c * V r b c))
    (f : S → ℂ) :
    0 ≤ (∑ a : S, ∑ b : S, star (f a) * f b * (K a b : ℂ)).re := by
  have hsum : ∑ a : S, ∑ b : S, star (f a) * f b * (K a b : ℂ)
      = ∑ a : S, ∑ b : S, star (f a) * f b
          * gramKernelT (fun a (p : C × T) => Real.sqrt (w p.1) * V p.1 a p.2) a b := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    congr 1
    rw [hK a b]
    simp only [gramKernelT]
    rw [← Fintype.sum_prod_type
      (f := fun p : C × T => w p.1 * (V p.1 a p.2 * V p.1 b p.2))]
    push_cast
    refine Finset.sum_congr rfl fun p _ => ?_
    have hsq : (Real.sqrt (w p.1) : ℂ) * (Real.sqrt (w p.1) : ℂ) = (w p.1 : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (hw p.1)
    calc (w p.1 : ℂ) * ((V p.1 a p.2 : ℂ) * (V p.1 b p.2 : ℂ))
        = ((Real.sqrt (w p.1) : ℂ) * (Real.sqrt (w p.1) : ℂ))
            * ((V p.1 a p.2 : ℂ) * (V p.1 b p.2 : ℂ)) := by rw [hsq]
      _ = (Real.sqrt (w p.1) : ℂ) * (V p.1 a p.2 : ℂ)
            * ((Real.sqrt (w p.1) : ℂ) * (V p.1 b p.2 : ℂ)) := by ring
  rw [hsum]
  exact r328_gramT_pos _ f

end CharacterBridge

end TimeReflection

end
