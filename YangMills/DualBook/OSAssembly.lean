/-
  R330 — THE OS REFLECTION-POSITIVITY ASSEMBLY (THE FINITE CARD).

  The card R329 named at its close: "the reflection-positivity ASSEMBLY
  (R328's `r328_action_refl` feeding a slice-kernel instance of this
  theorem) is the next card." This is that card, in its most irreducible
  form.

  WHAT IS ASSEMBLED (three compositions of the two stones):

  1. THE WEIGHT EQUIVARIANCE — the OS prerequisite made exact:
     `r328_action_refl` (the time-reflection invariance of the
     nonabelian Wilson action) passes through the exponential, so the
     Boltzmann weight of the periodic hypercube is reflection-invariant
     for unitary links (`r330_weight_refl`). The reflection is a
     symmetry of the MEASURE, the fact the OS pairing presupposes.

  2. THE SLICE-KERNEL INSTANCES — `r329_os_pos` applied where the
     matrix family is a PLAQUETTE FAMILY of the field: the OS quadratic
     form of the single-plaquette kernel over any indexed family of
     plaquette slots is nonnegative, for the original field
     (`r330_os_slice_pos`) and for the reflected field
     (`r330_os_refl_slice_pos`). No unitarity is consumed: the channel
     expansion is a Gram form for arbitrary complex matrices, and the
     reflected field is an honest link field by `r328_refl_pair`.

  3. THE SPATIAL-PLANE REDUCTION — the assembly proper: for the spatial
     planes the R328 seam is MATRIX-EXACT
     (`r328_reflU_plaq_spatial`, no unitarity), so the reflected
     field's OS slice form IS the original field's OS slice form in
     reflection coordinates — the pullback of the positive Gram form
     through the site involution (`r330_slice_pullback`, pure algebra,
     then `r330_os_assembly`). The positivity of the reflected form is
     not re-proven: it is the SAME `r329_os_pos` instance, reindexed.

  THE HONEST BORDER (unchanged caveats, named precisely):
  - OS reflection positivity is NOT claimed whole. This card assembles
    the weight equivariance, the slice-kernel positivity, and the
    spatial-plane reduction. The MIXED-plane product-level equivariance
    (kernel products of reflected plaquettes against original
    plaquettes; R328's mixed seams are trace-level for single
    plaquettes) is the NEXT card, not claimed here.
  - The bare reflection-paired kernel form
    (a ↦ K(t, θP_a, P_b) with two different families) is NOT
    positive in general and is deliberately NOT stated: OS positivity
    is a statement about the measure-equivariant pairing, which is why
    the assembly runs through the weight equivariance (1) and the
    same-family Gram instances (2), never through a mixed pairing.
  - Infinite volume remains a standing caveat since R324.
-/

import YangMills.DualBook.WilsonChannel

noncomputable section
namespace OSAssembly
open NonabelianWilson TimeReflection WilsonChannel

local notation "conj" => starRingEnd ℂ

/-! ### 1. The weight equivariance (the r328_action_refl feed) -/

/-- THE OS PREREQUISITE, EXACT: the Boltzmann weight of the periodic
hypercube is invariant under the OS time reflection, for unitary
links — `r328_action_refl` read at the exponential. -/

theorem r330_weight_refl {L : ℕ} [NeZero L] {N : ℕ}
    {U Uinv : (Fin 4 → ZMod L) → Fin 4 → Matrix (Fin N) (Fin N) ℂ}
    (hU : ∀ (x : Fin 4 → ZMod L) (μ : Fin 4), U x μ * Uinv x μ = 1)
    (hUi : ∀ (x : Fin 4 → ZMod L) (μ : Fin 4), Uinv x μ * U x μ = 1)
    (hUu : ∀ (x : Fin 4 → ZMod L) (μ : Fin 4), U x μ * (U x μ).conjTranspose = 1)
    (hUiu : ∀ (x : Fin 4 → ZMod L) (μ : Fin 4), Uinv x μ * (Uinv x μ).conjTranspose = 1)
    (β : ℝ) :
    Real.exp (-(action (reflU U Uinv) (reflUinv U Uinv) β))
      = Real.exp (-(action U Uinv β)) := by
  rw [← r328_action_refl hU hUi hUu hUiu β]

/-! ### 2. The slice-kernel instances (the r329_os_pos feed) -/

/-- THE SLICE-KERNEL INSTANCE, ORIGINAL FIELD: the OS quadratic form
of the single-plaquette kernel over any indexed family of plaquette
slots is nonnegative. No unitarity; the plaquette family is the matrix
family of `r329_os_pos`. -/

theorem r330_os_slice_pos {L : ℕ} [NeZero L] {N : ℕ} {I : Type} [Fintype I]
    {U Uinv : (Fin 4 → ZMod L) → Fin 4 → Matrix (Fin N) (Fin N) ℂ}
    (t : ℝ) (ht : 0 ≤ t)
    (x : I → (Fin 4 → ZMod L)) (μp : I → Fin 4) (νp : I → Fin 4)
    (c : I → ℂ) :
    0 ≤ (∑ a : I, ∑ b : I,
        conj (c a) * c b
          * r329_kernel t (plaq U Uinv (x a) (μp a) (νp a))
              (plaq U Uinv (x b) (μp b) (νp b))).re :=
  r329_os_pos t ht c (fun a => plaq U Uinv (x a) (μp a) (νp a))

/-- THE SLICE-KERNEL INSTANCE, REFLECTED FIELD: the same positivity for
the time-reflected field's plaquette family. No unitarity is consumed;
the reflected field is an honest link pair by `r328_refl_pair`. -/

theorem r330_os_refl_slice_pos {L : ℕ} [NeZero L] {N : ℕ} {I : Type} [Fintype I]
    {U Uinv : (Fin 4 → ZMod L) → Fin 4 → Matrix (Fin N) (Fin N) ℂ}
    (t : ℝ) (ht : 0 ≤ t)
    (x : I → (Fin 4 → ZMod L)) (μp : I → Fin 4) (νp : I → Fin 4)
    (c : I → ℂ) :
    0 ≤ (∑ a : I, ∑ b : I,
        conj (c a) * c b
          * r329_kernel t
              (plaq (reflU U Uinv) (reflUinv U Uinv) (x a) (μp a) (νp a))
              (plaq (reflU U Uinv) (reflUinv U Uinv) (x b) (μp b) (νp b))).re :=
  r329_os_pos t ht c
    (fun a => plaq (reflU U Uinv) (reflUinv U Uinv) (x a) (μp a) (νp a))

/-! ### 3. The spatial-plane reduction (the assembly proper) -/

/-- The site involution as an equivalence (the R328 reflection, rebuilt
here so no private lemma of `TimeReflection` rides this module). -/

private theorem reflT_invol330 {L : ℕ} (x : Fin 4 → ZMod L) :
    reflT (reflT x) = x := by
  funext k
  unfold reflT
  by_cases hk : k = Fin.last 3
  · subst hk; simp only [↓reduceIte, neg_neg]
  · simp only [hk, ↓reduceIte]

private def reflTEquiv {L : ℕ} : (Fin 4 → ZMod L) ≃ (Fin 4 → ZMod L) where
  toFun := reflT
  invFun := reflT
  left_inv := reflT_invol330
  right_inv := reflT_invol330

/-- THE PULLBACK LEMMA (pure algebra, no lattice): the Gram-kernel
quadratic form of a family reindexed by an involution IS the same form
with the coefficients pulled back through the involution. Reflection
coordinates change nothing but the labels. -/

theorem r330_slice_pullback {I : Type} [Fintype I] (ρ : I ≃ I) {N : ℕ}
    (t : ℝ) (P : I → Matrix (Fin N) (Fin N) ℂ) (c : I → ℂ) :
    ∑ a : I, ∑ b : I, conj (c a) * c b * r329_kernel t (P (ρ a)) (P (ρ b))
      = ∑ a : I, ∑ b : I,
          conj (c (ρ.symm a)) * c (ρ.symm b) * r329_kernel t (P a) (P b) := by
  rw [← Fintype.sum_prod_type
      (f := fun p : I × I => conj (c p.1) * c p.2 * r329_kernel t (P (ρ p.1)) (P (ρ p.2))),
      ← Fintype.sum_prod_type
      (f := fun p : I × I =>
        conj (c (ρ.symm p.1)) * c (ρ.symm p.2) * r329_kernel t (P p.1) (P p.2))]
  exact Fintype.sum_equiv (Equiv.prodCongr ρ ρ) _ _ fun p => by
    simp

/-- THE OS REFLECTION-POSITIVITY ASSEMBLY, SPATIAL PLANES: for any link
field (NO unitarity — the spatial seam is a pure relabeling), the OS
slice quadratic form of the REFLECTED field is nonnegative — because
by `r328_reflU_plaq_spatial` it is the original field's form in
reflection coordinates, and by the pullback lemma that is `r329_os_pos`
with pulled-back coefficients. The two stones compose: R328's seam
feeds R329's Gram positivity. -/

theorem r330_os_assembly {L : ℕ} [NeZero L] {N : ℕ}
    {U Uinv : (Fin 4 → ZMod L) → Fin 4 → Matrix (Fin N) (Fin N) ℂ}
    (t : ℝ) (ht : 0 ≤ t)
    {μ ν : Fin 4} (hμ : μ ≠ Fin.last 3) (hν : ν ≠ Fin.last 3)
    (c : (Fin 4 → ZMod L) → ℂ) :
    0 ≤ (∑ x : Fin 4 → ZMod L, ∑ y : Fin 4 → ZMod L,
        conj (c x) * c y
          * r329_kernel t
              (plaq (reflU U Uinv) (reflUinv U Uinv) x μ ν)
              (plaq (reflU U Uinv) (reflUinv U Uinv) y μ ν)).re := by
  have h1 : ∀ x : Fin 4 → ZMod L,
      plaq (reflU U Uinv) (reflUinv U Uinv) x μ ν
        = plaq U Uinv (reflT x) μ ν :=
    fun x => r328_reflU_plaq_spatial U Uinv x hμ hν
  have hA : (∑ x : Fin 4 → ZMod L, ∑ y : Fin 4 → ZMod L,
        conj (c x) * c y
          * r329_kernel t
              (plaq (reflU U Uinv) (reflUinv U Uinv) x μ ν)
              (plaq (reflU U Uinv) (reflUinv U Uinv) y μ ν))
      = ∑ x : Fin 4 → ZMod L, ∑ y : Fin 4 → ZMod L,
          conj (c x) * c y
            * r329_kernel t (plaq U Uinv (reflT x) μ ν)
                (plaq U Uinv (reflT y) μ ν) := by
    simp only [h1]
  have hB : (∑ x : Fin 4 → ZMod L, ∑ y : Fin 4 → ZMod L,
        conj (c x) * c y
          * r329_kernel t (plaq U Uinv (reflT x) μ ν)
              (plaq U Uinv (reflT y) μ ν))
      = ∑ x : Fin 4 → ZMod L, ∑ y : Fin 4 → ZMod L,
          conj (c (reflT x)) * c (reflT y)
            * r329_kernel t (plaq U Uinv x μ ν) (plaq U Uinv y μ ν) :=
    r330_slice_pullback reflTEquiv t (fun z => plaq U Uinv z μ ν) c
  rw [hA, hB]
  exact r329_os_pos t ht (fun z => c (reflT z)) (fun z => plaq U Uinv z μ ν)

end OSAssembly
end
