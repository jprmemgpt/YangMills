/-
  R331 — THE MIXED-PLANE PRODUCT-LEVEL EQUIVARIANCE.

  The card R330 named at its close: "the MIXED-plane product-level
  equivariance (kernel products of reflected plaquettes against
  original plaquettes; R328's mixed seams are trace-level for single
  plaquettes) is the NEXT card." This is that card, in its most
  irreducible form.

  THE IRREDUCIBLE CUT: R328's mixed seam moves only the TRACE of a
  single plaquette — the trace forgives where the loop starts. The
  kernel reads PRODUCTS — a reflected plaquette against an original
  one — and a product does not forgive the corner. The reflected
  mixed plaquette is not an original plaquette: it is the original
  mixed plaquette READ FROM THE NEXT CORNER, at the reflected link
  base, with the plane orientation swapped. This card makes the
  CORNER ROTATION a matrix-exact identity (`r331_mixed_product_seam`,
  no unitarity) and follows it through the kernel, in four steps:

  1. THE CORNER-ROTATED PLAQUETTE (`rotPlaq`): the same Wilson loop
     read from the next corner. Its trace equals the plaquette's
     trace (`r331_rot_trace`), so the product seam IMPLIES R328's
     trace seam (`r331_mixed_trace_upgrade`) — the upgrade honest:
     the trace-level stone is the product-level stone's shadow.

  2. THE KERNEL PRODUCT EQUIVARIANCE (`r331_kernel_product_equiv`):
     the kernel product of a reflected mixed plaquette against ANY
     original-family matrix equals the kernel product of the
     corner-rotated original plaquette — the reflection leaves the
     kernel through original-field objects, at the product level.

  3. THE MIXED-FORM EQUIVARIANCE (`r331_mixed_form_equiv`): the OS
     mixed-plane slice form of the REFLECTED field IS the original
     field's corner-rotated mixed slice form in reflection
     coordinates — the seam under the sums, then the R330 pullback
     through the link-base involution `reflS`.

  4. THE MIXED-PLANE ASSEMBLY (`r331_mixed_assembly`): the OS slice
     form of the original field's corner-rotated mixed plaquettes,
     with reflection-pulled coefficients, is nonnegative — the
     reflected field's Gram positivity (R330's reflected slice
     instance) transferred to the original field at the mixed plane.
     R330's assembly covered the spatial planes; this card covers
     the mixed ones.

  THE HONEST BORDER (the design's corpses, named):
  - The TERM-BY-TERM rotation identity is FALSE: the corner-rotated
    plaquette's trace against a generic attached matrix M differs
    from the original's — the corner moves inside a product and the
    trace forgives only single loops. The equivariance therefore
    runs through same-family forms (step 3), never through attached
    factors.
  - The BARE CROSS FORM — the corner-rotated family against the
    plain plaquette family under one Gram sum — is NOT claimed
    positive and is deliberately NOT stated: it is the OS θ-pairing
    shape, and OS positivity lives in the measure-equivariant
    pairing (R330's weight equivariance), never in a bare mixed
    pairing. R330's border stands unchanged.
  - In the abelian case (1×1 links) the corner rotation is exact —
    scalars commute — so the mixed seam is a pure relabeling there;
    this card's content is genuinely nonabelian.
  - OS reflection positivity is NOT claimed whole. Infinite volume
    remains a standing caveat since R324; the Balaban RG / continuum
    bridge remains a standing card. The next card this one names:
    the volume-uniform OS bound — uniformity in L of the assembled
    slice positivity, the first stone of the infinite-volume limit.

  Baseline: 01aefbf (145/145 green, notary 5/5 clean). Target 146/146.
-/

import YangMills.DualBook.OSAssembly

noncomputable section
namespace MixedPlane
open NonabelianWilson TimeReflection WilsonChannel OSAssembly

local notation "conj" => starRingEnd ℂ

/-! ### The private factor mirror (R328's own internals, rebuilt here
so no private lemma of `TimeReflection` rides this module — the R330
precedent, `reflT_invol330`, followed verbatim). -/

private theorem reflU_spatial331 {L : ℕ} {N : ℕ}
    (U Uinv : (Fin 4 → ZMod L) → Fin 4 → Matrix (Fin N) (Fin N) ℂ)
    (x : Fin 4 → ZMod L) {μ : Fin 4} (hμ : μ ≠ Fin.last 3) :
    reflU U Uinv x μ = U (reflT x) μ := by
  simp only [reflU, hμ, ↓reduceIte]

private theorem reflU_last331 {L : ℕ} {N : ℕ}
    (U Uinv : (Fin 4 → ZMod L) → Fin 4 → Matrix (Fin N) (Fin N) ℂ)
    (x : Fin 4 → ZMod L) :
    reflU U Uinv x (Fin.last 3) = Uinv (reflS x) (Fin.last 3) := by
  simp only [reflU, ↓reduceIte]

private theorem reflUinv_spatial331 {L : ℕ} {N : ℕ}
    (U Uinv : (Fin 4 → ZMod L) → Fin 4 → Matrix (Fin N) (Fin N) ℂ)
    (x : Fin 4 → ZMod L) {μ : Fin 4} (hμ : μ ≠ Fin.last 3) :
    reflUinv U Uinv x μ = Uinv (reflT x) μ := by
  simp only [reflUinv, hμ, ↓reduceIte]

private theorem reflUinv_last331 {L : ℕ} {N : ℕ}
    (U Uinv : (Fin 4 → ZMod L) → Fin 4 → Matrix (Fin N) (Fin N) ℂ)
    (x : Fin 4 → ZMod L) :
    reflUinv U Uinv x (Fin.last 3) = U (reflS x) (Fin.last 3) := by
  simp only [reflUinv, ↓reduceIte]

private theorem reflS_shift_spatial331 {L : ℕ} (x : Fin 4 → ZMod L) {μ : Fin 4}
    (hμ : μ ≠ Fin.last 3) : reflS (shift x μ) = shift (reflS x) μ := by
  funext k
  unfold reflS shift
  by_cases hk : k = Fin.last 3
  · subst hk; simp only [↓reduceIte, hμ.symm]
  · by_cases hkm : k = μ
    · subst hkm; simp only [↓reduceIte, hμ]
    · simp only [↓reduceIte, hk, hkm]

private theorem reflT_shift_last331 {L : ℕ} (x : Fin 4 → ZMod L) :
    reflT (shift x (Fin.last 3)) = reflS x := by
  funext k
  unfold reflT reflS shift
  by_cases hk : k = Fin.last 3
  · subst hk; simp only [↓reduceIte]
  · simp only [↓reduceIte, hk]

private theorem reflS_shift_last331 {L : ℕ} (x : Fin 4 → ZMod L) :
    shift (reflS x) (Fin.last 3) = reflT x := by
  funext k
  unfold reflT reflS shift
  by_cases hk : k = Fin.last 3
  · subst hk; simp only [↓reduceIte]; ring
  · simp only [↓reduceIte, hk]

private theorem reflT_shift'331 {L : ℕ} (x : Fin 4 → ZMod L) :
    reflT x = shift (reflS x) (Fin.last 3) :=
  (reflS_shift_last331 x).symm

private theorem reflS_invol331 {L : ℕ} (x : Fin 4 → ZMod L) :
    reflS (reflS x) = x := by
  funext k
  unfold reflS
  by_cases hk : k = Fin.last 3
  · subst hk; simp only [↓reduceIte]; ring
  · simp only [hk, ↓reduceIte]

private def reflSEquiv331 {L : ℕ} : (Fin 4 → ZMod L) ≃ (Fin 4 → ZMod L) where
  toFun := reflS
  invFun := reflS
  left_inv := reflS_invol331
  right_inv := reflS_invol331

private theorem trace4_cycle331 {N : ℕ} (a b c d : Matrix (Fin N) (Fin N) ℂ) :
    (a * b * c * d).trace = (d * a * b * c).trace := by
  have h : d * a * b * c = d * (a * b * c) := by
    rw [Matrix.mul_assoc d a b, Matrix.mul_assoc d (a * b) c]
  rw [h, Matrix.trace_mul_comm (a * b * c) d]

/-! ### 1. The corner-rotated plaquette -/

/-- The plaquette read from the next corner: the same Wilson loop,
started one factor later. -/

def rotPlaq {L : ℕ} {N : ℕ}
    (U Uinv : (Fin 4 → ZMod L) → Fin 4 → Matrix (Fin N) (Fin N) ℂ)
    (x : Fin 4 → ZMod L) (μ ν : Fin 4) : Matrix (Fin N) (Fin N) ℂ :=
  U (shift x μ) ν * Uinv (shift x ν) μ * Uinv x ν * U x μ

/-- The corner rotation moves only the trace's starting corner. -/

theorem r331_rot_trace {L : ℕ} {N : ℕ}
    (U Uinv : (Fin 4 → ZMod L) → Fin 4 → Matrix (Fin N) (Fin N) ℂ)
    (x : Fin 4 → ZMod L) (μ ν : Fin 4) :
    (rotPlaq U Uinv x μ ν).trace = (plaq U Uinv x μ ν).trace :=
  trace4_cycle331 (U (shift x μ) ν) (Uinv (shift x ν) μ) (Uinv x ν) (U x μ)

/-! ### 2. The product-level mixed seam (the R328 upgrade) -/

/-- THE PRODUCT-LEVEL MIXED SEAM (matrix-exact, no unitarity): the
reflected mixed plaquette IS the original field's corner-rotated
mixed plaquette at the reflected link base, with the plane
orientation swapped. R328 moved this plaquette's TRACE; the matrix
itself is the corner rotation. -/

theorem r331_mixed_product_seam {L : ℕ} {N : ℕ}
    (U Uinv : (Fin 4 → ZMod L) → Fin 4 → Matrix (Fin N) (Fin N) ℂ)
    (x : Fin 4 → ZMod L) {μ : Fin 4} (hμ : μ ≠ Fin.last 3) :
    plaq (reflU U Uinv) (reflUinv U Uinv) x μ (Fin.last 3)
      = rotPlaq U Uinv (reflS x) (Fin.last 3) μ := by
  simp only [plaq,
    reflU_spatial331 U Uinv x hμ,
    reflU_last331 U Uinv (shift x μ),
    reflUinv_spatial331 U Uinv (shift x (Fin.last 3)) hμ,
    reflUinv_last331 U Uinv x,
    reflT_shift_last331 x, reflS_shift_spatial331 x hμ]
  rw [reflT_shift'331 x]
  rfl

/-- The upgrade is honest: the product seam implies R328's trace seam
(`r328_reflU_plaq_mixed_trace`) — the trace-level stone is the
product-level stone's shadow. -/

theorem r331_mixed_trace_upgrade {L : ℕ} {N : ℕ}
    (U Uinv : (Fin 4 → ZMod L) → Fin 4 → Matrix (Fin N) (Fin N) ℂ)
    (x : Fin 4 → ZMod L) {μ : Fin 4} (hμ : μ ≠ Fin.last 3) :
    (plaq (reflU U Uinv) (reflUinv U Uinv) x μ (Fin.last 3)).trace
      = (plaq U Uinv (reflS x) (Fin.last 3) μ).trace := by
  rw [r331_mixed_product_seam U Uinv x hμ, r331_rot_trace]

/-! ### 3. The kernel product equivariance -/

/-- THE KERNEL PRODUCT EQUIVARIANCE: the kernel product of a
reflected mixed plaquette against ANY original-family matrix equals
the kernel product of the corner-rotated original plaquette — the
reflection leaves the kernel through original-field objects, at the
product level. (The bare cross FORM is not claimed positive — see the
module border; this is the equivariance, not a positivity.) -/

theorem r331_kernel_product_equiv {L : ℕ} {N : ℕ}
    (U Uinv : (Fin 4 → ZMod L) → Fin 4 → Matrix (Fin N) (Fin N) ℂ)
    (x : Fin 4 → ZMod L) {μ : Fin 4} (hμ : μ ≠ Fin.last 3)
    (t : ℝ) (M : Matrix (Fin N) (Fin N) ℂ) :
    r329_kernel t (plaq (reflU U Uinv) (reflUinv U Uinv) x μ (Fin.last 3)) M
      = r329_kernel t (rotPlaq U Uinv (reflS x) (Fin.last 3) μ) M := by
  rw [r331_mixed_product_seam U Uinv x hμ]

/-! ### 4. The mixed-form equivariance and the mixed-plane assembly -/

/-- THE MIXED-FORM EQUIVARIANCE: the OS mixed-plane slice form of the
REFLECTED field IS the original field's corner-rotated mixed slice
form in reflection coordinates — the seam under the sums, then the
pullback through the link-base involution. -/

theorem r331_mixed_form_equiv {L : ℕ} [NeZero L] {N : ℕ}
    (U Uinv : (Fin 4 → ZMod L) → Fin 4 → Matrix (Fin N) (Fin N) ℂ)
    {μ : Fin 4} (hμ : μ ≠ Fin.last 3)
    (t : ℝ) (c : (Fin 4 → ZMod L) → ℂ) :
    (∑ x : Fin 4 → ZMod L, ∑ y : Fin 4 → ZMod L,
        conj (c x) * c y
          * r329_kernel t
              (plaq (reflU U Uinv) (reflUinv U Uinv) x μ (Fin.last 3))
              (plaq (reflU U Uinv) (reflUinv U Uinv) y μ (Fin.last 3)))
      = ∑ x : Fin 4 → ZMod L, ∑ y : Fin 4 → ZMod L,
          conj (c (reflS x)) * c (reflS y)
            * r329_kernel t
                (rotPlaq U Uinv x (Fin.last 3) μ)
                (rotPlaq U Uinv y (Fin.last 3) μ) := by
  have h1 : ∀ z : Fin 4 → ZMod L,
      plaq (reflU U Uinv) (reflUinv U Uinv) z μ (Fin.last 3)
        = rotPlaq U Uinv (reflS z) (Fin.last 3) μ :=
    fun z => r331_mixed_product_seam U Uinv z hμ
  have hA : (∑ x : Fin 4 → ZMod L, ∑ y : Fin 4 → ZMod L,
        conj (c x) * c y
          * r329_kernel t
              (plaq (reflU U Uinv) (reflUinv U Uinv) x μ (Fin.last 3))
              (plaq (reflU U Uinv) (reflUinv U Uinv) y μ (Fin.last 3)))
      = ∑ x : Fin 4 → ZMod L, ∑ y : Fin 4 → ZMod L,
          conj (c x) * c y
            * r329_kernel t
                (rotPlaq U Uinv (reflS x) (Fin.last 3) μ)
                (rotPlaq U Uinv (reflS y) (Fin.last 3) μ) := by
    simp only [h1]
  have hB : (∑ x : Fin 4 → ZMod L, ∑ y : Fin 4 → ZMod L,
        conj (c x) * c y
          * r329_kernel t
              (rotPlaq U Uinv (reflS x) (Fin.last 3) μ)
              (rotPlaq U Uinv (reflS y) (Fin.last 3) μ))
      = ∑ x : Fin 4 → ZMod L, ∑ y : Fin 4 → ZMod L,
          conj (c (reflS x)) * c (reflS y)
            * r329_kernel t
                (rotPlaq U Uinv x (Fin.last 3) μ)
                (rotPlaq U Uinv y (Fin.last 3) μ) :=
    r330_slice_pullback reflSEquiv331 t
      (fun z => rotPlaq U Uinv z (Fin.last 3) μ) c
  rw [hA, hB]

/-- THE MIXED-PLANE ASSEMBLY: the OS slice form of the original
field's corner-rotated mixed plaquettes, with reflection-pulled
coefficients, is nonnegative — the reflected field's Gram positivity
(R330's reflected slice instance) transferred to the original field
at the mixed plane. R330's assembly covered the spatial planes;
this card covers the mixed ones. No unitarity is consumed anywhere. -/

theorem r331_mixed_assembly {L : ℕ} [NeZero L] {N : ℕ}
    (U Uinv : (Fin 4 → ZMod L) → Fin 4 → Matrix (Fin N) (Fin N) ℂ)
    {μ : Fin 4} (hμ : μ ≠ Fin.last 3)
    (t : ℝ) (ht : 0 ≤ t) (c : (Fin 4 → ZMod L) → ℂ) :
    0 ≤ (∑ x : Fin 4 → ZMod L, ∑ y : Fin 4 → ZMod L,
        conj (c (reflS x)) * c (reflS y)
          * r329_kernel t
              (rotPlaq U Uinv x (Fin.last 3) μ)
              (rotPlaq U Uinv y (Fin.last 3) μ)).re := by
  rw [← r331_mixed_form_equiv U Uinv hμ t c]
  exact r330_os_refl_slice_pos t ht (fun a => a) (fun _ => μ) (fun _ => Fin.last 3) c

end MixedPlane
end
