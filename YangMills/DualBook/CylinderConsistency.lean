/-
  R333 — THE CYLINDER CONSISTENCY (THE SECOND INFINITE-VOLUME STONE).

  The card R332 named at its close: "the next card this one names: the
  CYLINDER CONSISTENCY — the agreement of the slice forms under the
  torus embeddings, the second stone of the infinite-volume limit."
  This is that card, in its most irreducible form.

  THE IRREDUCIBLE CUT: R332 made the bounds uniform in the volume — one
  bracket serving every torus. The infinite-volume limit needs more
  than uniform bounds: the family must be CONSISTENT. An observable
  lives on a cylinder (a small torus embedded in every big one); its
  slice form must not depend on which volume the assembly reads it at.
  Three facts make the consistency honest, and all three are pure
  retraction algebra:

  1. THE PLAQUETTE FACTORIZATION. A cylinder-pulled field's plaquette
     factors through the small torus AT EVERY SITE: the only law the
     factorization consumes is that the cylinder projection commutes
     with the lattice shift (`proj_shift`). The reflected field
     factorizes the same way (`proj_reflT`, `proj_reflS`): the OS
     covariant reflection commutes with the pullback, so the spatial
     assembly's reflected plaquettes factor too.

  2. THE IMAGE-SUPPORTED REINDEXING LAW. The embedded copy of the small
     torus is a bijective retract of the big one (`retraction`): a
     function supported exactly on the embedded copy sums over the big
     torus to the SAME sum over the small one. No fiber counting, no
     finite-field arithmetic — the retraction IS the reindexing.

  3. THE FORM AGREEMENT. Lifting the observable through the cylinder
     (coefficients `d x' = if C.e (C.proj x') = x' then c (C.proj x')
     else 0` — the image-supported lift) and pulling the field back
     through the projection, the assembled slice form at the BIG
     volume EQUALS the slice form at the small volume, term for term,
     in BOTH planes (R330's spatial, R331's mixed). The lift also
     preserves the coefficients' l^1 budget exactly, so R332's
     uniform bracket serves the whole cylinder family at every volume
     — the two stones LOCK (`r333_cylinder_uniform_bracket`).

  THE CYLINDER INTERFACE: the torus embedding is carried as an
  explicit structure — a section `e` (the small torus embedded in the
  big one), a retraction `proj` (the cylinder projection), and the
  three commutation laws the assemblies see. The law of this card is
  embedding-agnostic; the CONCRETE witness (L divides L', the
  mod-L reduction and its section in `ZMod L`) is the next card named
  below — the preflight verifies the concrete maps numerically at
  L = 2, L' = 4, 6 and L = 3, L' = 6 this window.

  THE HONEST BORDER (the design's corpses, named):
  - THE SUPPORT CONDITION IS NECESSARY: a fiber-constant lift
    (coefficients c ∘ proj everywhere, not image-supported) disagrees
    by the fiber-count factor — the preflight's support tooth bites
    at exactly (L'/L)^8.
  - THE RETRACTION IS NECESSARY: without `proj (e x) = x` the
    reindexing law is false — the preflight's retraction tooth bites
    on a twisted section.
  - THE SHIFT LAW IS NECESSARY: a projection that fails the shift
    commutation breaks the plaquette factorization — the preflight's
    shift tooth bites on a wrapped projection.
  - THIS CARD IS THE SECOND STONE ONLY. It does NOT claim the
    infinite-volume limit itself: no fiber-count arithmetic, no
    tightness, no OS reconstruction, no Balaban RG. The concrete
    `ZMod L ∣ L'` witness of the cylinder interface is the NEXT card
    this one names: THE CONCRETE CYLINDER — `ZMod.cast` satisfies the
    retraction and the three commutation laws, closing the interface
    on the physical tori.

  Baseline: f7fad60 (R332 green, 147/147, notary 8/8 clean). Target
  148/148. Authoring hygiene carried from R332's Monty rulings:
  complex norm ‖z‖ never real |z| on ℂ, `calc` with `Matrix.mul_assoc`
  for reassociation, `[NeZero L]` wherever `Fintype (Fin 4 → ZMod L)`
  must synthesize, `unfold` + `simp only [↓reduceIte]` for ite mirrors
  (no `if_pos`/`if_neg`).
-/

import YangMills.DualBook.VolumeUniform

noncomputable section
open scoped Classical
namespace CylinderConsistency
open NonabelianWilson TimeReflection WilsonChannel OSAssembly MixedPlane VolumeUniform

local notation "conj" => starRingEnd ℂ

/-! ### 1. The cylinder interface (the torus embedding, abstract) -/

/-- THE CYLINDER MAP: the torus embedding data between two volumes,
in its most irreducible interface. A section `e` (the small torus
embedded in the big one), a retraction `proj` (the cylinder
projection), and the three commutation laws the slice assemblies see:
the lattice shift and the two site reflections. The concrete witness
(`L ∣ L'`, the `ZMod` reduction) is the next card's content; every
law of THIS card is stated against this interface. -/
structure CylinderMap (L L' : ℕ) where
  e : (Fin 4 → ZMod L) → (Fin 4 → ZMod L')
  proj : (Fin 4 → ZMod L') → (Fin 4 → ZMod L)
  retraction : ∀ x : Fin 4 → ZMod L, proj (e x) = x
  proj_shift : ∀ (x' : Fin 4 → ZMod L') (μ : Fin 4),
    proj (shift x' μ) = shift (proj x') μ
  proj_reflT : ∀ x' : Fin 4 → ZMod L', proj (reflT x') = reflT (proj x')
  proj_reflS : ∀ x' : Fin 4 → ZMod L', proj (reflS x') = reflS (proj x')

/-- The section is injective (the retraction splits it). -/
private theorem e_inj333 {L L' : ℕ} (C : CylinderMap L L') :
    Function.Injective C.e := fun a b hab => by
  rw [← C.retraction a, ← C.retraction b, hab]

/-! ### 2. The plaquette factorization (the pullback lemma) -/

/-- THE PULLBACK PLAQUETTE: a cylinder-pulled field's plaquette
factors through the small torus — at EVERY big site, not only the
embedded ones. The only law it consumes is the shift commutation. -/
theorem r333_pullback_plaq {L L' : ℕ} (C : CylinderMap L L') {N : ℕ}
    {U Uinv : (Fin 4 → ZMod L) → Fin 4 → Matrix (Fin N) (Fin N) ℂ}
    (x' : Fin 4 → ZMod L') (μ ν : Fin 4) :
    plaq (fun z => U (C.proj z)) (fun z => Uinv (C.proj z)) x' μ ν
      = plaq U Uinv (C.proj x') μ ν := by
  simp only [plaq, C.proj_shift]

/-- THE PULLBACK ROTATED PLAQUETTE: the corner-rotated plaquette of a
cylinder-pulled field factors through the small torus likewise — the
mixed plane's family has the same factorization. -/
theorem r333_pullback_rot_plaq {L L' : ℕ} (C : CylinderMap L L') {N : ℕ}
    {U Uinv : (Fin 4 → ZMod L) → Fin 4 → Matrix (Fin N) (Fin N) ℂ}
    (x' : Fin 4 → ZMod L') (μ ν : Fin 4) :
    rotPlaq (fun z => U (C.proj z)) (fun z => Uinv (C.proj z)) x' μ ν
      = rotPlaq U Uinv (C.proj x') μ ν := by
  simp only [rotPlaq, C.proj_shift]

/-- The OS covariant reflection of a cylinder-pulled field is the
cylinder pullback of the reflected field (the time link, at the
reflected base). -/
private theorem reflU_pull333 {L L' : ℕ} (C : CylinderMap L L') {N : ℕ}
    {U Uinv : (Fin 4 → ZMod L) → Fin 4 → Matrix (Fin N) (Fin N) ℂ}
    (x' : Fin 4 → ZMod L') (μ : Fin 4) :
    reflU (fun z => U (C.proj z)) (fun z => Uinv (C.proj z)) x' μ
      = reflU U Uinv (C.proj x') μ := by
  by_cases hμ : μ = Fin.last 3
  · rw [hμ]
    unfold reflU
    simp only [↓reduceIte, C.proj_reflS]
  · unfold reflU
    simp only [hμ, ↓reduceIte, C.proj_reflT]

/-- The same factorization for the reflected inverse field. -/
private theorem reflUinv_pull333 {L L' : ℕ} (C : CylinderMap L L') {N : ℕ}
    {U Uinv : (Fin 4 → ZMod L) → Fin 4 → Matrix (Fin N) (Fin N) ℂ}
    (x' : Fin 4 → ZMod L') (μ : Fin 4) :
    reflUinv (fun z => U (C.proj z)) (fun z => Uinv (C.proj z)) x' μ
      = reflUinv U Uinv (C.proj x') μ := by
  by_cases hμ : μ = Fin.last 3
  · rw [hμ]
    unfold reflUinv
    simp only [↓reduceIte, C.proj_reflS]
  · unfold reflUinv
    simp only [hμ, ↓reduceIte, C.proj_reflT]

/-- The reflected pulled field as a function equality (so the plaquette
factorization applies to the spatial assembly's reflected plaquettes). -/
private theorem reflU_pull_fn333 {L L' : ℕ} (C : CylinderMap L L') {N : ℕ}
    {U Uinv : (Fin 4 → ZMod L) → Fin 4 → Matrix (Fin N) (Fin N) ℂ} :
    reflU (fun z => U (C.proj z)) (fun z => Uinv (C.proj z))
      = fun z => reflU U Uinv (C.proj z) := by
  funext z μ
  exact reflU_pull333 C z μ

private theorem reflUinv_pull_fn333 {L L' : ℕ} (C : CylinderMap L L') {N : ℕ}
    {U Uinv : (Fin 4 → ZMod L) → Fin 4 → Matrix (Fin N) (Fin N) ℂ} :
    reflUinv (fun z => U (C.proj z)) (fun z => Uinv (C.proj z))
      = fun z => reflUinv U Uinv (C.proj z) := by
  funext z μ
  exact reflUinv_pull333 C z μ

/-! ### 3. The image-supported reindexing law (the workhorse) -/

/-- THE IMAGE-SUPPORTED REINDEXING LAW: summing an ite-supported
function over the big torus — supported exactly on the embedded copy
of the small one — equals summing the underlying function over the
small torus. The embedded copy is a bijective retract (`retraction`),
so the reindexing IS the retraction — no fiber counting, no
finite-field arithmetic. The workhorse of the cylinder consistency. -/
theorem r333_image_sum {L L' : ℕ} [NeZero L] [NeZero L'] (C : CylinderMap L L')
    {M : Type} [AddCommMonoid M] (F : (Fin 4 → ZMod L) → M) :
    ∑ x' : Fin 4 → ZMod L',
      (if C.e (C.proj x') = x' then F (C.proj x') else 0)
      = ∑ x : Fin 4 → ZMod L, F x := by
  have himg : (Finset.univ.filter (fun x' : Fin 4 → ZMod L' => C.e (C.proj x') = x'))
      = Finset.univ.image C.e := by
    ext x'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hx'
      exact ⟨C.proj x', hx'⟩
    · rintro ⟨a, rfl⟩
      rw [C.retraction a]
  have hoff : ∀ x' ∈ (Finset.univ : Finset (Fin 4 → ZMod L')),
      x' ∉ (Finset.univ.filter (fun x' : Fin 4 → ZMod L' => C.e (C.proj x') = x')) →
      (if C.e (C.proj x') = x' then F (C.proj x') else 0) = 0 := by
    intro x' _ hx'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx'
    simp only [hx', ↓reduceIte]
  have hon : ∀ x' ∈ (Finset.univ.filter (fun x' : Fin 4 → ZMod L' => C.e (C.proj x') = x')),
      (if C.e (C.proj x') = x' then F (C.proj x') else 0) = F (C.proj x') := by
    intro x' hx'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx'
    simp only [hx', ↓reduceIte]
  calc ∑ x' : Fin 4 → ZMod L', (if C.e (C.proj x') = x' then F (C.proj x') else 0)
      = ∑ x' ∈ Finset.univ.filter (fun x' : Fin 4 → ZMod L' => C.e (C.proj x') = x'),
          (if C.e (C.proj x') = x' then F (C.proj x') else 0) :=
        (Finset.sum_subset (Finset.filter_subset _ _) hoff).symm
    _ = ∑ x' ∈ Finset.univ.filter (fun x' : Fin 4 → ZMod L' => C.e (C.proj x') = x'),
          F (C.proj x') :=
        Finset.sum_congr rfl fun x' hx' => hon x' hx'
    _ = ∑ a ∈ Finset.univ.image C.e, F (C.proj a) := by rw [himg]
    _ = ∑ a ∈ Finset.univ, F (C.proj (C.e a)) :=
        Finset.sum_image (fun a _ b _ hab => e_inj333 C hab)
    _ = ∑ a : Fin 4 → ZMod L, F a :=
        Finset.sum_congr rfl fun a _ => by rw [C.retraction a]

/-- The conjugate of an image-supported coefficient is image-supported
(the ite mirrors through `conj`). -/
private theorem conj_ite333 (p : Prop) [inst : Decidable p] (b : ℂ) :
    conj (if p then b else 0) = if p then conj b else 0 := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte]
  · simp only [hp, ↓reduceIte, map_zero]

/-- The pair-lift of the reindexing law: a double sum of
image-supported coefficients against ANY pair kernel on the small
torus reduces to the small double sum. -/
private theorem image_sum_pair333 {L L' : ℕ} [NeZero L] [NeZero L'] (C : CylinderMap L L')
    (f g : (Fin 4 → ZMod L) → ℂ)
    (G : (Fin 4 → ZMod L) → (Fin 4 → ZMod L) → ℂ) :
    (∑ x' : Fin 4 → ZMod L', ∑ y' : Fin 4 → ZMod L',
        (if C.e (C.proj x') = x' then f (C.proj x') else 0)
          * ((if C.e (C.proj y') = y' then g (C.proj y') else 0)
              * G (C.proj x') (C.proj y')))
      = ∑ x : Fin 4 → ZMod L, ∑ y : Fin 4 → ZMod L, f x * (g y * G x y) := by
  have hInner : ∀ x' : Fin 4 → ZMod L',
      (∑ y' : Fin 4 → ZMod L',
        (if C.e (C.proj x') = x' then f (C.proj x') else 0)
          * ((if C.e (C.proj y') = y' then g (C.proj y') else 0)
              * G (C.proj x') (C.proj y')))
      = (if C.e (C.proj x') = x' then f (C.proj x') else 0)
          * ∑ y : Fin 4 → ZMod L, g y * G (C.proj x') y := by
    intro x'
    have hstep : ∀ y' : Fin 4 → ZMod L',
        ((if C.e (C.proj x') = x' then f (C.proj x') else 0)
          * ((if C.e (C.proj y') = y' then g (C.proj y') else 0)
              * G (C.proj x') (C.proj y')))
        = (if C.e (C.proj y') = y'
            then ((if C.e (C.proj x') = x' then f (C.proj x') else 0)
              * (g (C.proj y') * G (C.proj x') (C.proj y')))
            else 0) := by
      intro y'
      by_cases hp : C.e (C.proj y') = y'
      · simp only [hp, ↓reduceIte]
      · simp only [hp, ↓reduceIte, mul_zero, zero_mul]
    rw [Finset.sum_congr rfl (fun y' _ => hstep y'),
      r333_image_sum C (fun y => (if C.e (C.proj x') = x' then f (C.proj x') else 0)
        * (g y * G (C.proj x') y)),
      Finset.mul_sum]
  have hOuter : (∑ x' : Fin 4 → ZMod L',
      (if C.e (C.proj x') = x' then f (C.proj x') else 0)
        * ∑ y : Fin 4 → ZMod L, g y * G (C.proj x') y)
      = ∑ x : Fin 4 → ZMod L, f x * ∑ y : Fin 4 → ZMod L, g y * G x y := by
    have hstep2 : ∀ x' : Fin 4 → ZMod L',
        ((if C.e (C.proj x') = x' then f (C.proj x') else 0)
          * ∑ y : Fin 4 → ZMod L, g y * G (C.proj x') y)
        = (if C.e (C.proj x') = x'
            then f (C.proj x') * ∑ y : Fin 4 → ZMod L, g y * G (C.proj x') y
            else 0) := by
      intro x'
      by_cases hp : C.e (C.proj x') = x'
      · simp only [hp, ↓reduceIte]
      · simp only [hp, ↓reduceIte, zero_mul]
    rw [Finset.sum_congr rfl (fun x' _ => hstep2 x')]
    exact r333_image_sum C (fun x => f x * ∑ y : Fin 4 → ZMod L, g y * G x y)
  rw [Finset.sum_congr rfl (fun x' _ => hInner x'), hOuter]
  simp_rw [Finset.mul_sum]

/-! ### 4. THE NAMED CARD: the agreement of the slice forms -/

/-- THE CYLINDER CONSISTENCY (THE NAMED CARD): for ANY pair kernel on
the small torus, the assembled quadratic form at the BIG volume —
cylinder-pulled plaquette arguments, image-supported lift of the
coefficients — EQUALS the small-volume form, term for term. The lift
preserves the observable exactly (not up to scale): consistency made
syntactic. The spatial and mixed slice forms are the two instances
below; the second stone of the infinite-volume limit. -/
theorem r333_cylinder_form_consistency {L L' : ℕ} [NeZero L] [NeZero L']
    (C : CylinderMap L L')
    (P : (Fin 4 → ZMod L) → (Fin 4 → ZMod L) → ℂ)
    (c : (Fin 4 → ZMod L) → ℂ) :
    (∑ x' : Fin 4 → ZMod L', ∑ y' : Fin 4 → ZMod L',
        conj (if C.e (C.proj x') = x' then c (C.proj x') else 0)
          * ((if C.e (C.proj y') = y' then c (C.proj y') else 0)
              * P (C.proj x') (C.proj y')))
      = ∑ x : Fin 4 → ZMod L, ∑ y : Fin 4 → ZMod L,
          conj (c x) * (c y * P x y) := by
  have h := image_sum_pair333 C (fun x => conj (c x)) c P
  simpa only [conj_ite333] using h

/-- THE CYLINDER BUDGET: the image-supported lift preserves the l^1
budget exactly — the observable is the SAME size at both volumes, so
R332's uniform bracket (which sees only the budget) serves the whole
cylinder family at every volume. -/
theorem r333_cylinder_budget {L L' : ℕ} [NeZero L] [NeZero L'] (C : CylinderMap L L')
    (c : (Fin 4 → ZMod L) → ℂ) :
    ∑ x' : Fin 4 → ZMod L',
      ‖if C.e (C.proj x') = x' then c (C.proj x') else 0‖
      = ∑ x : Fin 4 → ZMod L, ‖c x‖ := by
  have habs : ∀ x' : Fin 4 → ZMod L',
      ‖if C.e (C.proj x') = x' then c (C.proj x') else 0‖
        = if C.e (C.proj x') = x' then ‖c (C.proj x')‖ else 0 := by
    intro x'
    by_cases hp : C.e (C.proj x') = x'
    · simp only [hp, ↓reduceIte]
    · simp only [hp, ↓reduceIte, norm_zero]
  rw [Finset.sum_congr rfl (fun x' _ => habs x')]
  exact r333_image_sum C (fun x => ‖c x‖)

/-- THE SPATIAL INSTANCE: the assembled spatial slice form (R330's
assembly — the REFLECTED field's plaquettes) agrees across the
cylinder: big volume, pulled field, image-supported lift; small
volume, the original observable. The OS covariant reflection
commutes with the pullback, so the reflected plaquettes factor
through the small torus and the named card applies. -/
theorem r333_cylinder_consistency {L L' : ℕ} [NeZero L] [NeZero L']
    (C : CylinderMap L L') {N : ℕ}
    {U Uinv : (Fin 4 → ZMod L) → Fin 4 → Matrix (Fin N) (Fin N) ℂ}
    (t : ℝ) (μ ν : Fin 4) (c : (Fin 4 → ZMod L) → ℂ) :
    (∑ x' : Fin 4 → ZMod L', ∑ y' : Fin 4 → ZMod L',
        conj (if C.e (C.proj x') = x' then c (C.proj x') else 0)
          * ((if C.e (C.proj y') = y' then c (C.proj y') else 0)
              * r329_kernel t
                  (plaq (reflU (fun z => U (C.proj z)) (fun z => Uinv (C.proj z)))
                        (reflUinv (fun z => U (C.proj z)) (fun z => Uinv (C.proj z)))
                        x' μ ν)
                  (plaq (reflU (fun z => U (C.proj z)) (fun z => Uinv (C.proj z)))
                        (reflUinv (fun z => U (C.proj z)) (fun z => Uinv (C.proj z)))
                        y' μ ν))).re
    = (∑ x : Fin 4 → ZMod L, ∑ y : Fin 4 → ZMod L,
        conj (c x) * (c y
          * r329_kernel t
              (plaq (reflU U Uinv) (reflUinv U Uinv) x μ ν)
              (plaq (reflU U Uinv) (reflUinv U Uinv) y μ ν))).re := by
  have h := r333_cylinder_form_consistency C (fun x y => r329_kernel t
      (plaq (reflU U Uinv) (reflUinv U Uinv) x μ ν)
      (plaq (reflU U Uinv) (reflUinv U Uinv) y μ ν)) c
  simp only [reflU_pull_fn333 C, reflUinv_pull_fn333 C, r333_pullback_plaq C] at h ⊢
  exact congrArg Complex.re h

/-- THE MIXED INSTANCE: the assembled mixed-plane slice form (R331's
assembly — the corner-rotated plaquettes, the reflection carried in
the observable itself) agrees across the cylinder the same way: the
mixed observable `c ∘ reflS` lifted through the cylinder, the field
pulled back, the form EQUALS R331's original. -/
theorem r333_cylinder_mixed_consistency {L L' : ℕ} [NeZero L] [NeZero L']
    (C : CylinderMap L L') {N : ℕ}
    {U Uinv : (Fin 4 → ZMod L) → Fin 4 → Matrix (Fin N) (Fin N) ℂ}
    {μ : Fin 4} (t : ℝ) (c : (Fin 4 → ZMod L) → ℂ) :
    (∑ x' : Fin 4 → ZMod L', ∑ y' : Fin 4 → ZMod L',
        conj (if C.e (C.proj x') = x' then c (reflS (C.proj x')) else 0)
          * ((if C.e (C.proj y') = y' then c (reflS (C.proj y')) else 0)
              * r329_kernel t
                  (rotPlaq (fun z => U (C.proj z)) (fun z => Uinv (C.proj z))
                      x' (Fin.last 3) μ)
                  (rotPlaq (fun z => U (C.proj z)) (fun z => Uinv (C.proj z))
                      y' (Fin.last 3) μ))).re
    = (∑ x : Fin 4 → ZMod L, ∑ y : Fin 4 → ZMod L,
        conj (c (reflS x)) * (c (reflS y)
          * r329_kernel t
              (rotPlaq U Uinv x (Fin.last 3) μ)
              (rotPlaq U Uinv y (Fin.last 3) μ))).re := by
  have h := r333_cylinder_form_consistency C (fun x y => r329_kernel t
      (rotPlaq U Uinv x (Fin.last 3) μ) (rotPlaq U Uinv y (Fin.last 3) μ))
      (fun x => c (reflS x))
  simp only [r333_pullback_rot_plaq C] at h ⊢
  exact congrArg Complex.re h

/-! ### 5. The bridge into R332 (the two stones lock) -/

/-- The budget square of a bounded budget (R332's law, carried). -/
private theorem budget_sq333 {S : Type} [Fintype S] (c : S → ℂ) {m : ℝ}
    (hm : 0 ≤ m) (hc : ∑ a : S, ‖c a‖ ≤ m) :
    (∑ a : S, ‖c a‖) ^ 2 ≤ m ^ 2 := by
  have hnn : 0 ≤ ∑ a : S, ‖c a‖ :=
    Finset.sum_nonneg fun a _ => norm_nonneg _
  calc (∑ a : S, ‖c a‖) ^ 2
      = (∑ a : S, ‖c a‖) * (∑ a : S, ‖c a‖) := (pow_two _)
    _ ≤ m * m := mul_le_mul hc hc hnn hm
    _ = m ^ 2 := (pow_two _).symm

/-- THE CYLINDER UNIFORM BRACKET: the cylinder-lifted spatial slice
form at the BIG volume sits inside R332's UNIFORM bracket
`[0, exp(2tN) * m^2]` — the SAME bracket that serves the small one.
The consistency carries the big form onto the small one; R332's
bracket bounds the small one; the budget carries the bound. The two
stones of the infinite-volume limit LOCK: one bracket, one
observable, every volume. Consumes unitarity (as R332 did). -/
theorem r333_cylinder_uniform_bracket {L L' : ℕ} [NeZero L] [NeZero L']
    (C : CylinderMap L L') {N : ℕ}
    {U Uinv : (Fin 4 → ZMod L) → Fin 4 → Matrix (Fin N) (Fin N) ℂ}
    (hUu : ∀ (x : Fin 4 → ZMod L) (μ : Fin 4), U x μ * (U x μ).conjTranspose = 1)
    (hUiu : ∀ (x : Fin 4 → ZMod L) (μ : Fin 4), Uinv x μ * (Uinv x μ).conjTranspose = 1)
    (t : ℝ) (ht : 0 ≤ t) (μ ν : Fin 4)
    (c : (Fin 4 → ZMod L) → ℂ) (m : ℝ) (hm : 0 ≤ m)
    (hc : ∑ x : Fin 4 → ZMod L, ‖c x‖ ≤ m) :
    0 ≤ (∑ x' : Fin 4 → ZMod L', ∑ y' : Fin 4 → ZMod L',
        conj (if C.e (C.proj x') = x' then c (C.proj x') else 0)
          * ((if C.e (C.proj y') = y' then c (C.proj y') else 0)
              * r329_kernel t
                  (plaq (reflU (fun z => U (C.proj z)) (fun z => Uinv (C.proj z)))
                        (reflUinv (fun z => U (C.proj z)) (fun z => Uinv (C.proj z)))
                        x' μ ν)
                  (plaq (reflU (fun z => U (C.proj z)) (fun z => Uinv (C.proj z)))
                        (reflUinv (fun z => U (C.proj z)) (fun z => Uinv (C.proj z)))
                        y' μ ν))).re
    ∧ (∑ x' : Fin 4 → ZMod L', ∑ y' : Fin 4 → ZMod L',
        conj (if C.e (C.proj x') = x' then c (C.proj x') else 0)
          * ((if C.e (C.proj y') = y' then c (C.proj y') else 0)
              * r329_kernel t
                  (plaq (reflU (fun z => U (C.proj z)) (fun z => Uinv (C.proj z)))
                        (reflUinv (fun z => U (C.proj z)) (fun z => Uinv (C.proj z)))
                        x' μ ν)
                  (plaq (reflU (fun z => U (C.proj z)) (fun z => Uinv (C.proj z)))
                        (reflUinv (fun z => U (C.proj z)) (fun z => Uinv (C.proj z)))
                        y' μ ν))).re
      ≤ Real.exp (2 * t * (N : ℝ)) * m ^ 2 := by
  rw [r333_cylinder_consistency C t μ ν c]
  simp_rw [← mul_assoc]
  have hb := r332_spatial_bracket hUu hUiu t ht μ ν c
  exact ⟨hb.1, le_trans hb.2
    (mul_le_mul_of_nonneg_left (budget_sq333 c hm hc) (Real.exp_nonneg _))⟩

end CylinderConsistency
end
