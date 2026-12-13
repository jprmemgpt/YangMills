/-
  R334 — THE CONCRETE CYLINDER (THE THIRD INFINITE-VOLUME STONE).

  The card R333 named at its close: "the CONCRETE `ZMod L ∣ L'` witness of
  the cylinder interface is the NEXT card this one names: THE CONCRETE
  CYLINDER — `ZMod.cast` satisfies the retraction and the three
  commutation laws, closing the interface on the physical tori."
  This is that card, in its most irreducible form.

  THE IRREDUCIBLE CUT: R333 made the consistency law embedding-agnostic —
  every theorem stated against the `CylinderMap` interface alone. This
  card builds the interface's concrete witness: the small torus `ZMod L`
  embedded in the big one `ZMod L'` whenever `L ∣ L'`, by the
  representative section (`ZMod.val`, which lands in `[0, L)` inside
  `[0, L')` and so never wraps) and the canonical retraction
  (`ZMod.cast`, reduction modulo `L`). Four coordinatewise laws make it
  a cylinder, and all four are ring-homomorphism algebra:

  1. THE RETRACTION. Reduction after embedding is the identity — a
     coordinate read in the big torus and sent home is the coordinate
     it was, because the representative never wrapped on the way in.
  2. THE SHIFT COMMUTATION. Reduction commutes with the unit step:
     reducing after a shift is shifting after reducing (`cast` is
     additive and `cast 1 = 1`).
  3. THE TIME-REFLECTION COMMUTATION. Reduction commutes with the
     time-site involution (`cast` respects negation).
  4. THE LINK-BASE REFLECTION COMMUTATION. Reduction commutes with
     the `-t-1` reflection (negation and the unit step together).

  THE CLOSURE: with the four laws the structure assembles
  (`zmodCylinderMap : CylinderMap L L'`), and every R333 theorem
  instantiates on the physical tori — the form consistency, the
  budget, the spatial and mixed slice agreements, and the uniform
  bracket, each restated below with the concrete maps spelled out.
  The cylinder family is no longer abstract: the infinite-volume
  limit now runs on the actual nested tori the preflights have been
  watching since R333's cases (2,4), (2,6), (3,6).

  THE TOWER: cylinders compose — the composite of `L ∣ L'` and
  `L' ∣ L''` cylinders is a `L ∣ L''` cylinder, by pure retraction
  algebra with no ZMod fact entering (`cylinderComp`). Any chain of
  divisibilities is therefore a cylinder family (`zmodCylinderTower`),
  the backbone the infinite-volume limit climbs.

  THE HONEST BORDER (the design's corpses, named):
  - THE DIVISIBILITY IS NECESSARY: for `L ∤ L'` the representative
    section followed by the value reduction holds the retraction on
    representatives but BREAKS the commutation laws (the preflight's
    non-divisible tooth bites at (2,3): shift and reflection
    violations on the natural candidate; representatives alone do
    not save it).
  - THE SECTION MUST BE THE REPRESENTATIVE ONE: an offset section
    breaks the retraction at every site (T2: 16/16).
  - THE PROJECTION MUST BE THE CANONICAL REDUCTION: a time-offset
    reduction breaks the retraction and both reflections while the
    shift survives (T3: a constant offset commutes with the shift —
    the tooth that names exactly the laws it breaks; it cannot bite
    at L = 2, where an offset coincides with negation mod 2).
  - THIS CARD IS THE THIRD STONE ONLY. It does NOT claim the
    infinite-volume limit itself: no fiber counting, no tightness,
    no OS reconstruction, no Balaban RG. Those stones stay named in
    the tracker.

  Baseline: 76a56a3 (R333 green, 148/148, notary 8/8 clean). Target
  149/149. Authoring hygiene carried from R332/R333's Monty rulings:
  complex norm ‖z‖ never real |z| on ℂ, `[NeZero L]` wherever
  `Fintype (Fin 4 → ZMod L)` must synthesize, `by_cases` +
  `simp only [h, ↓reduceIte]` for ite splits (no `if_pos`/`if_neg`),
  `funext` for all pointwise laws.
-/

import YangMills.DualBook.CylinderConsistency

noncomputable section
open scoped Classical
namespace CylinderZMod
open NonabelianWilson TimeReflection WilsonChannel OSAssembly MixedPlane VolumeUniform
open CylinderConsistency

local notation "conj" => starRingEnd ℂ

/-! ### 1. The concrete maps (the representative section, the canonical reduction) -/

/-- THE PHYSICAL EMBEDDING: each coordinate rides its representative
`ZMod.val ∈ [0, L)`, which sits inside `[0, L')` when `L ∣ L'` — the
small torus embedded in the big one without wrapping. -/
def zmodE {L L' : ℕ} [NeZero L] (x : Fin 4 → ZMod L) : Fin 4 → ZMod L' :=
  fun k => ((x k).val : ZMod L')

/-- THE PHYSICAL REDUCTION: the canonical `ZMod.cast`, coordinatewise. -/
def zmodProj {L L' : ℕ} [NeZero L] [NeZero L'] [Fact (L ∣ L')] :
    (Fin 4 → ZMod L') → (Fin 4 → ZMod L) :=
  fun y k => ZMod.cast (y k)

/-- THE RETRACTION CORE (coordinatewise): the representative never
wraps, so casting the embedded representative back home is the
identity. -/
private theorem cast_val334 {L L' : ℕ} [NeZero L] [NeZero L'] [Fact (L ∣ L')]
    (a : ZMod L) :
    (ZMod.cast ((a.val : ZMod L')) : ZMod L) = a := by
  have h : (ZMod.castHom (Fact.out : L ∣ L') (ZMod L)) (a.val : ZMod L') = a := by
    rw [map_natCast, ZMod.natCast_zmod_val]
  simpa only [ZMod.castHom_apply] using h

/-- THE SHIFT CORE: the reduction respects the unit step. -/
private theorem cast_add_one334 {L L' : ℕ} [NeZero L] [NeZero L'] [Fact (L ∣ L')]
    (b : ZMod L') :
    (ZMod.cast (b + 1) : ZMod L) = (ZMod.cast b : ZMod L) + 1 := by
  have h : (ZMod.castHom (Fact.out : L ∣ L') (ZMod L)) (b + 1)
      = (ZMod.castHom (Fact.out : L ∣ L') (ZMod L)) b + 1 := by
    rw [map_add, map_one]
  simpa only [ZMod.castHom_apply] using h

/-- THE NEGATION CORE: the reduction respects negation. -/
private theorem cast_neg334 {L L' : ℕ} [NeZero L] [NeZero L'] [Fact (L ∣ L')]
    (b : ZMod L') :
    (ZMod.cast (-b) : ZMod L) = -(ZMod.cast b : ZMod L) := by
  have h : (ZMod.castHom (Fact.out : L ∣ L') (ZMod L)) (-b)
      = -(ZMod.castHom (Fact.out : L ∣ L') (ZMod L)) b := by
    rw [map_neg]
  simpa only [ZMod.castHom_apply] using h

/-! ### 2. The four laws (all coordinatewise, all ring-homomorphism algebra) -/

/-- LAW 1, THE RETRACTION: reduce after embed is the identity. -/
theorem r334_zmod_retraction {L L' : ℕ} [NeZero L] [NeZero L'] [Fact (L ∣ L')]
    (x : Fin 4 → ZMod L) :
    zmodProj (L := L) (L' := L') (zmodE (L' := L') x) = x := by
  funext k
  simp only [zmodProj, zmodE]
  exact cast_val334 (x k)

/-- LAW 2, THE SHIFT COMMUTATION: the reduction commutes with the
lattice shift. -/
theorem r334_zmod_proj_shift {L L' : ℕ} [NeZero L] [NeZero L'] [Fact (L ∣ L')]
    (y : Fin 4 → ZMod L') (μ : Fin 4) :
    zmodProj (L := L) (L' := L') (shift y μ) = shift (zmodProj (L := L) (L' := L') y) μ := by
  funext k
  by_cases hk : k = μ
  · simp only [shift, zmodProj, hk, ↓reduceIte]
    exact cast_add_one334 (L := L) (y μ)
  · simp only [shift, zmodProj, hk, ↓reduceIte]

/-- LAW 3, THE TIME-REFLECTION COMMUTATION: the reduction commutes with
the time-site involution. -/
theorem r334_zmod_proj_reflT {L L' : ℕ} [NeZero L] [NeZero L'] [Fact (L ∣ L')]
    (y : Fin 4 → ZMod L') :
    zmodProj (L := L) (L' := L') (reflT y) = reflT (zmodProj (L := L) (L' := L') y) := by
  funext k
  by_cases hk : k = Fin.last 3
  · simp only [reflT, zmodProj, hk, ↓reduceIte]
    exact cast_neg334 (L := L) (y (Fin.last 3))
  · simp only [reflT, zmodProj, hk, ↓reduceIte]

/-- LAW 4, THE LINK-BASE REFLECTION COMMUTATION: the reduction commutes
with the `-t-1` reflection. -/
theorem r334_zmod_proj_reflS {L L' : ℕ} [NeZero L] [NeZero L'] [Fact (L ∣ L')]
    (y : Fin 4 → ZMod L') :
    zmodProj (L := L) (L' := L') (reflS y) = reflS (zmodProj (L := L) (L' := L') y) := by
  funext k
  by_cases hk : k = Fin.last 3
  · simp only [reflS, zmodProj, hk, ↓reduceIte]
    rw [cast_neg334 (L := L), cast_add_one334 (L := L)]
  · simp only [reflS, zmodProj, hk, ↓reduceIte]

/-! ### 3. THE NAMED CARD: the interface closed on the physical tori -/

/-- THE CONCRETE CYLINDER (THE NAMED CARD): the `ZMod L ∣ L'` witness
of the `CylinderMap` interface — the representative section, the
canonical reduction, and the four laws. Every R333 theorem applies to
the physical tori through this structure. -/
def zmodCylinderMap {L L' : ℕ} [NeZero L] [NeZero L'] [Fact (L ∣ L')] :
    CylinderMap L L' where
  e := zmodE
  proj := zmodProj
  retraction := r334_zmod_retraction
  proj_shift := r334_zmod_proj_shift
  proj_reflT := r334_zmod_proj_reflT
  proj_reflS := r334_zmod_proj_reflS

/-- The concrete cylinder from an explicit divisibility witness. -/
def zmodCylinderMapOfDvd {L L' : ℕ} [NeZero L] [NeZero L'] (h : L ∣ L') :
    CylinderMap L L' :=
  @zmodCylinderMap L L' _ _ (Fact.mk h)

/-- The physical section is injective — the retraction splits it, so
the small torus really sits inside the big one. -/
theorem r334_zmod_e_injective {L L' : ℕ} [NeZero L] [NeZero L'] [Fact (L ∣ L')] :
    Function.Injective (zmodE (L := L) (L' := L')) := by
  intro a b hab
  rw [← r334_zmod_retraction (L := L) (L' := L') a,
      ← r334_zmod_retraction (L := L) (L' := L') b, hab]

/-! ### 4. The tower (cylinders compose by pure retraction algebra) -/

/-- THE CYLINDER COMPOSITE: a small torus embedded in a middle one
embedded in a big one is a cylinder straight into the big one. No ZMod
fact enters — pure interface algebra, so the tower law serves every
cylinder family, concrete or abstract. -/
def cylinderComp {L L' L'' : ℕ} (C' : CylinderMap L L') (C'' : CylinderMap L' L'') :
    CylinderMap L L'' where
  e := fun x => C''.e (C'.e x)
  proj := fun y => C'.proj (C''.proj y)
  retraction := fun x => by rw [C''.retraction, C'.retraction]
  proj_shift := fun x' μ => by rw [C''.proj_shift, C'.proj_shift]
  proj_reflT := fun x' => by rw [C''.proj_reflT, C'.proj_reflT]
  proj_reflS := fun x' => by rw [C''.proj_reflS, C'.proj_reflS]

/-- THE PHYSICAL TOWER: any chain `L ∣ L' ∣ L''` of divisibilities is a
concrete cylinder straight into the top torus — the composite section
is the representative section again (a representative of a
representative never wraps), and the composite reduction is reduction
in steps. The infinite-volume limit climbs exactly this tower. -/
def zmodCylinderTower {L L' L'' : ℕ} [NeZero L] [NeZero L'] [NeZero L'']
    [Fact (L ∣ L')] [Fact (L' ∣ L'')] : CylinderMap L L'' :=
  cylinderComp (zmodCylinderMap (L := L) (L' := L')) (zmodCylinderMap (L := L') (L' := L''))

/-! ### 5. The closure (every R333 theorem on the physical tori) -/

/-- THE PHYSICAL FORM CONSISTENCY: the observable lifted through the
representative section and read through the canonical reduction keeps
its assembled quadratic form exactly — R333's named card instantiated
on the physical cylinder. -/
theorem r334_cylinder_form_consistency {L L' : ℕ} [NeZero L] [NeZero L'] [Fact (L ∣ L')]
    (P : (Fin 4 → ZMod L) → (Fin 4 → ZMod L) → ℂ)
    (c : (Fin 4 → ZMod L) → ℂ) :
    (∑ x' : Fin 4 → ZMod L', ∑ y' : Fin 4 → ZMod L',
        conj (if (zmodCylinderMap (L := L) (L' := L')).e ((zmodCylinderMap (L := L) (L' := L')).proj x') = x'
              then c ((zmodCylinderMap (L := L) (L' := L')).proj x') else 0)
          * ((if (zmodCylinderMap (L := L) (L' := L')).e ((zmodCylinderMap (L := L) (L' := L')).proj y') = y'
               then c ((zmodCylinderMap (L := L) (L' := L')).proj y') else 0)
              * P ((zmodCylinderMap (L := L) (L' := L')).proj x') ((zmodCylinderMap (L := L) (L' := L')).proj y')))
      = ∑ x : Fin 4 → ZMod L, ∑ y : Fin 4 → ZMod L,
          conj (c x) * (c y * P x y) :=
  r333_cylinder_form_consistency (zmodCylinderMap (L := L) (L' := L')) P c

/-- THE PHYSICAL BUDGET: the image-supported lift preserves the l^1
budget exactly. -/
theorem r334_cylinder_budget {L L' : ℕ} [NeZero L] [NeZero L'] [Fact (L ∣ L')]
    (c : (Fin 4 → ZMod L) → ℂ) :
    ∑ x' : Fin 4 → ZMod L',
      ‖if (zmodCylinderMap (L := L) (L' := L')).e ((zmodCylinderMap (L := L) (L' := L')).proj x') = x'
        then c ((zmodCylinderMap (L := L) (L' := L')).proj x') else 0‖
      = ∑ x : Fin 4 → ZMod L, ‖c x‖ :=
  r333_cylinder_budget (zmodCylinderMap (L := L) (L' := L')) c

/-- THE PHYSICAL SPATIAL INSTANCE: R330's reflected-plaquette slice
form agrees across the physical cylinder. -/
theorem r334_cylinder_consistency {L L' : ℕ} [NeZero L] [NeZero L'] [Fact (L ∣ L')]
    {N : ℕ} {U Uinv : (Fin 4 → ZMod L) → Fin 4 → Matrix (Fin N) (Fin N) ℂ}
    (t : ℝ) (μ ν : Fin 4) (c : (Fin 4 → ZMod L) → ℂ) :
    (∑ x' : Fin 4 → ZMod L', ∑ y' : Fin 4 → ZMod L',
        conj (if (zmodCylinderMap (L := L) (L' := L')).e ((zmodCylinderMap (L := L) (L' := L')).proj x') = x'
              then c ((zmodCylinderMap (L := L) (L' := L')).proj x') else 0)
          * ((if (zmodCylinderMap (L := L) (L' := L')).e ((zmodCylinderMap (L := L) (L' := L')).proj y') = y'
               then c ((zmodCylinderMap (L := L) (L' := L')).proj y') else 0)
              * r329_kernel t
                  (plaq (reflU (fun z => U ((zmodCylinderMap (L := L) (L' := L')).proj z))
                                (fun z => Uinv ((zmodCylinderMap (L := L) (L' := L')).proj z)))
                        (reflUinv (fun z => U ((zmodCylinderMap (L := L) (L' := L')).proj z))
                                  (fun z => Uinv ((zmodCylinderMap (L := L) (L' := L')).proj z)))
                        x' μ ν)
                  (plaq (reflU (fun z => U ((zmodCylinderMap (L := L) (L' := L')).proj z))
                                (fun z => Uinv ((zmodCylinderMap (L := L) (L' := L')).proj z)))
                        (reflUinv (fun z => U ((zmodCylinderMap (L := L) (L' := L')).proj z))
                                  (fun z => Uinv ((zmodCylinderMap (L := L) (L' := L')).proj z)))
                        y' μ ν))).re
    = (∑ x : Fin 4 → ZMod L, ∑ y : Fin 4 → ZMod L,
        conj (c x) * (c y
          * r329_kernel t
              (plaq (reflU U Uinv) (reflUinv U Uinv) x μ ν)
              (plaq (reflU U Uinv) (reflUinv U Uinv) y μ ν))).re :=
  r333_cylinder_consistency (zmodCylinderMap (L := L) (L' := L')) t μ ν c

/-- THE PHYSICAL MIXED INSTANCE: R331's corner-rotated slice form agrees
across the physical cylinder, the reflection riding in the observable. -/
theorem r334_cylinder_mixed_consistency {L L' : ℕ} [NeZero L] [NeZero L'] [Fact (L ∣ L')]
    {N : ℕ} {U Uinv : (Fin 4 → ZMod L) → Fin 4 → Matrix (Fin N) (Fin N) ℂ}
    {μ : Fin 4} (t : ℝ) (c : (Fin 4 → ZMod L) → ℂ) :
    (∑ x' : Fin 4 → ZMod L', ∑ y' : Fin 4 → ZMod L',
        conj (if (zmodCylinderMap (L := L) (L' := L')).e ((zmodCylinderMap (L := L) (L' := L')).proj x') = x'
              then c (reflS ((zmodCylinderMap (L := L) (L' := L')).proj x')) else 0)
          * ((if (zmodCylinderMap (L := L) (L' := L')).e ((zmodCylinderMap (L := L) (L' := L')).proj y') = y'
               then c (reflS ((zmodCylinderMap (L := L) (L' := L')).proj y')) else 0)
              * r329_kernel t
                  (rotPlaq (fun z => U ((zmodCylinderMap (L := L) (L' := L')).proj z))
                      (fun z => Uinv ((zmodCylinderMap (L := L) (L' := L')).proj z))
                      x' (Fin.last 3) μ)
                  (rotPlaq (fun z => U ((zmodCylinderMap (L := L) (L' := L')).proj z))
                      (fun z => Uinv ((zmodCylinderMap (L := L) (L' := L')).proj z))
                      y' (Fin.last 3) μ))).re
    = (∑ x : Fin 4 → ZMod L, ∑ y : Fin 4 → ZMod L,
        conj (c (reflS x)) * (c (reflS y)
          * r329_kernel t
              (rotPlaq U Uinv x (Fin.last 3) μ)
              (rotPlaq U Uinv y (Fin.last 3) μ))).re :=
  r333_cylinder_mixed_consistency (zmodCylinderMap (L := L) (L' := L')) t c

/-- THE PHYSICAL UNIFORM BRACKET: the cylinder-lifted spatial slice form
at the BIG volume sits inside the SAME R332 bracket `[0, exp(2tN)·m^2]`
that serves the small one — the two earlier stones and this one now
lock on the physical nested tori. Consumes unitarity (as R332/R333 did). -/
theorem r334_cylinder_uniform_bracket {L L' : ℕ} [NeZero L] [NeZero L'] [Fact (L ∣ L')]
    {N : ℕ} {U Uinv : (Fin 4 → ZMod L) → Fin 4 → Matrix (Fin N) (Fin N) ℂ}
    (hUu : ∀ (x : Fin 4 → ZMod L) (μ : Fin 4), U x μ * (U x μ).conjTranspose = 1)
    (hUiu : ∀ (x : Fin 4 → ZMod L) (μ : Fin 4), Uinv x μ * (Uinv x μ).conjTranspose = 1)
    (t : ℝ) (ht : 0 ≤ t) (μ ν : Fin 4)
    (c : (Fin 4 → ZMod L) → ℂ) (m : ℝ) (hm : 0 ≤ m)
    (hc : ∑ x : Fin 4 → ZMod L, ‖c x‖ ≤ m) :
    0 ≤ (∑ x' : Fin 4 → ZMod L', ∑ y' : Fin 4 → ZMod L',
        conj (if (zmodCylinderMap (L := L) (L' := L')).e ((zmodCylinderMap (L := L) (L' := L')).proj x') = x'
              then c ((zmodCylinderMap (L := L) (L' := L')).proj x') else 0)
          * ((if (zmodCylinderMap (L := L) (L' := L')).e ((zmodCylinderMap (L := L) (L' := L')).proj y') = y'
               then c ((zmodCylinderMap (L := L) (L' := L')).proj y') else 0)
              * r329_kernel t
                  (plaq (reflU (fun z => U ((zmodCylinderMap (L := L) (L' := L')).proj z))
                                (fun z => Uinv ((zmodCylinderMap (L := L) (L' := L')).proj z)))
                        (reflUinv (fun z => U ((zmodCylinderMap (L := L) (L' := L')).proj z))
                                  (fun z => Uinv ((zmodCylinderMap (L := L) (L' := L')).proj z)))
                        x' μ ν)
                  (plaq (reflU (fun z => U ((zmodCylinderMap (L := L) (L' := L')).proj z))
                                (fun z => Uinv ((zmodCylinderMap (L := L) (L' := L')).proj z)))
                        (reflUinv (fun z => U ((zmodCylinderMap (L := L) (L' := L')).proj z))
                                  (fun z => Uinv ((zmodCylinderMap (L := L) (L' := L')).proj z)))
                        y' μ ν))).re
    ∧ (∑ x' : Fin 4 → ZMod L', ∑ y' : Fin 4 → ZMod L',
        conj (if (zmodCylinderMap (L := L) (L' := L')).e ((zmodCylinderMap (L := L) (L' := L')).proj x') = x'
              then c ((zmodCylinderMap (L := L) (L' := L')).proj x') else 0)
          * ((if (zmodCylinderMap (L := L) (L' := L')).e ((zmodCylinderMap (L := L) (L' := L')).proj y') = y'
               then c ((zmodCylinderMap (L := L) (L' := L')).proj y') else 0)
              * r329_kernel t
                  (plaq (reflU (fun z => U ((zmodCylinderMap (L := L) (L' := L')).proj z))
                                (fun z => Uinv ((zmodCylinderMap (L := L) (L' := L')).proj z)))
                        (reflUinv (fun z => U ((zmodCylinderMap (L := L) (L' := L')).proj z))
                                  (fun z => Uinv ((zmodCylinderMap (L := L) (L' := L')).proj z)))
                        x' μ ν)
                  (plaq (reflU (fun z => U ((zmodCylinderMap (L := L) (L' := L')).proj z))
                                (fun z => Uinv ((zmodCylinderMap (L := L) (L' := L')).proj z)))
                        (reflUinv (fun z => U ((zmodCylinderMap (L := L) (L' := L')).proj z))
                                  (fun z => Uinv ((zmodCylinderMap (L := L) (L' := L')).proj z)))
                        y' μ ν))).re
      ≤ Real.exp (2 * t * (N : ℝ)) * m ^ 2 :=
  r333_cylinder_uniform_bracket (zmodCylinderMap (L := L) (L' := L')) hUu hUiu t ht μ ν c m hm hc

end CylinderZMod
end
