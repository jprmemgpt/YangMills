/-
  IV2b — THE WRAP AND THE READ-OFF LEMMA
  R441 stone 2 of 5, drafted Wed 2026-12-30 against the source-locked
  signatures and IV1 green (YangMills/DualBook/SUOSInfiniteCfg.lean).

  ARCHITECTURAL CHOICE: symmetric fundamental domain [−M, M)⁴ so the torus
  reflection's upper residues and the infinite reflection's negative
  coordinates agree edge for edge.
-/

import YangMills.DualBook.SUOSInfiniteCfg
import YangMills.DualBook.SUReflectionPositivity

namespace YangMills.DualBook

/-! ## The symmetric fundamental domain -/

/-- The symmetric fundamental domain of the box of side 2M in ℤ⁴: every
coordinate in [−M, M). -/
def inSymDom (M : ℕ) (x : Fin 4 → ℤ) : Prop :=
  ∀ j, -(M : ℤ) ≤ x j ∧ x j < (M : ℤ)

instance (M : ℕ) (x : Fin 4 → ℤ) : Decidable (inSymDom M x) :=
  inferInstanceAs (Decidable (∀ j, -(M : ℤ) ≤ x j ∧ x j < (M : ℤ)))

/-- The site cast ℤ⁴ → ZMod(2M)⁴, coordinatewise. -/
def toZModSite (M : ℕ) [NeZero (2 * M)] (x : Fin 4 → ℤ) : Fin 4 → ZMod (2 * M) :=
  fun j => (x j : ZMod (2 * M))

/-! ## The infinite reflection — the ℤ-lifts of the source-locked defs -/

/-- The infinite site reflection — the ℤ-lift of `reflectSite`: time coordinate 0 ↦ −x₀ − 1. -/
def reflectISite (x : Fin 4 → ℤ) : Fin 4 → ℤ :=
  Function.update x 0 (-(x 0) - 1)

/-- The infinite edge reflection — the ℤ-lift of `reflectEdge`: temporal edges
re-anchor the basepoint by −2; the direction component is unchanged. -/
def reflectIEdge (e : IEdge) : IEdge :=
  if e.2 = 0 then (Function.update e.1 0 (-(e.1 0) - 2), 0) else (reflectISite e.1, e.2)

/-- The infinite configuration reflection Θ_∞ — the ℤ-lift of `suReflect`:
temporal links inverted. -/
def suIReflect {N : ℕ} (W : IOSCfg N) : IOSCfg N :=
  fun e => if e.2 = 0 then (W (reflectIEdge e))⁻¹ else W (reflectIEdge e)

/-! ## The wrap — T1: pushforward direction -/

/-- The wrap: a torus configuration read on the infinite lattice. Inside the
symmetric fundamental domain the torus value; outside, the identity. -/
def suWrap {M N : ℕ} [NeZero (2 * M)] (U : SUCfg (2 * M) N) : IOSCfg N :=
  fun e => if inSymDom M e.1 then U (toZModSite M e.1, e.2) else 1

/-! ## The cast transport — pure ring-hom, NO domain condition -/

/-- The cast commutes with the site reflection. -/
theorem toZModSite_reflectISite (M : ℕ) [NeZero (2 * M)] (x : Fin 4 → ℤ) :
    toZModSite M (reflectISite x) = reflectSite (toZModSite M x) := by
  funext j
  by_cases hj : j = 0
  · subst hj
    simp [toZModSite, reflectISite, reflectSite]
  · simp [toZModSite, reflectISite, reflectSite, Function.update_of_ne hj]

/-- The cast commutes with the edge reflection, both branches. -/
theorem toZModSite_reflectIEdge (M : ℕ) [NeZero (2 * M)] (e : IEdge) :
    (toZModSite M (reflectIEdge e).1, (reflectIEdge e).2)
      = reflectEdge (toZModSite M e.1, e.2) := by
  rcases e with ⟨x, μ⟩
  by_cases h0 : μ = 0
  · subst h0
    simp only [reflectIEdge, reflectEdge, ↓reduceIte, Prod.mk.injEq, and_true]
    funext j
    by_cases hj : j = 0
    · subst hj
      simp [toZModSite]
    · simp [toZModSite, Function.update_of_ne hj]
  · simp only [reflectIEdge, reflectEdge, ite_eq_right h0, Prod.mk.injEq, and_true]
    exact toZModSite_reflectISite M x

/-! ## The pointwise read — the heart of the bridge -/

/-- At any edge whose site and reflected site both lie in the symmetric domain,
the infinite reflection of the wrapped torus configuration equals the wrap of
the torus-reflected configuration, edge for edge. -/
theorem iv2b_reflect_point {M N : ℕ} [NeZero (2 * M)]
    {U : SUCfg (2 * M) N} {e : IEdge}
    (h1 : inSymDom M e.1) (h2 : inSymDom M (reflectIEdge e).1) :
    suIReflect (suWrap U) e = suWrap (suReflect U) e := by
  have hcast := toZModSite_reflectIEdge M e
  by_cases h0 : e.2 = 0
  · simp only [suIReflect, suWrap, suReflect, ite_eq_left h0, ite_eq_left h1, ite_eq_left h2]
    rw [← hcast]
  · simp only [suIReflect, suWrap, suReflect, ite_eq_right h0, ite_eq_left h1, ite_eq_left h2]
    rw [← hcast]

/-! ## The well-inside condition — T4: per-observable, never uniform -/

/-- A finite edge set is well inside the box when every edge and its reflection
lie in the symmetric domain (per-observable M₀(F), never uniform). -/
def WellInside (M : ℕ) (s : Finset IEdge) : Prop :=
  ∀ e ∈ s, inSymDom M e.1 ∧ inSymDom M (reflectIEdge e).1

/-! ## THE READ-OFF LEMMA -/

/-- THE READ-OFF LEMMA (IV2b): for a cylinder observable supported well inside
the box, the infinite reflection read through the wrap equals the torus
reflection's read. -/
theorem iv2b_read {M N : ℕ} [NeZero (2 * M)] {s : Finset IEdge}
    {F : IOSCfg N → ℝ} (hcyl : IsCylinderOn N s F) (hwell : WellInside M s)
    (U : SUCfg (2 * M) N) :
    F (suIReflect (suWrap U)) = F (suWrap (suReflect U)) :=
  hcyl _ _ fun e he => iv2b_reflect_point (hwell e he).1 (hwell e he).2

/-! ## The pairing equality, in the barrel's own language -/

/-- The pairing equality in `suExpect` form: the infinite-reflection pairing of
the wrapped observable equals the torus-reflection pairing. -/
theorem iv2b_expect_read {M N : ℕ} [NeZero (2 * M)] {s : Finset IEdge}
    {F : IOSCfg N → ℝ} (hcyl : IsCylinderOn N s F) (hwell : WellInside M s)
    (β : ℝ) :
    suExpect (L := 2 * M) (N := N) β (fun U => F (suWrap U) * F (suIReflect (suWrap U)))
      = suExpect (L := 2 * M) (N := N) β (fun U => F (suWrap U) * F (suWrap (suReflect U))) := by
  congr 1
  funext U
  rw [iv2b_read hcyl hwell U]

/-! ## The wrapped observable's support — the SupportedOnPos tongue -/

/-- The wrapped observable is determined by the torus values on the image of its
support. -/
theorem iv2b_wrap_supported {M N : ℕ} [NeZero (2 * M)] {s : Finset IEdge}
    {F : IOSCfg N → ℝ} (hcyl : IsCylinderOn N s F)
    (U V : SUCfg (2 * M) N)
    (h : ∀ e ∈ s, U (toZModSite M e.1, e.2) = V (toZModSite M e.1, e.2)) :
    F (suWrap U) = F (suWrap V) := by
  refine hcyl _ _ fun e he => ?_
  by_cases hin : inSymDom M e.1
  · simp only [suWrap, ite_eq_left hin]
    exact h e he
  · simp only [suWrap, ite_eq_right hin]

/-! ## The continuity arms — P6 wants `Continuous` for the pushforwards -/

/-- The wrap is continuous. -/
theorem iv2b_wrap_cont {M N : ℕ} [NeZero (2 * M)] :
    Continuous (suWrap (M := M) (N := N)) := by
  apply continuous_pi
  intro e
  by_cases hin : inSymDom M e.1
  · simp only [suWrap, ite_eq_left hin]
    exact continuous_apply _
  · simp only [suWrap, ite_eq_right hin]
    exact continuous_const

/-- The infinite reflection is continuous. -/
theorem iv2b_ireflect_cont {N : ℕ} :
    Continuous (suIReflect (N := N)) := by
  apply continuous_pi
  intro e
  by_cases h0 : e.2 = 0
  · simp only [suIReflect, ite_eq_left h0]
    exact (continuous_apply _).inv
  · simp only [suIReflect, ite_eq_right h0]
    exact continuous_apply _

end YangMills.DualBook
