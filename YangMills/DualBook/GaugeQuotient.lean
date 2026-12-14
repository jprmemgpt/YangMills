/-
  R346 — THE GAUGE-CLASS QUOTIENT SPACE
  (THE FIFTEENTH INFINITE-VOLUME STONE).

  1. CLASS RELATION (§0): `r346_rel`, `r346_rel_refl`, `r346_rel_symm`,
     `r346_rel_trans`, `r346_setoid`, `r346_classes`.
  2. STATE MAP (§1): `r346_rel_sound`, `r346_state`,
     `r346_state_complete`, `r346_state_inj`, `r346_state_mem`,
     `r346_stateMap`, `r346_stateMap_bijective`.
  3. SPACE'S BOOK (§2): `r346_classesFintype`, `r346_classes_card`,
     `r346_quotient_card`.
  4. REDUCED PARTITION FUNCTION (§3): `r346_reduced_pf`,
     `r346_reduced_pf_single`, `r346_reduced_pf_eq_orbit`,
     `r346_toll_reduced`.

  Baseline: 3a1eec2 (R345 ConnectivityCut green, 160/160, 0 warnings,
  14/14 notary clean). Target: 161/161.
-/

import YangMills.DualBook.ConnectivityCut

noncomputable section
open scoped Classical
namespace GaugeQuotient
open NonabelianWilson TimeReflection WilsonChannel OSAssembly MixedPlane VolumeUniform
open CylinderConsistency CylinderZMod CylinderFraction CylinderPushforward CylinderState
open CylinderFamily CylinderWeight CylinderFlow CylinderSemigroup PlaquetteFlow PlaquetteAction
open PlaquetteStabilizer ConnectivityCut

/-! ### 0. The class relation: nothing but a constant separates them -/

/-- THE CLASS RELATION: `g ~ g'` when some constant field carries `g` to `g'`. -/
def r346_rel {M : ℕ} [NeZero M]
    (g g' : (Fin 4 → ZMod M) → ZMod M) : Prop :=
  ∃ c : ZMod M, g' = g + (fun _ => c)

/-- THE RELATION IS REFLEXIVE. -/
theorem r346_rel_refl {M : ℕ} [NeZero M]
    (g : (Fin 4 → ZMod M) → ZMod M) : r346_rel g g :=
  ⟨0, by funext x; simp⟩

/-- THE RELATION IS SYMMETRIC. -/
theorem r346_rel_symm {M : ℕ} [NeZero M]
    {g g' : (Fin 4 → ZMod M) → ZMod M} (h : r346_rel g g') :
    r346_rel g' g := by
  obtain ⟨c, hc⟩ := h
  refine ⟨-c, ?_⟩
  rw [hc]
  funext x
  simp only [Pi.add_apply]
  abel

/-- THE RELATION IS TRANSITIVE. -/
theorem r346_rel_trans {M : ℕ} [NeZero M]
    {g₁ g₂ g₃ : (Fin 4 → ZMod M) → ZMod M}
    (h₁ : r346_rel g₁ g₂) (h₂ : r346_rel g₂ g₃) :
    r346_rel g₁ g₃ := by
  obtain ⟨c, hc⟩ := h₁
  obtain ⟨c', hc'⟩ := h₂
  refine ⟨c + c', ?_⟩
  rw [hc', hc]
  funext x
  simp only [Pi.add_apply]
  abel

/-- THE CLASS SETOID. -/
def r346_setoid (M : ℕ) [NeZero M] :
    Setoid ((Fin 4 → ZMod M) → ZMod M) where
  r := r346_rel
  iseqv := Equivalence.mk r346_rel_refl r346_rel_symm r346_rel_trans

/-- THE GAUGE-CLASS SPACE: the quotient of the gauge group by the constants. -/
def r346_classes (M : ℕ) [NeZero M] : Type :=
  Quotient (r346_setoid M)

/-! ### 1. The state map: a class lands on the state its gauges reach -/

/-- ONE CLASS, ONE STATE (§1's soundness). -/
theorem r346_rel_sound {M : ℕ} [NeZero M]
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M)
    (g g' : (Fin 4 → ZMod M) → ZMod M) (h : r346_rel g g') :
    r343_gauge A g' = r343_gauge A g := by
  obtain ⟨c, hc⟩ := h
  rw [hc, ← r344_gauge_trans, r344_const_stabilizes]

/-- THE STATE MAP: a class lands on the state its gauges reach. -/
def r346_state {M : ℕ} [NeZero M]
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) :
    r346_classes M → ((Fin 4 → ZMod M) → Fin 4 → ZMod M) :=
  Quotient.lift (r343_gauge A) (fun g g' h => (r346_rel_sound A g g' h).symm)

/-- THE CUT READ BACKWARDS (§1's NAMED LAW): two gauges reaching the same
state are one class. -/
theorem r346_state_complete {M : ℕ} [NeZero M]
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M)
    (g g' : (Fin 4 → ZMod M) → ZMod M)
    (h : r343_gauge A g' = r343_gauge A g) : r346_rel g g' := by
  have haff : A + r344_coboundary g' = A + r344_coboundary g := by
    rw [← r344_affine, ← r344_affine]; exact h
  have hker : r344_coboundary (g' - g) = 0 := by
    rw [r344_coboundary_sub, add_left_cancel haff, sub_self]
  have hconst := r345_kernel_sub_constants hker
  refine ⟨g' 0 - g 0, ?_⟩
  funext x
  simp only [Pi.add_apply]
  have hx : g' x - g x = g' 0 - g 0 := by
    have h5 := congrFun hconst x
    simpa only [Pi.sub_apply] using h5
  rw [← hx]
  abel

/-- THE STATE MAP IS INJECTIVE. -/
theorem r346_state_inj {M : ℕ} [NeZero M]
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) :
    Function.Injective (r346_state A) := by
  intro q q' hq
  obtain ⟨g, hg⟩ := Quotient.exists_rep q
  obtain ⟨g', hg'⟩ := Quotient.exists_rep q'
  rw [← hg, ← hg'] at hq ⊢
  have h1 : r346_state A (Quotient.mk (r346_setoid M) g)
      = r343_gauge A g := rfl
  have h2 : r346_state A (Quotient.mk (r346_setoid M) g')
      = r343_gauge A g' := rfl
  rw [h1, h2] at hq
  exact Quotient.sound (r346_state_complete A g g' hq.symm)

/-- EVERY STATE OF A CLASS IS IN THE ORBIT. -/
theorem r346_state_mem {M : ℕ} [NeZero M]
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M)
    (q : r346_classes M) :
    r346_state A q ∈ r344_orbit A := by
  obtain ⟨g, hg⟩ := Quotient.exists_rep q
  rw [← hg]
  have h1 : r346_state A (Quotient.mk (r346_setoid M) g)
      = r343_gauge A g := rfl
  rw [h1]
  simp only [r344_orbit, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨g, rfl⟩

/-- THE CLASS-TO-STATE MAP: the state map bundled with its orbit membership. -/
def r346_stateMap {M : ℕ} [NeZero M]
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) :
    r346_classes M → ↥(r344_orbit A) :=
  fun q => ⟨r346_state A q, r346_state_mem A q⟩

/-- THE BIJECTION (§1's NAMED CARD): the classes map one-to-one onto the orbit. -/
theorem r346_stateMap_bijective {M : ℕ} [NeZero M]
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) :
    Function.Bijective (r346_stateMap A) := by
  constructor
  · intro x y h
    exact r346_state_inj A (congrArg Subtype.val h)
  · intro b
    obtain ⟨g, -, hg⟩ := Finset.mem_image.mp b.property
    refine ⟨Quotient.mk (r346_setoid M) g, ?_⟩
    apply Subtype.ext
    show r346_state A (Quotient.mk (r346_setoid M) g) = ↑b
    have h1 : r346_state A (Quotient.mk (r346_setoid M) g)
        = r343_gauge A g := rfl
    rw [h1, hg]

/-! ### 2. The space's book: the quotient counts like the orbit -/

/-- THE SPACE IS FINITE: the class space carries a Fintype. -/
noncomputable instance r346_classesFintype {M : ℕ} [NeZero M] :
    Fintype (r346_classes M) :=
  Fintype.ofEquiv ↥(r344_orbit (0 : (Fin 4 → ZMod M) → Fin 4 → ZMod M))
    (Equiv.ofBijective _
      (r346_stateMap_bijective (0 : (Fin 4 → ZMod M) → Fin 4 → ZMod M))).symm

/-- THE SPACE COUNTS LIKE THE ORBIT. -/
theorem r346_classes_card {M : ℕ} [NeZero M]
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) :
    Fintype.card (r346_classes M) = (r344_orbit A).card := by
  calc Fintype.card (r346_classes M)
      = Fintype.card ↥(r344_orbit A) :=
        Fintype.card_of_bijective (r346_stateMap_bijective A)
    _ = (r344_orbit A).card := Fintype.card_coe _

/-- THE QUOTIENT'S OWN BOOK (THE NAMED CARD): `card Q * M = card G`. -/
theorem r346_quotient_card {M : ℕ} [NeZero M] :
    Fintype.card (r346_classes M) * M
      = Fintype.card ((Fin 4 → ZMod M) → ZMod M) := by
  calc Fintype.card (r346_classes M) * M
      = (r344_orbit (0 : (Fin 4 → ZMod M) → Fin 4 → ZMod M)).card * M := by
        rw [r346_classes_card 0]
    _ = Fintype.card ((Fin 4 → ZMod M) → ZMod M) :=
        r345_orbit_reduced (0 : (Fin 4 → ZMod M) → Fin 4 → ZMod M)

/-! ### 3. The reduced partition function: the books live on the space -/

/-- THE REDUCED PARTITION FUNCTION: the toll summed over the class space. -/
def r346_reduced_pf {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) : ℝ :=
  ∑ q : r346_classes M, r343_faceEnergy φ (r346_state A q)

/-- THE SINGLE-PRICE LAW: every class pays identically. -/
theorem r346_reduced_pf_single {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) :
    r346_reduced_pf φ A
      = Fintype.card (r346_classes M) • r343_faceEnergy φ A := by
  have hE : ∀ q ∈ (Finset.univ : Finset (r346_classes M)),
      r343_faceEnergy φ (r346_state A q) = r343_faceEnergy φ A := by
    intro q _
    obtain ⟨g, hg⟩ := Quotient.exists_rep q
    rw [← hg]
    have h1 : r346_state A (Quotient.mk (r346_setoid M) g)
        = r343_gauge A g := rfl
    rw [h1]
    exact r343_faceEnergy_gauge φ A g
  simp only [r346_reduced_pf]
  rw [Finset.sum_congr rfl hE, Finset.sum_const, Finset.card_univ]

/-- THE ORBIT BOOK IS THE SPACE'S BOOK. -/
theorem r346_reduced_pf_eq_orbit {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) :
    r346_reduced_pf φ A
      = ∑ B ∈ r344_orbit A, r343_faceEnergy φ B := by
  rw [r346_reduced_pf_single φ A, r344_orbit_toll φ A, r346_classes_card A]

/-- THE CAPSTONE: the whole-group toll is exactly `M` copies of the reduced
partition function. -/
theorem r346_toll_reduced {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) :
    ∑ g : (Fin 4 → ZMod M) → ZMod M, r343_faceEnergy φ (r343_gauge A g)
      = M • r346_reduced_pf φ A := by
  rw [r345_toll_reduced φ A, r346_reduced_pf_eq_orbit φ A]

end GaugeQuotient
end
