/-
  R347 — THE QUOTIENT MEASURE
  (THE SIXTEENTH INFINITE-VOLUME STONE).

  1. FIBER (§0): `r347_fiber`, `r347_fiber_mem`, `r347_fiber_width`.
  2. MEASURE (§1): `r347_measure`, `r347_measure_card`,
     `r347_measure_empty`, `r347_measure_union`,
     `r347_measure_singleton`, `r347_measure_univ`.
  3. INTEGRATION LAW (§2): `r347_pushforward`, `r347_expectation`.
  4. CAPSTONE'S SECOND INSTRUMENT (§3): `r347_toll_reduced_measure`.

  Baseline: 626a6b4 (R346 GaugeQuotient green, 161/161, 0 warnings,
  19/19 notary clean). Target: 162/162.
-/

import YangMills.DualBook.GaugeQuotient

noncomputable section
open scoped Classical
namespace GaugeMeasure
open NonabelianWilson TimeReflection WilsonChannel OSAssembly MixedPlane VolumeUniform
open CylinderConsistency CylinderZMod CylinderFraction CylinderPushforward CylinderState
open CylinderFamily CylinderWeight CylinderFlow CylinderSemigroup PlaquetteFlow PlaquetteAction
open PlaquetteStabilizer ConnectivityCut GaugeQuotient

/-! ### 0. The fiber: every class is exactly M gauges wide -/

/-- THE CLASS FIBER: the gauges of one class. -/
def r347_fiber {M : ℕ} [NeZero M] (q : r346_classes M) :
    Finset ((Fin 4 → ZMod M) → ZMod M) :=
  Finset.univ.filter fun g => Quotient.mk (r346_setoid M) g = q

/-- THE FIBER'S MEMBERSHIP LAW. -/
theorem r347_fiber_mem {M : ℕ} [NeZero M]
    {g : (Fin 4 → ZMod M) → ZMod M} {q : r346_classes M} :
    g ∈ r347_fiber q ↔ Quotient.mk (r346_setoid M) g = q := by
  simp [r347_fiber]

/-- THE FIBER WIDTH (§0's named law): every class is exactly `M` gauges wide. -/
theorem r347_fiber_width {M : ℕ} [NeZero M] (q : r346_classes M) :
    (r347_fiber q).card = M := by
  obtain ⟨g₀, rfl⟩ := Quotient.exists_rep q
  have hinj : Function.Injective fun c : ZMod M => g₀ + (fun _ => c) := by
    intro c c' hcc
    have h : (fun _ => c) = (fun _ => c') := add_left_cancel hcc
    exact congrFun h (0 : Fin 4 → ZMod M)
  have himg : r347_fiber (Quotient.mk (r346_setoid M) g₀)
      = Finset.univ.image (fun c : ZMod M => g₀ + (fun _ => c)) := by
    ext g
    simp only [r347_fiber, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image]
    constructor
    · intro h
      obtain ⟨c, hc⟩ := Quotient.exact h.symm
      have h0 : g 0 = g₀ 0 + c := by
        simpa only [Pi.add_apply] using congrFun hc (0 : Fin 4 → ZMod M)
      refine ⟨g 0 - g₀ 0, ?_⟩
      show g₀ + (fun _ => (g 0 - g₀ 0)) = g
      rw [show g 0 - g₀ 0 = c from by rw [h0]; abel]
      exact hc.symm
    · rintro ⟨c, rfl⟩
      have hr : r346_rel g₀ (g₀ + fun _ => c) := ⟨c, rfl⟩
      exact (Quotient.sound hr).symm
  rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, ZMod.card]

/-! ### 1. The measure: the pushforward of counting, priced per class -/

/-- THE PRIVATE PARTITION ENGINE: summing a book over all gauges is summing it
over each class's fiber. -/
private theorem r347_partition {M : ℕ} [NeZero M] {β : Type*} [AddCommMonoid β]
    (S : Finset (r346_classes M))
    (F : ((Fin 4 → ZMod M) → ZMod M) → β) :
    ∑ q ∈ S, ∑ g ∈ r347_fiber q, F g
      = ∑ g ∈ Finset.univ.filter
          (fun g => Quotient.mk (r346_setoid M) g ∈ S), F g := by
  classical
  refine Finset.induction_on S ?_ ?_
  · have hempty : Finset.univ.filter
        (fun g => Quotient.mk (r346_setoid M) g ∈ (∅ : Finset (r346_classes M)))
        = ∅ := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      let q : r346_classes M := Quotient.mk (r346_setoid M) g
      change q ∈ (∅ : Finset (r346_classes M)) ↔ g ∈ ∅
      simp
    rw [hempty, Finset.sum_empty]
    simp
  · intro a s ha ih
    have hun : Finset.univ.filter
          (fun g => Quotient.mk (r346_setoid M) g ∈ insert a s)
        = r347_fiber a ∪ Finset.univ.filter
          (fun g => Quotient.mk (r346_setoid M) g ∈ s) := by
      ext g
      simp only [r347_fiber, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      exact @Finset.mem_insert (r346_classes M) _ s (Quotient.mk (r346_setoid M) g) a
    have hdis : Disjoint (r347_fiber a) (Finset.univ.filter
        (fun g => Quotient.mk (r346_setoid M) g ∈ s)) := by
      refine Finset.disjoint_left.mpr fun g hg hf => ?_
      rw [r347_fiber_mem] at hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      exact ha (hg ▸ hf)
    rw [Finset.sum_insert ha, ih, hun, Finset.sum_union hdis]

/-- THE QUOTIENT MEASURE: the pushforward of counting measure through the
quotient map. -/
def r347_measure {M : ℕ} [NeZero M] (S : Finset (r346_classes M)) : ℕ :=
  (Finset.univ.filter fun g => Quotient.mk (r346_setoid M) g ∈ S).card

/-- THE MEASURE LAW (§1's named card): `μ(S) = M * |S|`, division-free. -/
theorem r347_measure_card {M : ℕ} [NeZero M] (S : Finset (r346_classes M)) :
    r347_measure S = M * S.card := by
  classical
  have hpart := r347_partition S (fun _ => (1 : ℕ))
  have hinner : ∀ q ∈ S, ∑ _g ∈ r347_fiber q, (1 : ℕ) = M := by
    intro q _
    rw [Finset.sum_const, smul_eq_mul, r347_fiber_width, Nat.mul_one]
  have hL : ∑ q ∈ S, ∑ _g ∈ r347_fiber q, (1 : ℕ) = S.card * M := by
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
  have hsum : ∑ _g ∈ Finset.univ.filter
        (fun g => Quotient.mk (r346_setoid M) g ∈ S), (1 : ℕ)
      = (Finset.univ.filter
          (fun g => Quotient.mk (r346_setoid M) g ∈ S)).card := by
    rw [Finset.sum_const, smul_eq_mul, Nat.mul_one]
  calc r347_measure S
      = (Finset.univ.filter
          (fun g => Quotient.mk (r346_setoid M) g ∈ S)).card := rfl
    _ = ∑ _g ∈ Finset.univ.filter
          (fun g => Quotient.mk (r346_setoid M) g ∈ S), (1 : ℕ) := hsum.symm
    _ = ∑ q ∈ S, ∑ _g ∈ r347_fiber q, (1 : ℕ) := hpart.symm
    _ = S.card * M := hL
    _ = M * S.card := Nat.mul_comm _ _

/-- THE EMPTY SET CARRIES NOTHING. -/
theorem r347_measure_empty {M : ℕ} [NeZero M] :
    r347_measure (∅ : Finset (r346_classes M)) = 0 := by
  rw [r347_measure_card, Finset.card_empty, Nat.mul_zero]

/-- THE MEASURE IS ADDITIVE. -/
theorem r347_measure_union {M : ℕ} [NeZero M] (S T : Finset (r346_classes M))
    (h : Disjoint S T) :
    r347_measure (S ∪ T) = r347_measure S + r347_measure T := by
  rw [r347_measure_card, Finset.card_union_of_disjoint h,
    r347_measure_card, r347_measure_card, Nat.mul_add]

/-- A SINGLE CLASS CARRIES EXACTLY M. -/
theorem r347_measure_singleton {M : ℕ} [NeZero M] (q : r346_classes M) :
    r347_measure {q} = M := by
  rw [r347_measure_card, Finset.card_singleton, Nat.mul_one]

/-- THE TOTAL IS THE WHOLE GROUP. -/
theorem r347_measure_univ {M : ℕ} [NeZero M] :
    r347_measure (Finset.univ : Finset (r346_classes M))
      = Fintype.card ((Fin 4 → ZMod M) → ZMod M) := by
  rw [r347_measure_card, Finset.card_univ, Nat.mul_comm, r346_quotient_card]

/-! ### 2. The integration law: the pushforward integrated is M times counting -/

/-- THE PULL-OUT (private): a constant ℕ-multiple distributes over any
Finset sum. -/
private theorem r347_pull {M : ℕ} [NeZero M] {β : Type*} [AddCommMonoid β]
    (S : Finset (r346_classes M)) (F : r346_classes M → β) :
    ∑ q ∈ S, M • F q = M • ∑ q ∈ S, F q := by
  classical
  refine Finset.induction_on S ?_ ?_
  · simp
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, nsmul_add]

/-- THE INTEGRATION LAW (§2's named law): for every book `F` on the class space,
summing over the gauges is `M` times summing over the classes. -/
theorem r347_pushforward {M : ℕ} [NeZero M] (F : r346_classes M → ℝ) :
    ∑ g : ((Fin 4 → ZMod M) → ZMod M), F (Quotient.mk (r346_setoid M) g)
      = M • ∑ q : r346_classes M, F q := by
  classical
  have hf : Finset.univ.filter
      (fun g => Quotient.mk (r346_setoid M) g
        ∈ (Finset.univ : Finset (r346_classes M))) = Finset.univ := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact @Finset.mem_univ (r346_classes M) r346_classesFintype (Quotient.mk (r346_setoid M) g)
  have hpart := r347_partition (Finset.univ : Finset (r346_classes M))
    (fun g => F (Quotient.mk (r346_setoid M) g))
  rw [hf] at hpart
  have hinner : ∀ q ∈ (Finset.univ : Finset (r346_classes M)),
      ∑ g ∈ r347_fiber q, F (Quotient.mk (r346_setoid M) g)
        = M • F q := by
    intro q _
    have hEq : ∀ g ∈ r347_fiber q, F (Quotient.mk (r346_setoid M) g) = F q :=
      fun g hg => by rw [r347_fiber_mem.mp hg]
    rw [Finset.sum_congr rfl hEq, Finset.sum_const, r347_fiber_width]
  exact Eq.trans (Eq.trans hpart.symm (Finset.sum_congr rfl hinner))
    (r347_pull _ F)

/-- THE TWO ENSEMBLES AGREE (§2's probability shadow): cross-multiplied
expectation law, division-free. -/
theorem r347_expectation {M : ℕ} [NeZero M] (F : r346_classes M → ℝ) :
    Fintype.card (r346_classes M) •
      ∑ g : ((Fin 4 → ZMod M) → ZMod M), F (Quotient.mk (r346_setoid M) g)
      = Fintype.card ((Fin 4 → ZMod M) → ZMod M) • ∑ q : r346_classes M, F q := by
  rw [r347_pushforward F, ← r346_quotient_card, nsmul_eq_mul, nsmul_eq_mul,
      nsmul_eq_mul, Nat.cast_mul]
  ring

/-! ### 3. The capstone's second instrument: the measure at work -/

/-- THE SEAL, RE-PROVEN THROUGH THE MEASURE (§3). -/
theorem r347_toll_reduced_measure {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) :
    ∑ g : ((Fin 4 → ZMod M) → ZMod M), r343_faceEnergy φ (r343_gauge A g)
      = M • r346_reduced_pf φ A := by
  exact Eq.trans (Finset.sum_congr rfl (fun g (_ : g ∈ Finset.univ) => rfl))
    (r347_pushforward (fun q => r343_faceEnergy φ (r346_state A q)))

end GaugeMeasure
end
