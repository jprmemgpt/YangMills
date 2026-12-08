import Mathlib
import YangMills.DualBook.StarSelfDual
import YangMills.DualBook.SectorCoset
import YangMills.DualBook.FormalSelfDual
import YangMills.DualBook.T6Concrete
import YangMills.DualBook.CosetDistinct
import YangMills.DualBook.CubeEven

-- The decide teeth here (24 tori-orthogonality teeth, the 64-pair mask-distinctness
-- check, the 24-point canonical-section check and a handful of literal closes) are all
-- shallower than R288's 64-fact kernel decide, which needed this on Monty.
set_option maxRecDepth 100000

namespace QuotientSum

open Finset
open SectorCoset
open T6Concrete
open FormalSelfDual
open CosetDistinct
open CubeEven

/-! ## Section A — the coset map, the canonical label, the section -/

/-- The dual coset of a class: R288's certified coset map, named. -/
def cosetMap (mu : Fin 6 → ZMod 2) : Finset (Fin 96 → ZMod 2) :=
  shiftOf (that mu) (perpOf C_B)

/-- The canonical quotient label: the torus-parity vector of a class. -/
def lbl (mu : Fin 6 → ZMod 2) : Fin 3 → ZMod 2 :=
  fun k => SectorCoset.dot (torClassB k) mu

/-- The label image: the 8 torus parities, the canonical index of the quotient. -/
def T : Finset (Fin 3 → ZMod 2) := Finset.image lbl Finset.univ

/-- The canonical section of the label map, from the biorthogonal coordinates
(bits 2, 4, 5) of the certified torus classes. The one derived constant, disclosed. -/
def sec (t : Fin 3 → ZMod 2) : Fin 6 → ZMod 2 :=
  fun v => if v.val = 2 then t 0 else if v.val = 4 then t 1 else if v.val = 5 then t 2 else 0

/-! ## Section B — the kernel's tori teeth, the mask distinctness, the kernel card -/

private lemma b2_eq_natCast_q (n : ℕ) : b2 n = ((n % 2 : ℕ) : ZMod 2) := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have hn : (n : ZMod 2) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      exact Nat.dvd_of_mod_eq_zero h
    simp only [b2, h, hn, h2]; simp
  · have hn : (n : ZMod 2) = 1 := by
      conv_lhs => rw [← Nat.div_add_mod n 2]
      simp [Nat.cast_add, Nat.cast_mul, h2, h]
    simp only [b2, h, hn, h2]; simp

private theorem w8_tori_ortho_nat_all :
    (List.finRange 8).all (fun k =>
      (List.finRange 3).all (fun j =>
        decide ((((List.finRange 6).map (fun v =>
          ((torClassMasks.getD j.val 0 >>> v.val) % 2) *
          ((w8masks.getD k.val 0 >>> v.val) % 2))).sum % 2) = 0))) = true := by
  decide

/-- The 24 tori-orthogonality teeth: every kernel element is orthogonal to every torus
class. Shallower than R288's green 64-fact kernel decide. -/
theorem w8_tori_ortho (k : Fin 8) (j : Fin 3) :
    SectorCoset.dot (torClassB j) (nuOf (w8masks.getD k.val 0)) = 0 := by
  have h := List.all_eq_true.mp w8_tori_ortho_nat_all k (List.mem_finRange k)
  have h2 := List.all_eq_true.mp h j (List.mem_finRange j)
  have hnat : ((List.finRange 6).map (fun v =>
      ((torClassMasks.getD j.val 0 >>> v.val) % 2) *
      ((w8masks.getD k.val 0 >>> v.val) % 2))).sum % 2 = 0 := of_decide_eq_true h2
  have hdot : SectorCoset.dot (torClassB j) (nuOf (w8masks.getD k.val 0)) =
      ∑ v : Fin 6, (((((torClassMasks.getD j.val 0 >>> v.val) % 2) *
        ((w8masks.getD k.val 0 >>> v.val) % 2)) : ℕ) : ZMod 2) := by
    dsimp only [SectorCoset.dot, torClassB, nuOf]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [b2_eq_natCast_q, b2_eq_natCast_q, Nat.cast_mul]
  rw [hdot, ← Nat.cast_sum]
  change (((List.finRange 6).map (fun v =>
      ((torClassMasks.getD j.val 0 >>> v.val) % 2) *
      ((w8masks.getD k.val 0 >>> v.val) % 2))).sum : ZMod 2) = 0
  rw [ZMod.natCast_eq_zero_iff]
  exact Nat.dvd_of_mod_eq_zero hnat

/-- Every kernel element is torus-orthogonal: gathered from the teeth. -/
theorem w8_mem_ortho {w : Fin 6 → ZMod 2} (hw : w ∈ W8) (j : Fin 3) :
    SectorCoset.dot (torClassB j) w = 0 := by
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hw
  exact w8_tori_ortho k j

private theorem w8masks_distinct_nat_all :
    (List.finRange 8).all (fun k =>
      (List.finRange 8).all (fun k' =>
        decide (k = k' ∨ (List.finRange 6).any (fun v =>
          decide ((w8masks.getD k.val 0 >>> v.val) % 2 ≠ (w8masks.getD k'.val 0 >>> v.val) % 2))))) = true := by
  decide

/-- The 8 kernel masks are distinct: the 64-pair check, kernel-decided. -/
theorem w8masks_distinct (k k' : Fin 8) :
    nuOf (w8masks.getD k.val 0) = nuOf (w8masks.getD k'.val 0) → k = k' := by
  intro heq
  have h := List.all_eq_true.mp w8masks_distinct_nat_all k (List.mem_finRange k)
  have h2 := List.all_eq_true.mp h k' (List.mem_finRange k')
  rcases of_decide_eq_true h2 with rfl | hany
  · rfl
  · exfalso
    rw [List.any_eq_true] at hany
    obtain ⟨v, _, hv⟩ := hany
    have hne : (w8masks.getD k.val 0 >>> v.val) % 2 ≠ (w8masks.getD k'.val 0 >>> v.val) % 2 :=
      of_decide_eq_true hv
    have hv_eq := congrFun heq v
    dsimp only [nuOf] at hv_eq
    rw [b2_eq_natCast_q, b2_eq_natCast_q] at hv_eq
    rcases Nat.mod_two_eq_zero_or_one (w8masks.getD k.val 0 >>> v.val) with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one (w8masks.getD k'.val 0 >>> v.val) with h2 | h2
    · exact hne (h1.trans h2.symm)
    · rw [h1, h2] at hv_eq; simp at hv_eq
    · rw [h1, h2] at hv_eq; simp at hv_eq
    · exact hne (h1.trans h2.symm)

theorem W8_inj_on :
    Set.InjOn (fun k : Fin 8 => nuOf (w8masks.getD k.val 0)) (Finset.univ : Finset (Fin 8)) := by
  intro a _ b _ hab
  exact w8masks_distinct a b hab

/-- The kernel card: W8 carries exactly 8 classes. -/
theorem W8_card : W8.card = 8 := by
  have hW : W8 = Finset.image (fun k : Fin 8 => nuOf (w8masks.getD k.val 0)) Finset.univ :=
    rfl
  rw [hW, Finset.card_image_of_injOn W8_inj_on, Finset.card_univ, Fintype.card_fin]

/-! ## Section C — the label law: the quotient is the torus parity -/

/-- THE LABEL LAW: two classes carry the same label iff they differ by a kernel element.
The forward direction is R288's 64-fact `r288_zero_pair_to_mem` read through dot
additivity; the backward direction is the gathered tori teeth. -/
theorem lbl_eq_iff (mu nu : Fin 6 → ZMod 2) :
    lbl mu = lbl nu ↔ mu + nu ∈ W8 := by
  constructor
  · intro he
    refine r288_zero_pair_to_mem (mu + nu) (fun k => ?_)
    have h1 : SectorCoset.dot (torClassB k) mu = SectorCoset.dot (torClassB k) nu :=
      congrFun he k
    rw [dot_add_right, h1]
    exact SectorCoset.zmod2_add_self _
  · intro hw
    funext k
    have h2 : SectorCoset.dot (torClassB k) mu + SectorCoset.dot (torClassB k) nu = 0 := by
      rw [← dot_add_right]
      exact w8_mem_ortho hw k
    have hb : SectorCoset.dot (torClassB k) nu + SectorCoset.dot (torClassB k) nu = 0 :=
      SectorCoset.zmod2_add_self _
    show SectorCoset.dot (torClassB k) mu = SectorCoset.dot (torClassB k) nu
    calc SectorCoset.dot (torClassB k) mu
        = SectorCoset.dot (torClassB k) mu + 0 := by ring
      _ = SectorCoset.dot (torClassB k) mu
          + (SectorCoset.dot (torClassB k) nu + SectorCoset.dot (torClassB k) nu) := by rw [hb]
      _ = (SectorCoset.dot (torClassB k) mu + SectorCoset.dot (torClassB k) nu)
          + SectorCoset.dot (torClassB k) nu := by ring
      _ = 0 + SectorCoset.dot (torClassB k) nu := by rw [h2]
      _ = SectorCoset.dot (torClassB k) nu := by ring

/-- THE CANONICAL INDEX: the dual coset depends on the class exactly through the label.
R288's `r288_coset_structure` and the label law, fused. -/
theorem coset_lbl_iff (mu nu : Fin 6 → ZMod 2) :
    cosetMap mu = cosetMap nu ↔ lbl mu = lbl nu := by
  have h1 : cosetMap mu = cosetMap nu ↔ mu + nu ∈ W8 := r288_coset_structure mu nu
  rw [h1, lbl_eq_iff]

/-- The section law: `sec` is a right inverse of the label map, by the 24-point decide. -/
theorem lbl_sec (t : Fin 3 → ZMod 2) : lbl (sec t) = t := by
  funext k
  fin_cases k <;>
  · dsimp only [lbl, SectorCoset.dot, torClassB, nuOf, sec]
    rw [Fin.sum_univ_six]
    simp [torClassMasks, b2_eq_natCast_q]

/-! ## Section D — the fiber machinery: the W8-translate form of every label fiber -/

/-- The constant-sum utility over ℤ, in mul form: kills every smul-shape issue at once. -/
theorem sum_const_mul {α : Type*} (s : Finset α) (b : ℤ) :
    ∑ _x ∈ s, b = ((s.card : ℕ) : ℤ) * b := by
  simp [Finset.sum_const]

/-- Membership in a W8-translate is the kernel-pair law: pure F₂ algebra. -/
theorem mem_coset_iff (mu nu : Fin 6 → ZMod 2) :
    mu ∈ Finset.image (fun w => nu + w) W8 ↔ mu + nu ∈ W8 := by
  constructor
  · intro h
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h
    have heq : (nu + w) + nu = w := by
      funext i
      have hb : nu i + nu i = 0 := SectorCoset.zmod2_add_self _
      simp only [Pi.add_apply]
      calc nu i + w i + nu i = (nu i + nu i) + w i := by ring
        _ = 0 + w i := by rw [hb]
        _ = w i := by ring
    rw [heq]
    exact hw
  · intro h
    refine Finset.mem_image.mpr ⟨mu + nu, h, ?_⟩
    funext i
    have hb : nu i + nu i = 0 := SectorCoset.zmod2_add_self _
    simp only [Pi.add_apply]
    calc nu i + (mu i + nu i) = (nu i + nu i) + mu i := by ring
      _ = 0 + mu i := by rw [hb]
      _ = mu i := by ring

/-- Translation by nu is injective on classes (F₂ cancellation, R288 calc idiom). -/
theorem trans_inj (nu : Fin 6 → ZMod 2) {w w' : Fin 6 → ZMod 2}
    (h : nu + w = nu + w') : w = w' := by
  funext i
  have h2 := congrFun h i
  simp only [Pi.add_apply] at h2
  have hb : nu i + nu i = 0 := SectorCoset.zmod2_add_self _
  calc w i = 0 + w i := by ring
    _ = (nu i + nu i) + w i := by rw [hb]
    _ = (nu i + w i) + nu i := by ring
    _ = (nu i + w' i) + nu i := by rw [h2]
    _ = (nu i + nu i) + w' i := by ring
    _ = 0 + w' i := by rw [hb]
    _ = w' i := by ring

theorem trans_inj_on (nu : Fin 6 → ZMod 2) :
    Set.InjOn (fun w => nu + w) (W8 : Set (Fin 6 → ZMod 2)) := by
  intro a _ b _ hab
  exact trans_inj nu hab

/-- Every label fiber is a W8-translate: the fiber law, in the canonical index. -/
theorem lbl_fiber_eq (nu : Fin 6 → ZMod 2) :
    Finset.univ.filter (fun mu => lbl mu = lbl nu) = Finset.image (fun w => nu + w) W8 := by
  ext mu
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_coset_iff, ← lbl_eq_iff]

/-- Every label fiber carries exactly 8 classes. -/
theorem lbl_fiber_card (nu : Fin 6 → ZMod 2) :
    (Finset.univ.filter (fun mu => lbl mu = lbl nu)).card = 8 := by
  rw [lbl_fiber_eq, Finset.card_image_of_injOn (trans_inj_on nu), W8_card]

/-- THE MULTIPLICITY: every label fiber over the image carries exactly 8 classes —
the 8-fold multiplicity law itself. -/
theorem lbl_multiplicity (t : Fin 3 → ZMod 2) (ht : t ∈ T) :
    (Finset.univ.filter (fun mu => lbl mu = t)).card = 8 := by
  obtain ⟨nu, -, hnu⟩ := Finset.mem_image.mp ht
  rw [← hnu]
  exact lbl_fiber_card nu

/-! ## Section E — the partition: the class space is the disjoint union of the fibers -/

/-- The partition identity: the 64 classes are the disjoint union of the 8 label fibers. -/
theorem lbl_fiber_bUnion :
    Finset.univ =
      T.biUnion (fun t => Finset.univ.filter (fun mu => lbl mu = t)) := by
  ext mu
  constructor
  · intro _
    exact Finset.mem_biUnion.mpr
      ⟨lbl mu, Finset.mem_image.mpr ⟨mu, Finset.mem_univ _, rfl⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  · intro _
    exact Finset.mem_univ _

/-- Distinct labels have disjoint fibers. -/
theorem lbl_fiber_pairwise :
    Set.PairwiseDisjoint (T : Set (Fin 3 → ZMod 2))
      (fun t => Finset.univ.filter (fun mu => lbl mu = t)) := by
  intro t _ t' _ hne
  simp only [Function.onFun, Finset.disjoint_right]
  intro mu hmu hmu'
  have h1 := (Finset.mem_filter.mp hmu).2
  have h2 := (Finset.mem_filter.mp hmu').2
  exact hne (h2.symm.trans h1)

/-! ## Section F — the counting corollary and the quotient-sum capstones -/

/-- THE COUNTING COROLLARY: there are exactly 8 quotient classes (8 labels), counted
honestly — 64 classes = 8 fibers × 8 classes per fiber. -/
theorem T_card : T.card = 8 := by
  have hL : ∑ _mu ∈ (Finset.univ : Finset (Fin 6 → ZMod 2)), (1 : ℤ) = 64 := by
    simp [Finset.sum_const]
  have hsum1 : ∑ _mu ∈ (T.biUnion (fun t => Finset.univ.filter (fun mu => lbl mu = t))),
      (1 : ℤ) = ∑ t ∈ T, ∑ _mu ∈ (Finset.univ.filter (fun mu => lbl mu = t)), (1 : ℤ) :=
    Finset.sum_biUnion lbl_fiber_pairwise
  have hR : ∑ t ∈ T, ∑ _mu ∈ (Finset.univ.filter (fun mu => lbl mu = t)), (1 : ℤ)
      = ((T.card : ℕ) : ℤ) * 8 := by
    have hStep : ∑ t ∈ T, ∑ _mu ∈ (Finset.univ.filter (fun mu => lbl mu = t)), (1 : ℤ)
        = ∑ _t ∈ T, (8 : ℤ) :=
      Finset.sum_congr rfl (fun t ht => by
        simp [Finset.sum_const, lbl_multiplicity t ht])
    rw [hStep]
    simp [Finset.sum_const]
  have heq : (64 : ℤ) = ((T.card : ℕ) : ℤ) * 8 := by
    rw [← hR, ← hsum1, ← lbl_fiber_bUnion, ← hL]
  omega

/-- THE QUOTIENT-SUM CAPSTONE: for every function on the label space, the 64-class sum
regroups 8-fold over the 8 quotient classes. The general form of the 8-fold multiplicity
regrouping. -/
theorem r289_quotient_sum (h : (Fin 3 → ZMod 2) → ℤ) :
    ∑ mu, h (lbl mu) = 8 * ∑ t ∈ T, h t := by
  have hsum : ∑ mu ∈ (T.biUnion (fun t => Finset.univ.filter (fun mu => lbl mu = t))),
      h (lbl mu) = ∑ t ∈ T, ∑ mu ∈ (Finset.univ.filter (fun mu => lbl mu = t)), h (lbl mu) :=
    Finset.sum_biUnion lbl_fiber_pairwise
  have hInner : ∀ t ∈ T,
      ∑ mu ∈ (Finset.univ.filter (fun mu => lbl mu = t)), h (lbl mu) = 8 * h t := by
    intro t ht
    have hcon : ∀ mu ∈ (Finset.univ.filter (fun mu => lbl mu = t)), h (lbl mu) = h t := by
      intro mu hmu
      rw [(Finset.mem_filter.mp hmu).2]
    rw [Finset.sum_congr rfl hcon, sum_const_mul, lbl_multiplicity t ht]
    rfl
  rw [lbl_fiber_bUnion, hsum, Finset.sum_congr rfl (fun t ht => hInner t ht), Finset.mul_sum]

/-- THE T6 READING: the unweighted dual-book sum over the class space regroups 8-fold
over the canonical transversal cosets — the honest named-debt discharge. The sgn-weighted
R288 sum does not descend to the quotient (the weight lives on the class); the
unweighted coset-sum is the reading that does, and here is the law. -/
theorem r289_t6_regroup (p q : ℤ) :
    ∑ mu, ∑ F ∈ cosetMap mu, mono p q F
      = 8 * ∑ t ∈ T, ∑ F ∈ cosetMap (sec t), mono p q F := by
  have h : ∑ mu, ∑ F ∈ cosetMap (sec (lbl mu)), mono p q F
      = 8 * ∑ t ∈ T, ∑ F ∈ cosetMap (sec t), mono p q F :=
    r289_quotient_sum (fun t => ∑ F ∈ cosetMap (sec t), mono p q F)
  have hcongr : ∑ mu, ∑ F ∈ cosetMap mu, mono p q F
      = ∑ mu, ∑ F ∈ cosetMap (sec (lbl mu)), mono p q F :=
    Finset.sum_congr rfl (fun mu _ => by
      rw [(coset_lbl_iff mu (sec (lbl mu))).mpr (lbl_sec (lbl mu)).symm])
  rw [hcongr, h]

#print axioms r289_quotient_sum
#print axioms r289_t6_regroup
#print axioms T_card
#print axioms lbl_multiplicity
#print axioms coset_lbl_iff
#print axioms lbl_eq_iff
#print axioms W8_card

end QuotientSum
