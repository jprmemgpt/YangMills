/-
R283 — THE SECTOR-COSET THEOREM IN ITS MOST IRREDUCIBLE FORM (SectorCoset_R283.lean)
Target on Monty: YangMills/DualBook/SectorCoset.lean
Author: Gen, the 247th ask, Mon 2026-12-07 (CT).
Baseline pin: 24d05e80ad0353e01fbb5fe7c06d3bc1 (the C99 snapshot baseline).
Green layer underneath: R282 pre-rung at 165012a (LambertDischarge swept, FullComposite
98/98 modules green, 0 errors, zero unsolved, notary clean on
[propext, Classical.choice, Quot.sound] only).
-/

import Mathlib

namespace SectorCoset

open Finset

/-! ## Section A — the sign character on F_2, the pairing, the character sums -/

/-- The sign character on `ZMod 2`: `sgn 0 = 1`, `sgn 1 = -1`. -/
def sgn (x : ZMod 2) : ℤ := if x = 0 then 1 else -1

lemma sgn_zero : sgn 0 = 1 := by simp [sgn]

lemma sgn_one : sgn 1 = -1 := by simp [sgn]

lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

/-- Every element of `ZMod 2` is `0` or `1`. -/
lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

lemma sgn_add (x y : ZMod 2) : sgn (x + y) = sgn x * sgn y := by
  fin_cases x <;> fin_cases y <;> decide

lemma sgn_sum {ι : Type*} [DecidableEq ι] {s : Finset ι} {f : ι → ZMod 2} :
    sgn (∑ i ∈ s, f i) = ∏ i ∈ s, sgn (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [sgn]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, sgn_add, ih]

/-- The standard F_2 pairing (the dot product). -/
def dot {n : ℕ} (x y : Fin n → ZMod 2) : ZMod 2 := ∑ i, x i * y i

lemma dot_comm {n : ℕ} (x y : Fin n → ZMod 2) : dot x y = dot y x := by
  simp only [dot, mul_comm]

lemma dot_add_left {n : ℕ} (x y z : Fin n → ZMod 2) : dot (x + y) z = dot x z + dot y z := by
  simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma dot_add_right {n : ℕ} (x y z : Fin n → ZMod 2) : dot x (y + z) = dot x y + dot x z := by
  simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma dot_zero_left {n : ℕ} (y : Fin n → ZMod 2) : dot 0 y = 0 := by
  simp [dot]

lemma dot_zero_right {n : ℕ} (x : Fin n → ZMod 2) : dot x 0 = 0 := by
  simp [dot]

/-- On the annihilator of `v`, the character sum over a code counts the code. -/
lemma sum_sgn_of_annihilated {n : ℕ} (C : Finset (Fin n → ZMod 2)) (v : Fin n → ZMod 2)
    (h : ∀ S ∈ C, dot S v = 0) : (∑ S ∈ C, sgn (dot S v)) = (C.card : ℤ) := by
  rw [Finset.sum_congr rfl (fun S hS => by rw [h S hS, sgn_zero]),
    Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Off the annihilator, the character sum over a code vanishes: the involution
`S ↦ S + S0` (with `S0` the witness) pairs every term against its own negation. -/
lemma sum_sgn_eq_zero {n : ℕ} (C : Finset (Fin n → ZMod 2)) (hCadd : ∀ a ∈ C, ∀ b ∈ C, a + b ∈ C)
    (v : Fin n → ZMod 2) (S0 : Fin n → ZMod 2) (hS0 : S0 ∈ C) (hS0v : dot S0 v = 1) :
    (∑ S ∈ C, sgn (dot S v)) = 0 := by
  have hcan : ∀ S ∈ C, (S + S0) + S0 = S := by
    intro S _
    funext i
    rw [Pi.add_apply, Pi.add_apply, add_assoc, zmod2_add_self, add_zero]
  have himg : C.image (fun S => S + S0) = C := by
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨S, hS, rfl⟩
      exact hCadd S hS S0 hS0
    · intro hx
      exact ⟨x + S0, hCadd x hx S0 hS0, hcan x hx⟩
  have hinj : ∀ a ∈ C, ∀ b ∈ C, (a + S0) = (b + S0) → a = b := by
    intro a ha b hb h
    rw [← hcan a ha, ← hcan b hb, h]
  have hkey : (∑ S ∈ C, sgn (dot S v)) = (∑ S ∈ C, sgn (dot (S + S0) v)) := by
    conv_lhs => rw [← himg]
    rw [Finset.sum_image hinj]
  have hY : (∑ S ∈ C, sgn (dot (S + S0) v)) = -(∑ S ∈ C, sgn (dot S v)) := by
    rw [Finset.sum_congr rfl (fun S _ => by
        rw [dot_add_left, hS0v, sgn_add, sgn_one]),
      ← Finset.sum_mul]
    ring
  linarith

/-! ## Section B — the two-element sum, the filter lemmas, the product split -/

lemma univ_zmod_two : (univ : Finset (ZMod 2)) = insert 0 (insert 1 (∅ : Finset (ZMod 2))) := by
  ext x
  simp
  exact zmod2_cases x

lemma sum_zmod_two (f : ZMod 2 → ℤ) : ∑ b, f b = f 0 + f 1 := by
  rw [univ_zmod_two, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  simp

lemma filter_insert_pos {ι : Type*} [DecidableEq ι] {P : ι → Prop} [DecidablePred P]
    {a : ι} {s : Finset ι} (hP : P a) :
    (insert a s).filter P = insert a (s.filter P) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_insert]
  by_cases hxa : x = a
  · subst hxa; simp [hP]
  · simp [hxa]

lemma filter_insert_neg {ι : Type*} [DecidableEq ι] {P : ι → Prop} [DecidablePred P]
    {a : ι} {s : Finset ι} (hP : ¬ P a) :
    (insert a s).filter P = s.filter P := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_insert]
  by_cases hxa : x = a
  · subst hxa; simp [hP]
  · simp [hxa]

/-- The product split: a product of two-way choices factors through the two filters. -/
lemma prod_ite_split {ι : Type*} [DecidableEq ι] (s : Finset ι) (P : ι → Prop) [DecidablePred P]
    (f g : ι → ℤ) :
    ∏ i ∈ s, (if P i then f i else g i)
      = (∏ i ∈ s.filter P, f i) * (∏ i ∈ s.filter (fun i => ¬ P i), g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    by_cases hP : P a
    · rw [Finset.prod_insert ha, if_pos hP, filter_insert_pos hP,
        Finset.prod_insert (fun h' => ha ((Finset.mem_filter.mp h').1)),
        filter_insert_neg (fun h' => h' hP), ih]
      ring
    · rw [Finset.prod_insert ha, if_neg hP, filter_insert_neg hP,
        filter_insert_pos (P := fun i => ¬ P i) hP,
        Finset.prod_insert (fun h' => ha ((Finset.mem_filter.mp h').1)), ih]
      ring

/-! ## Section C — support, weight, the monomial basis, the expansion heart -/

/-- The support of a configuration (the coordinates where it is `1`). -/
def supp {n : ℕ} (F : Fin n → ZMod 2) : Finset (Fin n) := univ.filter (fun i => F i = 1)

/-- The weight (the number of ones). -/
def wt {n : ℕ} (F : Fin n → ZMod 2) : ℕ := (supp F).card

/-- The weight monomial `mono p q F = q^(n - wt F) * p^(wt F)` in product form. -/
def mono {n : ℕ} (p q : ℤ) (F : Fin n → ZMod 2) : ℤ := ∏ i, (if F i = 1 then p else q)

/-- The MacWilliams monomial `mw p q S = (q+p)^(n - wt S) * (q-p)^(wt S)` in product form. -/
def mw {n : ℕ} (p q : ℤ) (S : Fin n → ZMod 2) : ℤ := ∏ i, (if S i = 1 then q - p else q + p)

lemma mono_ite_split {n : ℕ} (p q : ℤ) (F : Fin n → ZMod 2) :
    mono p q F
      = (∏ i ∈ univ.filter (fun i => F i = 1), p) * (∏ i ∈ univ.filter (fun i => F i = 0), q) := by
  have hnot1 : univ.filter (fun i => ¬ (F i = 1)) = univ.filter (fun i => F i = 0) := by
    refine Finset.filter_congr (fun i _ => ?_)
    rcases zmod2_cases (F i) with h | h <;> simp [h]
  rw [show mono p q F = ∏ i, (if F i = 1 then p else q) from rfl,
    prod_ite_split univ (fun i => F i = 1) (fun _ => p) (fun _ => q), hnot1]

lemma dot_eq_supp_sum {n : ℕ} (S F : Fin n → ZMod 2) : dot S F = ∑ i ∈ supp F, S i := by
  have h : (∑ i, S i * F i) = ∑ i, if F i = 1 then S i else 0 := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rcases zmod2_cases (F i) with h | h <;> simp [h]
  rw [dot, h, ← Finset.sum_filter, supp]

lemma mw_eq_prod {n : ℕ} (p q : ℤ) (S : Fin n → ZMod 2) :
    mw p q S = ∏ i, (q + sgn (S i) * p) := by
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rcases zmod2_cases (S i) with h | h
  · rw [h, sgn_zero]; simp
  · rw [h, sgn_one]; simp; ring

/-- THE EXPANSION HEART. The character sum of the monomial basis over the whole
space is the MacWilliams monomial. This is the F_2 Fourier transform of the
weight enumerator, proved by the product-of-sums expansion. -/
theorem mw_eq_sum {n : ℕ} (p q : ℤ) (S : Fin n → ZMod 2) :
    mw p q S = ∑ F, sgn (dot S F) * mono p q F := by
  have hstep : ∀ i : Fin n,
      (q + sgn (S i) * p) = ∑ b : ZMod 2, (if b = 0 then q else sgn (S i) * p) := by
    intro i
    rw [sum_zmod_two (fun b => if b = 0 then q else sgn (S i) * p)]
    simp
  have hprod : (∏ i : Fin n, (q + sgn (S i) * p))
      = ∏ i : Fin n, (∑ b : ZMod 2, (if b = 0 then q else sgn (S i) * p)) :=
    Finset.prod_congr rfl (fun i _ => hstep i)
  rw [mw_eq_prod, hprod, Finset.prod_univ_sum]
  refine Finset.sum_congr Fintype.piFinset_univ (fun F _ => ?_)
  have hnot0 : univ.filter (fun i => ¬ (F i = 0)) = supp F := by
    refine Finset.filter_congr (fun i _ => ?_)
    rcases zmod2_cases (F i) with h | h <;> simp [h]
  rw [prod_ite_split univ (fun i => F i = 0) (fun _ => q) (fun i => sgn (S i) * p),
    hnot0, Finset.prod_mul_distrib, ← sgn_sum, dot_eq_supp_sum, mono_ite_split p q F,
    show univ.filter (fun i => F i = 1) = supp F from rfl]
  ring

/-! ## Section D — the coset, the dual code, THE POISSON STONE -/

/-- The dual code (the annihilator) as a Finset. -/
def perpOf {n : ℕ} (C : Finset (Fin n → ZMod 2)) : Finset (Fin n → ZMod 2) :=
  univ.filter (fun v => ∀ S ∈ C, dot S v = 0)

/-- The affine coset (a translate of a code). -/
def shiftOf {n : ℕ} (t : Fin n → ZMod 2) (D : Finset (Fin n → ZMod 2)) :
    Finset (Fin n → ZMod 2) := D.image (fun v => t + v)

lemma shift_add_cancel {n : ℕ} (t F : Fin n → ZMod 2) : F + t + t = F := by
  have htt : t + t = 0 := funext (fun i => zmod2_add_self (t i))
  rw [add_assoc, htt, add_zero]

lemma add_shift_cancel {n : ℕ} (t v : Fin n → ZMod 2) : t + v + t = v := by
  have htt : t + t = 0 := funext (fun i => zmod2_add_self (t i))
  rw [add_assoc, add_comm v t, ← add_assoc, htt, zero_add]

lemma mem_shiftOf {n : ℕ} (t : Fin n → ZMod 2) (D : Finset (Fin n → ZMod 2))
    (F : Fin n → ZMod 2) : F ∈ shiftOf t D ↔ F + t ∈ D := by
  simp only [shiftOf, Finset.mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [add_shift_cancel]; exact hv
  · intro h
    refine ⟨F + t, h, ?_⟩
    rw [add_comm t (F + t), add_assoc, (funext (fun i => zmod2_add_self (t i)) : t + t = 0),
      add_zero]

lemma zero_mem_perpOf {n : ℕ} (C : Finset (Fin n → ZMod 2)) : 0 ∈ perpOf C := by
  simp [perpOf, dot_zero_right]

lemma perpOf_add {n : ℕ} (C : Finset (Fin n → ZMod 2)) (v w : Fin n → ZMod 2)
    (hv : v ∈ perpOf C) (hw : w ∈ perpOf C) : v + w ∈ perpOf C := by
  have h1 := (Finset.mem_filter.mp hv).2
  have h2 := (Finset.mem_filter.mp hw).2
  simp only [perpOf, Finset.mem_filter, Finset.mem_univ, true_and]
  intro S hS
  rw [dot_add_right, h1 S hS, h2 S hS, add_zero]

/-- THE POISSON STONE. The affine-coset MacWilliams identity on F_2^n: the size of
the code times the monomial sum over the twist coset of the dual code equals the
twisted MacWilliams sum over the code. -/
theorem coset_poisson {n : ℕ} (C : Finset (Fin n → ZMod 2)) (hC0 : 0 ∈ C)
    (hCadd : ∀ a ∈ C, ∀ b ∈ C, a + b ∈ C) (t : Fin n → ZMod 2) (p q : ℤ) :
    (C.card : ℤ) * ∑ F ∈ shiftOf t (perpOf C), mono p q F
      = ∑ S ∈ C, sgn (dot S t) * mw p q S := by
  have key : ∀ F ∈ shiftOf t (perpOf C), (∑ S ∈ C, sgn (dot S (F + t))) = (C.card : ℤ) := by
    intro F hF
    have hFp := (mem_shiftOf t (perpOf C) F).mp hF
    have hann : ∀ S ∈ C, dot S (F + t) = 0 := (Finset.mem_filter.mp hFp).2
    exact sum_sgn_of_annihilated C (F + t) hann
  have key0 : ∀ F ∉ shiftOf t (perpOf C), (∑ S ∈ C, sgn (dot S (F + t))) = 0 := by
    intro F hF
    have hFp : F + t ∉ perpOf C := fun h => hF ((mem_shiftOf t (perpOf C) F).mpr h)
    have hnp : ¬ (∀ S ∈ C, dot S (F + t) = 0) := by
      intro hall
      exact hFp (Finset.mem_filter.mpr ⟨Finset.mem_univ (F + t), hall⟩)
    push Not at hnp
    rcases hnp with ⟨S, hSC, hSne⟩
    have hS1 : dot S (F + t) = 1 := by
      rcases zmod2_cases (dot S (F + t)) with h | h
      · exact absurd h hSne
      · exact h
    exact sum_sgn_eq_zero C hCadd (F + t) S hSC hS1
  have hL : (C.card : ℤ) * ∑ F ∈ shiftOf t (perpOf C), mono p q F
      = ∑ F ∈ shiftOf t (perpOf C), ∑ S ∈ C, mono p q F * sgn (dot S (F + t)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun F hF => ?_)
    rw [← key F hF, Finset.sum_mul,
      Finset.sum_congr rfl (fun S _ => mul_comm (sgn (dot S (F + t))) (mono p q F))]
  have hExt : ∑ F ∈ shiftOf t (perpOf C), ∑ S ∈ C, mono p q F * sgn (dot S (F + t))
      = ∑ F, ∑ S ∈ C, mono p q F * sgn (dot S (F + t)) := by
    refine Finset.sum_subset (Finset.subset_univ _) (fun F _ hFnot => ?_)
    have hfac : ∑ S ∈ C, mono p q F * sgn (dot S (F + t))
        = mono p q F * ∑ S ∈ C, sgn (dot S (F + t)) :=
      (Finset.mul_sum C _ _).symm
    rw [hfac, key0 F hFnot, mul_zero]
  have hSwap : ∑ F, ∑ S ∈ C, mono p q F * sgn (dot S (F + t))
      = ∑ S ∈ C, ∑ F, mono p q F * sgn (dot S F) * sgn (dot S t) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun S _ => ?_)
    refine Finset.sum_congr rfl (fun F _ => by
      rw [dot_add_right, sgn_add, mul_assoc])
  have hFac : ∑ S ∈ C, ∑ F, mono p q F * sgn (dot S F) * sgn (dot S t)
      = ∑ S ∈ C, sgn (dot S t) * mw p q S := by
    refine Finset.sum_congr rfl (fun S _ => ?_)
    rw [← Finset.sum_mul,
      Finset.sum_congr rfl (fun F _ => mul_comm (mono p q F) (sgn (dot S F))),
      ← mw_eq_sum p q S, mul_comm]
  rw [hL, hExt, hSwap, hFac]

/-! ## Section E — orthogonality on the full group, the sector resolution, the capstone -/

lemma card_fun_zmod2 {m : ℕ} : Fintype.card (Fin m → ZMod 2) = 2 ^ m := by
  have hcardz : Fintype.card (ZMod 2) = 2 := Fintype.card_fin 2
  rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hcardz]

lemma exists_dot_eq_one {m : ℕ} (v : Fin m → ZMod 2) (hv : v ≠ 0) :
    ∃ mu0 : Fin m → ZMod 2, dot v mu0 = 1 := by
  have hj : ∃ j : Fin m, v j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hv (funext (fun j => hcon j))
  rcases hj with ⟨j, hj1⟩
  have hvj : v j = 1 := by
    rcases zmod2_cases (v j) with h | h
    · exact absurd h hj1
    · exact h
  refine ⟨fun i => if i = j then 1 else 0, ?_⟩
  rw [show dot v (fun i => if i = j then 1 else 0)
      = ∑ i, v i * (if i = j then 1 else 0) from rfl,
    Finset.sum_eq_single j (fun i _ hij => by rw [if_neg hij, mul_zero])
      (fun h => absurd (Finset.mem_univ j) h),
    if_pos rfl, hvj, mul_one]

lemma sum_sgn_univ {m : ℕ} (v : Fin m → ZMod 2) (hv : v ≠ 0) : (∑ mu, sgn (dot v mu)) = 0 := by
  rcases exists_dot_eq_one v hv with ⟨mu0, hmu0⟩
  have h1 : (∑ mu, sgn (dot v mu)) = ∑ mu, sgn (dot mu v) :=
    Finset.sum_congr rfl (fun mu _ => by rw [dot_comm])
  rw [h1]
  exact sum_sgn_eq_zero univ (fun a _ b _ => Finset.mem_univ (a + b)) v mu0
    (Finset.mem_univ mu0) (by rw [dot_comm]; exact hmu0)

/-- Character orthogonality on the full group F_2^m. -/
lemma char_ortho {m : ℕ} (c c' : Fin m → ZMod 2) :
    (∑ mu, sgn (dot c mu) * sgn (dot c' mu)) = if c = c' then 2 ^ m else 0 := by
  have hcomb : (∑ mu, sgn (dot c mu) * sgn (dot c' mu)) = ∑ mu, sgn (dot (c + c') mu) := by
    rw [Finset.sum_congr rfl (fun mu _ => by rw [← sgn_add, ← dot_add_left])]
  rw [hcomb]
  by_cases hc : c + c' = 0
  · have hc'eq : c = c' := by
      have hcc : c + c = 0 := funext (fun i => zmod2_add_self (c i))
      rw [← zero_add c', ← hcc, add_assoc, hc, add_zero]
    rw [if_pos hc'eq, hc,
      Finset.sum_congr rfl (fun mu _ => by rw [dot_zero_left, sgn_zero]),
      Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, card_fun_zmod2]
    norm_cast
  · rw [if_neg (fun hceq => hc (by rw [hceq]; exact funext (fun i => zmod2_add_self (c' i))))]
    exact sum_sgn_univ (c + c') hc

/-- THE SECTOR RESOLUTION. With the class map and the paired twist lifts, each
class sector of the MacWilliams side resolves the Walsh-c sum of the coset
enumerators, with the scalar 2^m. -/
theorem sector_resolution {n m : ℕ} (C : Finset (Fin n → ZMod 2)) (hC0 : 0 ∈ C)
    (hCadd : ∀ a ∈ C, ∀ b ∈ C, a + b ∈ C)
    (phi : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (that : (Fin m → ZMod 2) → (Fin n → ZMod 2))
    (hPair : ∀ mu, ∀ S ∈ C, sgn (dot S (that mu)) = sgn (dot (phi S) mu))
    (c : Fin m → ZMod 2) (p q : ℤ) :
    (2 ^ m : ℤ) * ∑ S ∈ C.filter (fun S => phi S = c), mw p q S
      = (C.card : ℤ) * ∑ mu, sgn (dot c mu) * ∑ F ∈ shiftOf (that mu) (perpOf C), mono p q F := by
  have hP : ∀ mu, (C.card : ℤ) * ∑ F ∈ shiftOf (that mu) (perpOf C), mono p q F
      = ∑ S ∈ C, sgn (dot S (that mu)) * mw p q S :=
    fun mu => coset_poisson C hC0 hCadd (that mu) p q
  have hR : (C.card : ℤ) * ∑ mu, sgn (dot c mu) * ∑ F ∈ shiftOf (that mu) (perpOf C), mono p q F
      = ∑ mu, ∑ S ∈ C, sgn (dot c mu) * sgn (dot (phi S) mu) * mw p q S := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun mu _ => ?_)
    rw [mul_left_comm, hP mu, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun S hS => by rw [hPair mu S hS, mul_assoc])
  rw [hR, Finset.sum_comm]
  have h1 : (∑ S ∈ C, ∑ mu, sgn (dot c mu) * sgn (dot (phi S) mu) * mw p q S)
      = ∑ S ∈ C, (if c = phi S then (2 ^ m : ℤ) else 0) * mw p q S := by
    refine Finset.sum_congr rfl (fun S _ => ?_)
    rw [← Finset.sum_mul, char_ortho c (phi S)]
  have h2 : (∑ S ∈ C, (if c = phi S then (2 ^ m : ℤ) else 0) * mw p q S)
      = ∑ S ∈ C.filter (fun S => phi S = c), (if c = phi S then (2 ^ m : ℤ) else 0) * mw p q S := by
    symm
    refine Finset.sum_subset (Finset.filter_subset (fun S => phi S = c) C) (fun S hS hSnot => ?_)
    have hphi : phi S ≠ c := fun hc => hSnot (Finset.mem_filter.mpr ⟨hS, hc⟩)
    rw [if_neg (fun hceq => hphi hceq.symm), zero_mul]
  have h3 : (∑ S ∈ C.filter (fun S => phi S = c), (if c = phi S then (2 ^ m : ℤ) else 0) * mw p q S)
      = (2 ^ m : ℤ) * ∑ S ∈ C.filter (fun S => phi S = c), mw p q S := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun S hS => ?_)
    rw [if_pos ((Finset.mem_filter.mp hS).2.symm)]
  rw [h1, h2, h3]

/-- The power-form bridge: the MacWilliams monomial in the receipts' shape. -/
lemma supp_compl_card {n : ℕ} (F : Fin n → ZMod 2) : (supp F).card + (univ \ supp F).card = n := by
  have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (supp F))
  rw [Finset.card_univ, Fintype.card_fin] at h
  omega

lemma mw_eq_pow {n : ℕ} (p q : ℤ) (S : Fin n → ZMod 2) :
    mw p q S = (q + p) ^ (n - wt S) * (q - p) ^ (wt S) := by
  have hns : univ.filter (fun i => ¬ (S i = 1)) = univ \ supp S := by
    rw [Finset.sdiff_eq_filter]
    refine Finset.filter_congr (fun i _ => ?_)
    simp [supp]
  have hwt : wt S = (supp S).card := rfl
  have hcard := supp_compl_card S
  rw [show mw p q S = ∏ i, (if S i = 1 then q - p else q + p) from rfl,
    prod_ite_split univ (fun i => S i = 1) (fun _ => q - p) (fun _ => q + p),
    show univ.filter (fun i => S i = 1) = supp S from rfl, hns,
    Finset.prod_const, Finset.prod_const, hwt]
  have hexp : (univ \ supp S).card = n - (supp S).card := by omega
  rw [hexp]
  ring

lemma mono_eq_pow {n : ℕ} (p q : ℤ) (F : Fin n → ZMod 2) :
    mono p q F = q ^ (n - wt F) * p ^ (wt F) := by
  have hns : univ.filter (fun i => F i = 0) = univ \ supp F := by
    rw [Finset.sdiff_eq_filter]
    refine Finset.filter_congr (fun i _ => ?_)
    rcases zmod2_cases (F i) with h | h <;> simp [supp, h]
  have hwt : wt F = (supp F).card := rfl
  have hcard := supp_compl_card F
  rw [mono_ite_split p q F,
    show univ.filter (fun i => F i = 1) = supp F from rfl, hns,
    Finset.prod_const, Finset.prod_const, hwt]
  have hexp : (univ \ supp F).card = n - (supp F).card := by omega
  rw [hexp]
  ring

/-- THE 4D CAPSTONE. The certified finite-volume identity in its most irreducible
form: at (n, m, |C|) = (96, 6, 2^51), for every class c and every integer point
(p, q), the class-c sector MacWilliams sum (in the receipts' power form, grouped
by weight into the ZA_c tables) equals 2^45 times the Walsh-c sum of the
twist-coset enumerators. -/
theorem r283_sector_coset_finite_volume
    (C : Finset (Fin 96 → ZMod 2)) (hC0 : 0 ∈ C)
    (hCadd : ∀ a ∈ C, ∀ b ∈ C, a + b ∈ C) (hcard : C.card = 2 ^ 51)
    (phi : (Fin 96 → ZMod 2) → (Fin 6 → ZMod 2))
    (that : (Fin 6 → ZMod 2) → (Fin 96 → ZMod 2))
    (hPair : ∀ mu, ∀ S ∈ C, sgn (dot S (that mu)) = sgn (dot (phi S) mu))
    (c : Fin 6 → ZMod 2) (p q : ℤ) :
    (2 ^ 45 : ℤ) * ∑ mu, sgn (dot c mu) *
        ∑ F ∈ shiftOf (that mu) (perpOf C), mono p q F
      = ∑ S ∈ C.filter (fun S => phi S = c),
          (q + p) ^ (96 - wt S) * (q - p) ^ (wt S) := by
  have hcancel : ∑ S ∈ C.filter (fun S => phi S = c), mw p q S
      = (2 ^ 45 : ℤ) * ∑ mu, sgn (dot c mu) *
          ∑ F ∈ shiftOf (that mu) (perpOf C), mono p q F := by
    have hsr := sector_resolution C hC0 hCadd phi that hPair c p q
    rw [hcard, Nat.cast_pow] at hsr
    have hpow : ((2 : ℕ) ^ 51 : ℤ) = (2 : ℤ) ^ 45 * (2 : ℤ) ^ 6 := by norm_num
    rw [hpow] at hsr
    have hrr : (2 : ℤ) ^ 45 * (2 : ℤ) ^ 6 *
        (∑ mu, sgn (dot c mu) * ∑ F ∈ shiftOf (that mu) (perpOf C), mono p q F)
        = (2 : ℤ) ^ 6 * ((2 : ℤ) ^ 45 *
          (∑ mu, sgn (dot c mu) * ∑ F ∈ shiftOf (that mu) (perpOf C), mono p q F)) := by
      ring
    rw [hrr] at hsr
    exact mul_left_cancel₀ (by norm_num : (2 : ℤ) ^ 6 ≠ 0) hsr
  rw [Finset.sum_congr rfl (fun S _ => (mw_eq_pow p q S).symm)]
  exact hcancel.symm

/-! ## Section F — the data certificate: the certified book row as machine-read literals -/

def zaPlain : List ℤ := [1, 0, 0, 0, 24, 0, 64, 0, 1044, 0, 2496, 0, 37224, 0, 159360, 0, 1341570, 0, 8123008, 0, 57744264, 0, 379038912, 0, 2469141700, 0, 14896762176, 0, 82478657016, 0, 400577839616, 0, 1686811319535, 0, 6011616582144, 0, 18134452822384, 0, 45763892496000, 0, 97398468811560, 0, 173901323580800, 0, 263302858113936, 0, 336307503022848, 0, 365784222489884, 0, 336307503022848, 0, 263302858113936, 0, 173901323580800, 0, 97398468811560, 0, 45763892496000, 0, 18134452822384, 0, 6011616582144, 0, 1686811319535, 0, 400577839616, 0, 82478657016, 0, 14896762176, 0, 2469141700, 0, 379038912, 0, 57744264, 0, 8123008, 0, 1341570, 0, 159360, 0, 37224, 0, 2496, 0, 1044, 0, 64, 0, 24, 0, 0, 0, 1, 0]

theorem zaPlain_length : zaPlain.length = 98 := by rfl

theorem zaPlain_sum : zaPlain.sum = 2 ^ 51 := by norm_num [zaPlain]

theorem zaPlain_smallk : zaPlain.take 8 = [1, 0, 0, 0, 24, 0, 64, 0] := by rfl

#print axioms mw_eq_sum
#print axioms coset_poisson
#print axioms sector_resolution
#print axioms r283_sector_coset_finite_volume
#print axioms zaPlain_sum

end SectorCoset
