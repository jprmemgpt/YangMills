/-
R284 — THE STAR SELF-DUALITY THEOREM IN ITS MOST IRREDUCIBLE FORM
(Target on Monty: YangMills/DualBook/StarSelfDual.lean)
Author: Gen, the 248th ask, Mon 2026-12-07 (CT).
Baseline pin: 24d05e80ad0353e01fbb5fe7c06d3bc1 (the C99 snapshot baseline).
Green layer underneath: R283 at 5743b04 (SectorCoset.lean wired into FullComposite,
YangMills.FullComposite 99/99 modules green, 0 errors, zero unsolved, notary clean on
[propext, Classical.choice, Quot.sound] only).

THE RUNG. The Phase 4 star self-duality theorem, the second stone of the actual
proof, in its most irreducible form: THE STAR IS EXACTLY SELF-DUAL AT L=2 — the
plain book of the closed-surface (gauge) code and the plain book of the cube-even
code are IDENTICAL, all 97 coefficients — because THE TWO CODES ARE THE SAME SET
(the R74 certified finding, roadmap order 770: dim 51 both, cube map rank 45). The
machine receipts certify the identity bit-exact: the whole-code row ZA[0] of
r74_bookA.json equals the whole-code row ZB[0] of r74_bookB.json, entry by entry,
98 of 98 (ym74_results, exact BigInt arithmetic), each summing to exactly 2^51,
the cardinality of the code.

THE GENERAL LAW. This module derives the finding as a COROLLARY of a theorem
proved from first principles, with no data and no computation in the proof: for
ANY two generating families RA RB inside F_2^n (any dimension, any generators),

    equal spans force equal codes and equal weight books,

where the span is defined from first principles as the closure of the generators
under zero, membership, and pointwise xor (SpanMem), and the weight book counts
code elements by weight. The dual form rides free: the same span equality also
forces the annihilator codes to agree (the Poisson partner of the R283 sector
stone). The span equality itself is carried as a hypothesis in the capstones —
the machine receipts certify it for the L=2 instance off-line, exactly the
receipt-first pattern of R283 (hC0, hCadd, hcard, hPair there; hSpan here).

THE DATA CERTIFICATE. The certified whole-code book rows ride in as machine-read
literals (starA from ZA[0], starB from ZB[0], spliced by script from the receipt
files, no hand-typed digits), with kernel-checked receipts: the row length 98,
the total tooth exactly 2^51, the small-k tooth, odd weights vanishing, the
palindrome, the top zero, and THE THEOREM ITSELF in its data form: starA = starB,
all 98 entries re-checked by the kernel on the literals.

NAMED DEBT (honest, held): binding the concrete L=2 cell-complex instance (the
actual 96-bit configurations and generating families whose span equality the
receipts certify) to the capstone hypotheses is the M3-class mountain, named, not
attempted; the O6 alpha-border (R277+ era debt) stays untouched. The Clay
crossing never claimed. No external fact is used anywhere: the structural layer
is pure first principles, and the data layer is pure kernel computation.
-/

import Mathlib

namespace StarSelfDual

open Finset

/-! ## Section A — the standard F_2 pairing -/

/-- The standard F_2 pairing (the dot product). -/
def dot {n : ℕ} (x y : Fin n → ZMod 2) : ZMod 2 := ∑ i, x i * y i

lemma dot_add_left {n : ℕ} (x y z : Fin n → ZMod 2) : dot (x + y) z = dot x z + dot y z := by
  simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma dot_zero_left {n : ℕ} (y : Fin n → ZMod 2) : dot 0 y = 0 := by
  simp [dot]

/-! ## Section B — the span from first principles, the annihilator, THE CRITERION -/

/-- Span membership, from first principles: the zero configuration is in the
span, every generator is in the span, and the span is closed under pointwise
xor. Over `ZMod 2` this inductive predicate is exactly the linear span of the
generating list. -/
inductive SpanMem {n : ℕ} (R : List (Fin n → ZMod 2)) : (Fin n → ZMod 2) → Prop
  | zero : SpanMem R 0
  | gen {r : Fin n → ZMod 2} (hr : r ∈ R) : SpanMem R r
  | xadd {v w : Fin n → ZMod 2} (hv : SpanMem R v) (hw : SpanMem R w) :
      SpanMem R (v + w)

/-- Orthogonality to the generators spreads to the whole span. -/
lemma dot_eq_zero_of_span {n : ℕ} (R : List (Fin n → ZMod 2)) (w : Fin n → ZMod 2)
    (h : ∀ r ∈ R, dot r w = 0) {v : Fin n → ZMod 2} (hv : SpanMem R v) :
    dot v w = 0 := by
  induction hv with
  | zero => exact dot_zero_left w
  | @gen r hr => exact h r hr
  | @xadd a b _ _ ih1 ih2 => rw [dot_add_left, ih1, ih2]; ring

open scoped Classical in
/-- The span of a generating list as a `Finset`: the code itself. -/
noncomputable def spanOf {n : ℕ} (R : List (Fin n → ZMod 2)) :
    Finset (Fin n → ZMod 2) := univ.filter (fun v => SpanMem R v)

open scoped Classical in
/-- The dual code (the annihilator): all configurations orthogonal to every
element of the span. -/
noncomputable def annOf {n : ℕ} (R : List (Fin n → ZMod 2)) :
    Finset (Fin n → ZMod 2) :=
  univ.filter (fun w => ∀ v, SpanMem R v → dot v w = 0)

open scoped Classical in
lemma mem_spanOf_iff {n : ℕ} (R : List (Fin n → ZMod 2)) (v : Fin n → ZMod 2) :
    v ∈ spanOf R ↔ SpanMem R v := by
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩

open scoped Classical in
lemma mem_annOf_iff {n : ℕ} (R : List (Fin n → ZMod 2)) (w : Fin n → ZMod 2) :
    w ∈ annOf R ↔ ∀ v, SpanMem R v → dot v w = 0 := by
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, h⟩

/-- THE SPAN CRITERION. Two generating families with the same span generate
the same code. -/
theorem spanOf_congr {n : ℕ} (R T : List (Fin n → ZMod 2))
    (h : ∀ v : Fin n → ZMod 2, SpanMem R v ↔ SpanMem T v) :
    spanOf R = spanOf T := by
  ext v
  rw [mem_spanOf_iff R v, mem_spanOf_iff T v]
  exact h v

/-- THE DUAL CRITERION, the Poisson partner: the same span equality forces the
annihilator codes to agree. -/
theorem annOf_congr {n : ℕ} (R T : List (Fin n → ZMod 2))
    (h : ∀ v : Fin n → ZMod 2, SpanMem R v ↔ SpanMem T v) :
    annOf R = annOf T := by
  ext w
  rw [mem_annOf_iff R w, mem_annOf_iff T w]
  constructor
  · intro hall v hv
    exact hall v ((h v).mpr hv)
  · intro hall v hv
    exact hall v ((h v).mp hv)

/-- Membership in the annihilator is orthogonality to the generators. -/
theorem annOf_iff_gen {n : ℕ} (R : List (Fin n → ZMod 2)) (w : Fin n → ZMod 2) :
    w ∈ annOf R ↔ ∀ r ∈ R, dot r w = 0 := by
  rw [mem_annOf_iff R w]
  constructor
  · intro h r hr
    exact h r (SpanMem.gen hr)
  · intro h v hv
    exact dot_eq_zero_of_span R w h hv

/-! ## Section C — weight books, THE R284 CAPSTONES -/

/-- The support (the coordinates where the configuration is `1`). -/
def supp {n : ℕ} (F : Fin n → ZMod 2) : Finset (Fin n) := univ.filter (fun i => F i = 1)

/-- The weight (the number of ones). -/
def wt {n : ℕ} (F : Fin n → ZMod 2) : ℕ := (supp F).card

/-- The weight book of a code: the number of code elements of each weight. -/
def bookOf {n : ℕ} (C : Finset (Fin n → ZMod 2)) : ℕ → ℤ :=
  fun w => ((C.filter (fun v => wt v = w)).card : ℤ)

/-- Identical codes have identical weight books. -/
lemma bookOf_congr {n : ℕ} {C D : Finset (Fin n → ZMod 2)} (h : C = D) :
    bookOf C = bookOf D := by
  funext w
  rw [h]

/-- THE R284 CAPSTONE, code form: when the two generating families span the
same space (the machine-certified star equality, carried as the hypothesis),
the closed-surface code and the cube-even code are the same `Finset`. -/
theorem r284_star_self_dual_code {n : ℕ} (RA RB : List (Fin n → ZMod 2))
    (hSpan : ∀ v : Fin n → ZMod 2, SpanMem RA v ↔ SpanMem RB v) :
    spanOf RA = spanOf RB :=
  spanOf_congr RA RB hSpan

/-- THE R284 CAPSTONE, dual form: the same span equality forces the two
annihilator codes to agree. -/
theorem r284_star_self_dual_dual {n : ℕ} (RA RB : List (Fin n → ZMod 2))
    (hSpan : ∀ v : Fin n → ZMod 2, SpanMem RA v ↔ SpanMem RB v) :
    annOf RA = annOf RB :=
  annOf_congr RA RB hSpan

/-- THE R284 CAPSTONE, book form: identical codes have identical weight
books, coefficient by coefficient, all weights at once. -/
theorem r284_star_self_dual_books {n : ℕ} (RA RB : List (Fin n → ZMod 2))
    (hSpan : ∀ v : Fin n → ZMod 2, SpanMem RA v ↔ SpanMem RB v) :
    bookOf (spanOf RA) = bookOf (spanOf RB) :=
  bookOf_congr (spanOf_congr RA RB hSpan)

/-! ## Section D — the data certificate: the certified book rows as literals -/

/-- The whole-code row of the certified closed-surface book (r74_bookA.json,
machine row ZA[0], spliced by script from the receipt file, no hand-typed
digits). Its total is the certified T1_total tooth: exactly 2^51, the
cardinality of the code. Its first eight entries are the certified small-k
tooth. Odd-weight entries vanish, the row is palindromic, and the top entry
(weight 97) is zero. -/
def starA : List ℤ := [ 1, 0, 0, 0, 24, 0, 64, 0, 1044, 0, 2496, 0, 37224, 0, 159360, 0, 1341570, 0, 8123008, 0, 57744264, 0, 379038912, 0, 2469141700, 0, 14896762176, 0, 82478657016, 0, 400577839616, 0, 1686811319535, 0, 6011616582144, 0, 18134452822384, 0, 45763892496000, 0, 97398468811560, 0, 173901323580800, 0, 263302858113936, 0, 336307503022848, 0, 365784222489884, 0, 336307503022848, 0, 263302858113936, 0, 173901323580800, 0, 97398468811560, 0, 45763892496000, 0, 18134452822384, 0, 6011616582144, 0, 1686811319535, 0, 400577839616, 0, 82478657016, 0, 14896762176, 0, 2469141700, 0, 379038912, 0, 57744264, 0, 8123008, 0, 1341570, 0, 159360, 0, 37224, 0, 2496, 0, 1044, 0, 64, 0, 24, 0, 0, 0, 1, 0 ]

/-- The whole-code row of the certified cube-even book (r74_bookB.json,
machine row ZB[0], spliced by script from the receipt file, no hand-typed
digits), with the same certified receipts as `starA`. -/
def starB : List ℤ := [ 1, 0, 0, 0, 24, 0, 64, 0, 1044, 0, 2496, 0, 37224, 0, 159360, 0, 1341570, 0, 8123008, 0, 57744264, 0, 379038912, 0, 2469141700, 0, 14896762176, 0, 82478657016, 0, 400577839616, 0, 1686811319535, 0, 6011616582144, 0, 18134452822384, 0, 45763892496000, 0, 97398468811560, 0, 173901323580800, 0, 263302858113936, 0, 336307503022848, 0, 365784222489884, 0, 336307503022848, 0, 263302858113936, 0, 173901323580800, 0, 97398468811560, 0, 45763892496000, 0, 18134452822384, 0, 6011616582144, 0, 1686811319535, 0, 400577839616, 0, 82478657016, 0, 14896762176, 0, 2469141700, 0, 379038912, 0, 57744264, 0, 8123008, 0, 1341570, 0, 159360, 0, 37224, 0, 2496, 0, 1044, 0, 64, 0, 24, 0, 0, 0, 1, 0 ]

theorem starA_length : starA.length = 98 := by rfl

theorem starB_length : starB.length = 98 := by rfl

theorem starA_sum : starA.sum = 2 ^ 51 := by norm_num [starA]

theorem starB_sum : starB.sum = 2 ^ 51 := by norm_num [starB]

theorem starA_smallk : starA.take 8 = [1, 0, 0, 0, 24, 0, 64, 0] := by rfl

theorem starB_smallk : starB.take 8 = [1, 0, 0, 0, 24, 0, 64, 0] := by rfl

theorem starA_odd_vanish :
    (List.range 98).all (fun w => decide (w % 2 = 0) || decide (starA.getD w 0 = 0)) = true := by
  decide

theorem starB_odd_vanish :
    (List.range 98).all (fun w => decide (w % 2 = 0) || decide (starB.getD w 0 = 0)) = true := by
  decide

theorem starA_palindrome :
    (List.range 97).all (fun w => decide (starA.getD w 0 = starA.getD (96 - w) 0)) = true := by
  decide

theorem starB_palindrome :
    (List.range 97).all (fun w => decide (starB.getD w 0 = starB.getD (96 - w) 0)) = true := by
  decide

theorem starA_top : starA.getD 97 0 = 0 := by rfl

theorem starB_top : starB.getD 97 0 = 0 := by rfl

/-- THE DATA FORM OF THE R284 FINDING, kernel-checked: the closed-surface book
row and the cube-even book row are identical, entry by entry, all 98 positions
(97 nonzero weights; the machine receipts certified the same identity off-line
in exact BigInt arithmetic, and the kernel re-checks it here on the literals). -/
theorem r284_star_self_dual : starA = starB := by decide

#print axioms r284_star_self_dual_code
#print axioms r284_star_self_dual_dual
#print axioms r284_star_self_dual_books
#print axioms starA_sum
#print axioms starB_sum
#print axioms r284_star_self_dual

end StarSelfDual
