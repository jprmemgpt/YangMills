/-
YangMills/DualBook/FormalSelfDual.lean — R285: THE HONEST CONCRETE WITNESS.
The L=2 star is FORMALLY self-dual, not literally self-dual: the two books are
the same book, the two codes are distinct codes.

The story, told straight. R74 certified (machine-exact, all 97 coefficients)
that the closed-surface book and the cube-even book at L=2 are IDENTICAL, and
R284 bound that finding at the data level: starA = starB, kernel-checked. The
R74 record went one reading further — "the closed-surface code EQUALS the
cube-even code" — but that step was an inference from the books, never a
machine-checked claim about the codes themselves.

This window's machine witness reconstructed both 96-bit codes from the rig's
own construction (the exact constraint systems the certified enumerations
count): the closed-surface code C_A (dim 51: two legal gap surfaces, both
plates in the boundary coset) and the cube-even code C_B (dim 51: two cube-even
plates, both gap words in the cube coset). Both reconstructions reproduce every
certified dimension tooth (dim 51 each, constraint rank 45 each). The union of
the two generating families has rank 68 — not 51. THE TWO CODES ARE DISTINCT
subspaces of F_2^96 (intersection dim 34) with identical weight books.

So the R284 capstone hypothesis hSpan — span equality of the two concrete
generating families — is honestly REFUTABLE and refuted: this module exhibits
a generator of the closed-surface code that is NOT an element of the cube-even
code, certified by a raw constraint row of the cube-even system (an annihilator
word: orthogonal to every cube-even generator, overlap one with the witness).
The certified content of the star's self-duality lives at the book level, and
stands untouched: same book, distinct codes. Formally self-dual, not literally.

Data provenance: every mask below is spliced by script from the machine
receipts (r285_witness2.json, off-line teeth: dims 51/51, ranks 45/45, family
ranks 51/51, union rank 68, all 51 cube-even generators orthogonal to wB,
dot vA wB = 1); no hand-typed digits; the kernel re-checks every tooth on the
literals. The packing is gap₀ bits 0-23, gap₁ bits 24-47, plate₀ bits 48-71,
plate₁ bits 72-95. The Clay crossing never claimed. The M3-class geometric
identification debt and the O6 alpha-border stay named, untouched.
-/

import Mathlib
import YangMills.DualBook.StarSelfDual

namespace FormalSelfDual

open Finset
open StarSelfDual

/-! ## Section A — the 96-bit word encoding -/

/-- A bit of a mask, as an element of F_2. -/
def b2 (x : ℕ) : ZMod 2 := (x % 2 : ZMod 2)

/-- A 96-bit mask read as a word over F_2 (little-endian in the mask). -/
def word (m : ℕ) : Fin 96 → ZMod 2 := fun i => b2 (m >>> i.val)

def dotNat (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => dotNat a b k + ((a >>> k) % 2) * ((b >>> k) % 2)

lemma dot_word_eq_dotNat (a b : ℕ) :
    dot (word a) (word b) = (dotNat a b 96 : ZMod 2) := by
  have h : ∀ k : ℕ,
      (∑ i ∈ Finset.range k, b2 (a >>> i) * b2 (b >>> i)) = (dotNat a b k : ZMod 2) := by
    intro k
    induction k with
    | zero => simp [dotNat]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, dotNat, Nat.cast_add, Nat.cast_mul]
      simp [b2, show (2 : ZMod 2) = 0 from rfl]
  simp only [dot, word]
  rw [Fin.sum_univ_eq_sum_range (fun i => b2 (a >>> i) * b2 (b >>> i)) 96]
  exact h 96

/-! ## Section B — the concrete L=2 data, spliced from the machine receipts -/

/-- The closed-surface (gauge) code generators at L=2, as 96-bit masks.
Off-line receipt teeth: 51 masks, rank 51, every one satisfying all 74 raw
constraint rows of the closed-surface system (dim 51, constraint rank 45). -/
def famA : List ℕ :=
[  50331651, 201326604, 805306416, 3221225664, 12968788741, 21474837760, 38738594053, 207500619856,
    343597404160, 619817504848, 3298820292625, 5570572914944, 9969760538948, 18691698786304,
    36284171091985, 71541274513664, 141911163736388, 4222124650659840, 67553994410557440,
    1095219134381162496, 3674937295934324736, 14065586061208190976, 55705305265922375680,
    221740357153120583680, 891213108135696793600, 1567973246265311887360, 2754348614804173750272,
    4722366764344621925125, 9444733528689243849482, 18889467057378487700485,
    37778933833281998687242, 75557868229513950802000, 151115736459027901591712,
    302231472918055803207760, 604462941332511978995872, 1208925891672223212830737,
    2417851783344446425464866, 4835703566688892851322948, 9671407075675415476174984,
    19342814266755571405291537, 38685627596762420314374178, 77371257067022285621166148,
    154742509752886558728388744, 309485028268089142434664704, 618970038454507255953498624,
    1237940113072356569737675776, 2475880152737165113243109376, 4951760452289426278954569984,
    9903520615200339976194630144, 19807041015947709946291831808, 39614081650297542166133639168]

/-- The cube-even code generators at L=2, as 96-bit masks.
Off-line receipt teeth: 51 masks, rank 51, every one satisfying all 74 raw
constraint rows of the cube-even system (dim 51, constraint rank 45). -/
def famB : List ℕ :=
[  85, 170, 13056, 21811, 39219, 983040, 1115395, 2230787, 4457740, 8849932, 1426063360,
    2852126720, 219043332096, 365927858176, 657985634304, 16492674416640, 18713222840320,
    37426395348992, 74788466851840, 148477220749312, 14355296826691840, 23925373305618449,
    43065745021604130, 1080869408127385600, 1226386473545105409, 2452772947090210818,
    4901323769529761796, 9730595442580062216, 92449894250173235200, 184683615718232686592,
    313595493682287476992, 627190142939644822016, 1199257916389646730240, 2398296282297459148800,
    80280234993858572713984, 160560465202715555795200, 321120925620210763825169,
    642241846455419938017570, 6044629458361116063170560, 12089258556439759495168000,
    20575350765863044212850689, 41150701531726088425701378, 78603790467653214838718468,
    157207580575023957046263816, 928455084804267427302998016, 1551051826565570330659717120,
    2788991921191183926199189504, 5261259334062314781551886592, 10213019546544068106572005888,
    20120209084244068907069015040, 39927249768150386643275220992]

/-- The witness: a weight-4 generator of the closed-surface code (a member of
the certified a_4 = 24 family of minimal patches, the coordinate tori), the
very first generator of the spliced family. -/
def vA : ℕ := 50331651

/-- The certificate: a raw constraint row of the cube-even system (the cube
(x,a)-plane constraint reading the first gap word), weight 6. It is an
annihilator word of the whole cube-even code: orthogonal to all 51 generators,
overlap one with the witness. -/
def wB : ℕ := 4722366764344621925125

/-- The closed-surface generating family, as words. -/
def RA : List (Fin 96 → ZMod 2) := famA.map word

/-- The cube-even generating family, as words. -/
def RB : List (Fin 96 → ZMod 2) := famB.map word

/-! ## Section C — the data teeth, kernel-checked on the literals -/

theorem famA_length : famA.length = 51 := by rfl

theorem famB_length : famB.length = 51 := by rfl

theorem vA_mem_famA : vA ∈ famA := by decide

theorem vA_ne_zero : vA ≠ 0 := by decide

theorem wB_ne_zero : wB ≠ 0 := by decide

/-- THE CRITICAL TOOTH: the closed-surface witness has overlap one with the
cube-even constraint row. -/
theorem wB_dot_vA : dot (word vA) (word wB) = 1 := by
  rw [dot_word_eq_dotNat]; decide

set_option maxRecDepth 100000 in
/-- The constraint row is orthogonal to all 51 cube-even generators. -/
theorem wB_orth_famB :
    famB.all (fun m => decide (dot (word m) (word wB) = 0)) = true := by
  simp only [dot_word_eq_dotNat]; decide

/-! ## Section D — the spread and the witness -/

/-- Orthogonality to the generators spreads over the whole generating family. -/
theorem wB_orth_RB : ∀ r ∈ RB, dot r (word wB) = 0 := by
  intro r hr
  simp only [RB, List.mem_map] at hr
  obtain ⟨m, hm, rfl⟩ := hr
  have hall := List.all_eq_true.mp wB_orth_famB m hm
  simpa using hall

/-- The witness is a generator of the closed-surface code. -/
theorem r285_vA_mem : SpanMem RA (word vA) :=
  SpanMem.gen (List.mem_map_of_mem vA_mem_famA)

/-- THE WITNESS: the closed-surface witness is NOT an element of the cube-even
code — the constraint row catches it. -/
theorem r285_vA_not_mem_RB : ¬ SpanMem RB (word vA) := by
  intro h
  have h0 := dot_eq_zero_of_span RB (word wB) wB_orth_RB h
  rw [wB_dot_vA] at h0
  exact absurd h0 (by decide)

/-! ## Section E — the capstones -/

/-- THE HONEST CORRECTION, set level: the two concrete L=2 star codes are NOT
the same span. The R284 capstone hypothesis hSpan is refuted for the concrete
pair — never dischargeable; the book-level identity is the certified content. -/
theorem r285_star_codes_distinct :
    ¬ (∀ v : Fin 96 → ZMod 2, SpanMem RA v ↔ SpanMem RB v) := by
  intro h
  exact r285_vA_not_mem_RB ((h (word vA)).mp r285_vA_mem)

/-- The zero word lies in both codes: the two codes share the origin and a
34-dimensional intersection (off-line receipt); the theorem above is that the
FULL spans differ. -/
theorem r285_zero_in_both : SpanMem RA 0 ∧ SpanMem RB 0 :=
  ⟨SpanMem.zero, SpanMem.zero⟩

/-- THE CORRECTED R74 FINDING, whole and irreducible: the books are identical
(R284, kernel-checked on all 98 entries) and the codes are distinct (this
module, kernel-checked witness). Formally self-dual, not literally self-dual. -/
theorem r285_formal_not_literal :
    starA = starB ∧ ¬ (∀ v : Fin 96 → ZMod 2, SpanMem RA v ↔ SpanMem RB v) :=
  ⟨r284_star_self_dual, r285_star_codes_distinct⟩

#print axioms r285_vA_mem
#print axioms r285_vA_not_mem_RB
#print axioms r285_star_codes_distinct
#print axioms r285_zero_in_both
#print axioms r285_formal_not_literal

end FormalSelfDual
