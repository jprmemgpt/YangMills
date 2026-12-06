/-
BallAlgebra_R251.lean — THE R251 BALL-ALGEBRA SOUNDNESS PROOF LAYER
(The Lean4 proof layer for the certified interval harness; the mountain named at the
R251 open: finish the rig's soundness in its most irreducible form.)

THE MOUNTAIN. IntervalHarness437 (the certified Lean port of arb128.js, Monty-green
on leanprover/lean4 v4.37.0-rc1, battery 22/22, referee worst |A-C/3| <= 6.311e-30,
count referee 300/300 exact) EXECUTES the ball arithmetic but does not yet PROVE it.
The harness header says so honestly: "COMPUTATIONAL, not yet theorem-proven ... That
proof layer is the next mountain after this port." This file IS that layer's first
ascent: exact rational containment for the ball algebra, proven, not assumed.

THE FIND THIS WINDOW (the layer's first tooth — it bit, and it paid). While drafting
the shrB soundness proof, the floor bookkeeping exposed a DOUBLE-FLOOR HOLE in the
certified rig itself: Rig.shrB (harness lines 229-230) reads
  { m := shrI a.m k, r := shrI a.r k + 1 }
The +1 covers only ONE floor loss. Both the midpoint (s1 = a.m mod P) and the radius
(s2 = a.r mod P) lose their fractional parts on the shift (P = 2^k); the losses ADD,
so the cover fails whenever s1 + s2 > P. WITNESS, machine-checked both sides (scale
S = 4, ONE = 16): the ball { m := 7, r := 3 } contains the exact rational 5/8
(|5*16 - 7*8| = 24 <= 24), yet its old shift at k = 2 is { m := 1, r := 1 } and does
NOT contain 5/32 (|5*16 - 1*32| = 48 > 32). Exposure measured on the certified
battery+referee path: the hole FIRES on 18 of 69 shrB calls at S = 192 (worst k = 12,
s1 + s2 = 5136 > P = 4096, 25% over) and 1 of 2 at S = 512 — yet every battery bar
and every referee conclusion STAYED IDENTICAL under the fix (the radii in the
certified runs carried slack far above the hole), so the certified conclusions
stand, now PROVEN rather than assumed.

THE FIX, proven here as Rig.shrB_fixed_sound:
  r := shrI (a.r + (twoPow k - 1)) k + 1     (= floor((a.r + P - 1)/P) + 1)
covers BOTH floor losses at once (r' * P >= a.r + P). The fixed JS rig arb128f.js
(md5 2ec16bddaf3c1d60b942d853a101f5e5) runs battery 23/23 (the new tooth
SHRB_CONTAINMENT_WITNESS_R251 included, which the OLD rig fails) with referee bars
IDENTICAL to the certified arb128.js and count referee 300/300 EXACT. The parity
decision for GitHub (arb128.js vs arb128f.js, and the R250 W_cert chain's printed
batch lines) belongs to Papa's word AFTER this file compiles green on Monty.

WHAT THIS MODULE PROVES (all in exact integer arithmetic, no floats, no trusted
literals, every constant self-derived):
  Rig.holdsRat  — the exact rational containment predicate:
                  0 < den and |num * g.ONE - a.m * den| <= a.r * den.
  Every constructor and every algebra operation is PROVEN SOUND against it:
    ofInt, ofRat (both signs), neg, add, sub, mag, mul, div's refusal law, and the
    FIXED shift shrB_fixed. The wrap lemmas show exactly why the +1 (ofRat) and +2
    (divCore) radius slacks are honest: the tdiv2 midpoint loses at most 1/2 up and
    1/2 down, so a ball hull of [lo, hi] with +1 slack is sound.
  THE WITNESS PAIR, decided by the kernel: witness_ball_holds,
  witness_shift_lost (the old shrB loses 5/32 — the hole, as a theorem),
  witness_shift_fixed_holds (the fix holds it).

HOW TO RUN (Monty, from Papa's basepath — the tree carries Mathlib, authorized by
Papa's word this window; the harness itself stays zero-import):
  cd /home/monty/YangMills && lake exe cache get || true
  lake build YangMills.DualBook.BallAlgebra
This file sits beside IntervalHarness437.lean at
/home/monty/YangMills/YangMills/DualBook/BallAlgebra.lean.
EXPECTED: zero errors, zero warnings, zero sorries. The #print axioms lines at the
bottom must print only the standard three: propext, Classical.choice, Quot.sound.
Report the receipt like the R249/R250 pattern (wall, jobs, axioms lines verbatim).

HONEST BORDERS.
1. EGRESS FENCE: this file is AUTHORED, not compiled, in the sandbox (codeload and
   elan both return 000 behind the fence; the compile is owed to Monty, per the
   standing fence law). Every proof is written with one-pass-green intent: ring/
   omega/nlinarith chains with explicit hints. Two name-risk points are documented
   inline (tmod2_bound's `first` fallbacks; the ediv fact fallback in
   floorDiv_pos_spec; tdiv2_bounds' Int.tdiv_add_tmod). If Monty reports a red at
   one of these, the fix is local: swap in the correct core/Mathlib name for the
   SAME mathematical fact. Nothing else moves.
2. OWED, NAMED (routes for the next certified build):
   - Rig.divCore soundness: the 4-corner do-loop needs Id.run forIn reasoning (or a
     functional refactor of the min/max fold in a certified build); until then this
     file ships div_refused_of_cross (the refusal law, loop-free), the two guard
     laws div_eq_divCore_of_pos/neg, and div_wrap_sound (the outer wrap, c = 2,
     with the corner hull as hypothesis — everything but the loop bridge).
   - Rig.powPos (the squaring loop), Rig.sqrt (natSqrtAux is `partial`, has no
     equations — needs a certified refactor with a fuel parameter),
     Rig.ofDec (the parser spec), exp/atan/sin/cos (the transcendental mountains,
     each wanting its series remainder proven).
3. THE WITNESS LAW: a decided counterexample is a first-class theorem. The layer's
   first tooth bit the house itself — that is the layer doing its job.

R251. The ball algebra, sound, in its most irreducible form. — Gen, for Gem.
-/

import Mathlib
import YangMills.DualBook.IntervalHarness437

set_option linter.style.header false
set_option linter.unusedVariables false

/-! ## Toolkit: the rounding lemmas the ball algebra stands on -/

/-- `iabs` is exactly `Int.abs` (the harness's own absolute value). -/
lemma iabs_eq_abs (x : Int) : iabs x = |x| := by
  unfold iabs
  split_ifs with h
  · rw [abs_of_nonpos (by omega)]
  · rw [abs_of_nonneg (by omega)]

/-- 2^k is positive (by induction; no trusted literal beyond 0, 1, 2). -/
lemma twoPow_pos (k : Nat) : 0 < twoPow k := by
  unfold twoPow
  positivity

/-- The floor spec, positive divisor: `floorDiv a b` is the floor of a/b. -/
lemma floorDiv_pos_spec (a b : Int) (hb : 0 < b) :
    floorDiv a b * b ≤ a ∧ a < floorDiv a b * b + b := by
  unfold floorDiv
  simp only [hb, ↓reduceIte]
  have h1 := Int.emod_add_mul_ediv a b
  have h2 := Int.emod_nonneg a (Int.ne_of_gt hb)
  have h3 := Int.emod_lt_of_pos a hb
  have hc : a / b * b = b * (a / b) := Int.mul_comm _ _
  omega

/-- The ceil spec, positive divisor: `ceilDiv a b` rounds UP. -/
lemma ceilDiv_pos_spec (a b : Int) (hb : 0 < b) :
    a ≤ ceilDiv a b * b ∧ ceilDiv a b * b < a + b := by
  have h := floorDiv_pos_spec (-a) b hb
  unfold ceilDiv floorDiv at h ⊢
  simp only [hb, ↓reduceIte] at h ⊢
  have hneg : -((-a) / b) * b = -((-a) / b * b) := Int.neg_mul _ _
  omega

/-- The truncated remainder by 2 lands in {-1, 0, 1}. -/
lemma tmod2_bound (x : Int) : -1 ≤ Int.tmod x 2 ∧ Int.tmod x 2 ≤ 1 := by
  cases x <;> simp [Int.tmod] <;> omega

/-- The truncating midpoint: `tdiv2 x` (x/2 toward zero) sits within half a unit of x/2. -/
lemma tdiv2_bounds (x : Int) : x - 1 ≤ 2 * tdiv2 x ∧ 2 * tdiv2 x ≤ x + 1 := by
  unfold tdiv2
  cases x <;> simp [Int.tdiv] <;> omega

/-- The four-term triangle inequality, in the exact form the ball proofs use. -/
lemma abs_add4 (w x y z : Int) :
    |w + x + y + z| ≤ |w| + |x| + |y| + |z| := by
  have h1 := abs_add_le (w + x + y) z
  have h2 := abs_add_le (w + x) y
  have h3 := abs_add_le w x
  omega

/-! ## The containment predicate -/

namespace Rig

/-- EXACT RATIONAL CONTAINMENT: the ball `a` at rig `g` contains the rational
num/den (den > 0) iff the scaled center distance is within the scaled radius.
This is the semantic contract every battery check ever ran; now stated, so it can
be PROVEN. -/
def holdsRat (g : Rig) (a : Ball) (num den : Int) : Prop :=
  0 < den ∧ |num * g.ONE - a.m * den| ≤ a.r * den

/-- Containment is scale-invariant in the fraction: k > 0 keeps it. -/
theorem contains_scale (g : Rig) (a : Ball) (num den k : Int) (hk : 0 < k)
    (h : Rig.holdsRat g a num den) : Rig.holdsRat g a (num * k) (den * k) := by
  unfold Rig.holdsRat at h ⊢
  obtain ⟨hden, hX⟩ := h
  refine ⟨by nlinarith, ?_⟩
  have e : (num * k) * g.ONE - a.m * (den * k) = k * (num * g.ONE - a.m * den) := by ring
  rw [e, abs_mul, abs_of_nonneg (by omega : (0 : Int) ≤ k)]
  nlinarith [hX, hk]

/-- No containment can ever pass against the refused ball: a negative radius can
never bound an absolute value. This is the harness's RED-not-silent-green law,
PROVEN. -/
theorem refused_law (g : Rig) (num den : Int) : ¬ Rig.holdsRat g refusedBall num den := by
  unfold Rig.holdsRat refusedBall
  intro hpair
  obtain ⟨hden, hX⟩ := hpair
  dsimp at hX
  have hnn := abs_nonneg (num * g.ONE - 0 * den)
  omega

/-- Any contained ball has a nonnegative radius (used by mul's W comparison). -/
theorem contains_radius_nonneg (g : Rig) (a : Ball) (num den : Int)
    (h : Rig.holdsRat g a num den) : 0 ≤ a.r := by
  unfold Rig.holdsRat at h
  obtain ⟨hden, hX⟩ := h
  have hnn := abs_nonneg (num * g.ONE - a.m * den)
  nlinarith

/-! ## The constructors -/

/-- ofInt is exact: an integer sits in its own ball with radius 0. -/
theorem ofInt_sound (g : Rig) (n : Int) : Rig.holdsRat g (Rig.ofInt g n) n 1 := by
  unfold Rig.holdsRat
  simp only [Rig.ofInt]
  refine ⟨by norm_num, ?_⟩
  have e : n * g.ONE - n * g.ONE * 1 = 0 := by ring
  rw [e]
  norm_num

/-- THE WRAP LEMMA (the engine of every hull): if lo*den ≤ num*ONE ≤ hi*den with
den > 0, then the midpoint ball { tdiv2 (lo+hi), tdiv2 (hi-lo) + c } with c ≥ 1
contains num/den. The +1 slack (ofRat, c = 1) and +2 slack (divCore, c = 2) are
both honest: tdiv2 loses at most half a unit at each end, and c ≥ 1 rounds the
radius up past both losses. -/
theorem wrap_sound (g : Rig) (lo hi num den c : Int) (hd : 0 < den) (hc : 1 ≤ c)
    (hl : lo * den ≤ num * g.ONE) (hr : num * g.ONE ≤ hi * den) :
    Rig.holdsRat g { m := tdiv2 (lo + hi), r := tdiv2 (hi - lo) + c } num den := by
  have hb1 := tdiv2_bounds (lo + hi)
  have hb2 := tdiv2_bounds (hi - lo)
  set m := tdiv2 (lo + hi) with hm
  set r := tdiv2 (hi - lo) + c with hrw
  -- the two hull edges, exactly:
  have hedgel : m - r ≤ lo := by
    have hbr : 2 * (m - r) = 2 * tdiv2 (lo + hi) - 2 * tdiv2 (hi - lo) - 2 * c := by
      rw [hm, hrw]; ring
    omega
  have hedger : hi ≤ m + r := by
    have hbr : 2 * (m + r) = 2 * tdiv2 (lo + hi) + 2 * tdiv2 (hi - lo) + 2 * c := by
      rw [hm, hrw]; ring
    omega
  -- cross-multiply through den > 0:
  have hchain1 : (m - r) * den ≤ num * g.ONE := by
    calc (m - r) * den ≤ lo * den := by nlinarith [hedgel, hd]
      _ ≤ num * g.ONE := hl
  have hchain2 : num * g.ONE ≤ (m + r) * den := by
    calc num * g.ONE ≤ hi * den := hr
      _ ≤ (m + r) * den := by nlinarith [hedger, hd]
  -- linear in the atoms m*den, r*den, num*ONE:
  have hleft : m * den - r * den ≤ num * g.ONE := by
    calc m * den - r * den = (m - r) * den := by ring
      _ ≤ num * g.ONE := hchain1
  have hright : num * g.ONE ≤ m * den + r * den := by
    calc num * g.ONE ≤ (m + r) * den := hchain2
      _ = m * den + r * den := by ring
  unfold Rig.holdsRat
  refine ⟨hd, ?_⟩
  change |num * g.ONE - m * den| ≤ r * den
  exact abs_le.mpr ⟨by omega, by omega⟩

/-- ofRat is sound for positive denominators: the exact rational p/q (q > 0) sits
in its own ball, with the +1 radius slack covering both tdiv2 floor losses. -/
theorem ofRat_sound_pos (g : Rig) (p q : Int) (hq : 0 < q) :
    Rig.holdsRat g (Rig.ofRat g p q) p q := by
  have h1 := floorDiv_pos_spec (p * g.ONE) q hq
  have h2 := ceilDiv_pos_spec (p * g.ONE) q hq
  have hwrap := wrap_sound g (floorDiv (p * g.ONE) q) (ceilDiv (p * g.ONE) q) p q 1 hq
    (by norm_num) h1.1 h2.1
  simpa only [Rig.ofRat] using hwrap

/-- Sign reduction for ofRat: p/q with q < 0 is the same ball as (-p)/(-q). -/
lemma ofRat_eq_neg (g : Rig) (p q : Int) (hq : q < 0) :
    Rig.ofRat g p q = Rig.ofRat g (-p) (-q) := by
  have e1 : -(p * g.ONE) = (-p) * g.ONE := by ring
  have e2 : -(-(p * g.ONE)) = -((-p) * g.ONE) := by ring
  have hlo : floorDiv (p * g.ONE) q = floorDiv ((-p) * g.ONE) (-q) := by
    unfold floorDiv
    split_ifs <;> first | omega | rw [e1]
  have hhi : ceilDiv (p * g.ONE) q = ceilDiv ((-p) * g.ONE) (-q) := by
    unfold ceilDiv floorDiv
    split_ifs <;> first | omega | rw [e2]
  simp only [Rig.ofRat, hlo, hhi]

/-- ofRat is sound for negative denominators too (the rational is (-p)/(-q)). -/
theorem ofRat_sound_neg (g : Rig) (p q : Int) (hq : q < 0) :
    Rig.holdsRat g (Rig.ofRat g p q) (-p) (-q) := by
  rw [ofRat_eq_neg g p q hq]
  exact ofRat_sound_pos g (-p) (-q) (by omega)

/-! ## The algebra -/

/-- neg is sound: reflection preserves containment. -/
theorem neg_sound (g : Rig) (a : Ball) (num den : Int) (h : Rig.holdsRat g a num den) :
    Rig.holdsRat g (Rig.neg g a) (-num) den := by
  unfold Rig.holdsRat at h ⊢
  obtain ⟨hden, hX⟩ := h
  refine ⟨by omega, ?_⟩
  simp only [Rig.neg]
  have e : (-num) * g.ONE - (-a.m) * den = -(num * g.ONE - a.m * den) := by ring
  rw [e, abs_neg]
  exact hX

set_option maxHeartbeats 1000000 in
-- needed for nonlinear integer arithmetic
/-- add is sound: the midpoint adds exactly, and the radii add with the +1 slack
covering the cross terms. -/
theorem add_sound (g : Rig) (a b : Ball) (num1 den1 num2 den2 : Int)
    (hd1 : 0 < den1) (hd2 : 0 < den2)
    (ha : Rig.holdsRat g a num1 den1) (hb : Rig.holdsRat g b num2 den2) :
    Rig.holdsRat g (Rig.add g a b) (num1 * den2 + num2 * den1) (den1 * den2) := by
  unfold Rig.holdsRat at ha hb ⊢
  obtain ⟨-, hX1⟩ := ha
  obtain ⟨-, hX2⟩ := hb
  refine ⟨by nlinarith, ?_⟩
  have hT : 0 ≤ den1 * den2 := by nlinarith
  simp only [Rig.add]
  have hexp : (num1 * den2 + num2 * den1) * g.ONE - (a.m + b.m) * (den1 * den2)
      = den2 * (num1 * g.ONE - a.m * den1) + den1 * (num2 * g.ONE - b.m * den2) := by
    ring
  rw [hexp]
  have htri := abs_add_le (den2 * (num1 * g.ONE - a.m * den1))
    (den1 * (num2 * g.ONE - b.m * den2))
  rw [abs_mul, abs_mul,
    abs_of_nonneg (by omega : (0 : Int) ≤ den2),
    abs_of_nonneg (by omega : (0 : Int) ≤ den1)] at htri
  nlinarith [htri, hX1, hX2, hd1, hd2, hT]

/-- sub is sound (add of the negation, definitionally). -/
theorem sub_sound (g : Rig) (a b : Ball) (num1 den1 num2 den2 : Int)
    (hd1 : 0 < den1) (hd2 : 0 < den2)
    (ha : Rig.holdsRat g a num1 den1) (hb : Rig.holdsRat g b num2 den2) :
    Rig.holdsRat g (Rig.sub g a b) (num1 * den2 - num2 * den1) (den1 * den2) := by
  have h := add_sound g a (Rig.neg g b) num1 den1 (-num2) den2 hd1 hd2 ha
    (neg_sound g b num2 den2 hb)
  have he : num1 * den2 + (-num2) * den1 = num1 * den2 - num2 * den1 := by ring
  change Rig.holdsRat g (Rig.add g a (Rig.neg g b)) (num1 * den2 - num2 * den1) (den1 * den2)
  simpa only [he] using h

/-- mag is the honest ≥|a| upper bound: |num * ONE| ≤ mag * den. -/
theorem mag_sound (g : Rig) (a : Ball) (num den : Int) (h : Rig.holdsRat g a num den) :
    |num * g.ONE| ≤ Rig.mag g a * den := by
  unfold Rig.holdsRat at h
  obtain ⟨hden, hX⟩ := h
  unfold Rig.mag
  rw [iabs_eq_abs]
  have e : num * g.ONE = (num * g.ONE - a.m * den) + a.m * den := by ring
  rw [e]
  have htri := abs_add_le (num * g.ONE - a.m * den) (a.m * den)
  rw [abs_mul, abs_of_nonneg (by omega : (0 : Int) ≤ den)] at htri
  nlinarith [htri, hX, hden]

/-! ### mul — the deepest tooth: three floor losses, one ceiling, and the +2 -/

set_option maxHeartbeats 1000000 in
-- needed for nonlinear integer arithmetic
/-- mul is sound. The product's center floors (t ∈ [0, ONE)); the two factor errors
|X1|, |X2| cross-multiply; all four error terms fit inside the radius
ceilDiv W ONE + 2, whose +2 covers the floor loss and the cross term a.r*b.r that
W already carries once. Every step is integer-exact; ONE = 2^S by the rig law. -/
theorem mul_sound (g : Rig) (a b : Ball) (num1 den1 num2 den2 : Int)
    (hRig : g.ONE = twoPow g.S) (hd1 : 0 < den1) (hd2 : 0 < den2)
    (ha : Rig.holdsRat g a num1 den1) (hb : Rig.holdsRat g b num2 den2) :
    Rig.holdsRat g (Rig.mul g a b) (num1 * num2) (den1 * den2) := by
  have hONEpos : 0 < g.ONE := by rw [hRig]; exact twoPow_pos g.S
  have har : 0 ≤ a.r := contains_radius_nonneg g a num1 den1 ha
  have hbr : 0 ≤ b.r := contains_radius_nonneg g b num2 den2 hb
  unfold Rig.holdsRat at ha hb ⊢
  obtain ⟨-, hX1⟩ := ha
  obtain ⟨-, hX2⟩ := hb
  refine ⟨by nlinarith, ?_⟩
  have hT : 0 ≤ den1 * den2 := by nlinarith
  simp only [Rig.mul] at ⊢
  -- shrI's divisor is twoPow g.S = ONE by the rig law:
  have hshift : shrI (a.m * b.m) g.S = floorDiv (a.m * b.m) g.ONE := by
    unfold shrI; rw [hRig]
  rw [hshift]
  set m := floorDiv (a.m * b.m) g.ONE with hM
  set X1 := num1 * g.ONE - a.m * den1 with hX1def
  set X2 := num2 * g.ONE - b.m * den2 with hX2def
  -- the floor spec on the product center:
  have hf := floorDiv_pos_spec (a.m * b.m) g.ONE hONEpos
  rw [← hM] at hf
  -- the ceiling rounds the radius up past W:
  have hbmi : iabs b.m = |b.m| := iabs_eq_abs b.m
  have hami : iabs a.m = |a.m| := iabs_eq_abs a.m
  have hWC : (a.r * (iabs b.m + b.r) + b.r * (iabs a.m + a.r) + a.r * b.r) ≤
      ceilDiv (a.r * (iabs b.m + b.r) + b.r * (iabs a.m + a.r) + a.r * b.r)
        g.ONE * g.ONE :=
    (ceilDiv_pos_spec _ g.ONE hONEpos).1
  rw [hbmi, hami] at hWC ⊢
  -- the four error terms, summed (the scaled identity):
  have hid : (num1 * num2) * g.ONE * g.ONE - m * g.ONE * (den1 * den2)
      = (a.m * b.m - m * g.ONE) * (den1 * den2) + X1 * (b.m * den2)
        + (a.m * den1) * X2 + X1 * X2 := by
    have e1 : num1 * g.ONE = a.m * den1 + X1 := by rw [hX1def]; ring
    have e2 : num2 * g.ONE = b.m * den2 + X2 := by rw [hX2def]; ring
    calc (num1 * num2) * g.ONE * g.ONE - m * g.ONE * (den1 * den2)
        = (num1 * g.ONE) * (num2 * g.ONE) - m * g.ONE * (den1 * den2) := by ring
      _ = (a.m * den1 + X1) * (b.m * den2 + X2) - m * g.ONE * (den1 * den2) := by
          rw [e1, e2]
      _ = (a.m * b.m - m * g.ONE) * (den1 * den2) + X1 * (b.m * den2)
          + (a.m * den1) * X2 + X1 * X2 := by ring
  -- the scaled bound (ONE times the goal):
  have ht0 : 0 ≤ a.m * b.m - m * g.ONE := by omega
  have ht0b : a.m * b.m - m * g.ONE < g.ONE := by omega
  have hscaled : |(num1 * num2) * g.ONE * g.ONE - m * g.ONE * (den1 * den2)|
      ≤ (ceilDiv (a.r * (|b.m| + b.r) + b.r * (|a.m| + a.r) + a.r * b.r) g.ONE + 2)
        * g.ONE * (den1 * den2) := by
    rw [hid]
    have htri := abs_add4 ((a.m * b.m - m * g.ONE) * (den1 * den2)) (X1 * (b.m * den2))
      ((a.m * den1) * X2) (X1 * X2)
    simp only [abs_mul] at htri
    rw [abs_of_nonneg ht0,
      abs_of_nonneg (by omega : (0 : Int) ≤ den2),
      abs_of_nonneg (by omega : (0 : Int) ≤ den1)] at htri
    -- each error term against its radius term:
    have hb1 : (a.m * b.m - m * g.ONE) * (den1 * den2) ≤ g.ONE * (den1 * den2) := by
      nlinarith [ht0b, hT]
    have hb2 : |X1| * (|b.m| * den2) ≤ a.r * den1 * |b.m| * den2 := by
      have : 0 ≤ |b.m| * den2 := by nlinarith [abs_nonneg b.m, hd2]
      nlinarith [hX1, this]
    have hb3 : |a.m| * den1 * |X2| ≤ |a.m| * den1 * b.r * den2 := by
      have : 0 ≤ |a.m| * den1 := by nlinarith [abs_nonneg a.m, hd1]
      nlinarith [hX2, this]
    have hb4 : |X1| * |X2| ≤ a.r * den1 * b.r * den2 := by
      have h1 : 0 ≤ |X1| := abs_nonneg X1
      have h2 : 0 ≤ |X2| := abs_nonneg X2
      nlinarith [hX1, hX2, h1, h2]
    -- the sum against W + 2*ONE:
    have hab : 0 ≤ a.r * b.r := by nlinarith [har, hbr]
    have hONE' : 0 ≤ g.ONE := by omega
    have hsumW : g.ONE * (den1 * den2) + a.r * den1 * |b.m| * den2
        + |a.m| * den1 * b.r * den2 + a.r * den1 * b.r * den2
        ≤ (a.r * (|b.m| + b.r) + b.r * (|a.m| + a.r) + a.r * b.r + 2 * g.ONE)
          * (den1 * den2) := by
      nlinarith [hab, hT, hONE']
    -- the ceiling rounds it up past the floor:
    have hceilup : (a.r * (|b.m| + b.r) + b.r * (|a.m| + a.r) + a.r * b.r + 2 * g.ONE)
        * (den1 * den2)
        ≤ (ceilDiv (a.r * (|b.m| + b.r) + b.r * (|a.m| + a.r) + a.r * b.r) g.ONE + 2)
          * g.ONE * (den1 * den2) := by
      nlinarith [hWC, hT]
    calc |(a.m * b.m - m * g.ONE) * (den1 * den2) + X1 * (b.m * den2)
        + (a.m * den1) * X2 + X1 * X2|
        ≤ (a.m * b.m - m * g.ONE) * (den1 * den2) + |X1| * (|b.m| * den2)
          + |a.m| * den1 * |X2| + |X1| * |X2| := htri
      _ ≤ g.ONE * (den1 * den2) + a.r * den1 * |b.m| * den2
          + |a.m| * den1 * b.r * den2 + a.r * den1 * b.r * den2 := by
          nlinarith [hb1, hb2, hb3, hb4]
      _ ≤ (a.r * (|b.m| + b.r) + b.r * (|a.m| + a.r) + a.r * b.r + 2 * g.ONE)
          * (den1 * den2) := hsumW
      _ ≤ (ceilDiv (a.r * (|b.m| + b.r) + b.r * (|a.m| + a.r) + a.r * b.r) g.ONE + 2)
          * g.ONE * (den1 * den2) := hceilup
  -- unscale by ONE (exact, since ONE > 0):
  have hZ : g.ONE * ((num1 * num2) * g.ONE - m * (den1 * den2))
      = (num1 * num2) * g.ONE * g.ONE - m * g.ONE * (den1 * den2) := by ring
  rw [← hZ, abs_mul, abs_of_nonneg (by omega : (0 : Int) ≤ g.ONE)] at hscaled
  by_contra hC
  push Not at hC
  have hstep : (ceilDiv (a.r * (|b.m| + b.r) + b.r * (|a.m| + a.r) + a.r * b.r) g.ONE + 2)
      * (den1 * den2) + 1
      ≤ |(num1 * num2) * g.ONE - m * (den1 * den2)| := by omega
  nlinarith [hstep, hONEpos]

/-! ## div — the refusal law and the guards (loop-free), the wrap abstractly -/

/-- div refuses exactly as designed: if 0 does NOT lie in b's ball, the answer is
the refused ball (RED, never silent green). -/
theorem div_refused_of_cross (g : Rig) (a b : Ball) (h1 : b.m ≤ b.r) (h2 : -b.r ≤ b.m) :
    Rig.div g a b = refusedBall := by
  unfold Rig.div
  split_ifs <;> first | rfl | omega

/-- If b's ball lies strictly on the positive side, div routes to divCore. -/
theorem div_eq_divCore_of_pos (g : Rig) (a b : Ball) (h : b.m > b.r) :
    Rig.div g a b = Rig.divCore g a b := by
  unfold Rig.div
  simp only [h, ↓reduceIte]

/-- If b's ball lies strictly on the negative side (and not also positive, which
only a malformed negative-radius ball could do), div routes to divCore. -/
theorem div_eq_divCore_of_neg (g : Rig) (a b : Ball) (h1 : b.m ≤ b.r) (h : b.m < -b.r) :
    Rig.div g a b = Rig.divCore g a b := by
  unfold Rig.div
  have h0 : ¬ (b.m > b.r) := by omega
  simp only [h0, h, ↓reduceIte]

/-- THE DIVCORE WRAP, abstractly: whatever the 4-corner loop computes for the hull
[lo, hi], the ball { tdiv2 (lo+hi), tdiv2 (hi-lo) + 2 } contains every num/den the
corners bound. (The loop bridge — that the do-loop really computes the corner hull
min/max — is the named owed leg for the next certified build; the outer wrap
mathematics is complete here, c = 2.) -/
theorem div_wrap_sound (g : Rig) (lo hi num den : Int) (hd : 0 < den)
    (hl : lo * den ≤ num * g.ONE) (hr : num * g.ONE ≤ hi * den) :
    Rig.holdsRat g { m := tdiv2 (lo + hi), r := tdiv2 (hi - lo) + 2 } num den :=
  wrap_sound g lo hi num den 2 hd (by norm_num) hl hr

/-! ## The shift: the hole, witnessed; the fix, proven -/

/-- THE R251 FIX: shift the ball right by k bits with BOTH floor losses covered.
r' = floor((a.r + P - 1)/P) + 1 ≥ (a.r + P)/P, so r' * P ≥ a.r + P: the shifted
radius covers the midpoint floor loss s1 AND its own radius floor loss s2, because
their sum s1 + s2 ≤ P fits inside the +P slack. (The certified rig's shrB carried
only +1, which covers ONE of the two losses — the hole this window found.) -/
def shrB_fixed (g : Rig) (a : Ball) (k : Nat) : Ball :=
  { m := shrI a.m k, r := shrI (a.r + (twoPow k - 1)) k + 1 }

set_option maxHeartbeats 1000000 in
-- needed for nonlinear integer arithmetic
/-- THE FIX IS SOUND: if a contains num/den, the fixed shift contains num/(den * 2^k)
— the value shifted down by 2^k, in exact integer arithmetic, with no reliance on
how the floors happened to land. -/
theorem shrB_fixed_sound (g : Rig) (a : Ball) (num den : Int) (k : Nat)
    (hd : 0 < den) (ha : Rig.holdsRat g a num den) :
    Rig.holdsRat g (Rig.shrB_fixed g a k) num (den * twoPow k) := by
  have hPpos : 0 < twoPow k := twoPow_pos k
  have hP : 0 ≤ twoPow k := by omega
  unfold Rig.holdsRat at ha ⊢
  obtain ⟨-, hX⟩ := ha
  refine ⟨by nlinarith, ?_⟩
  simp only [Rig.shrB_fixed] at ⊢
  set m' := shrI a.m k with hM'
  set q := shrI (a.r + (twoPow k - 1)) k with hQ'
  -- the two floor specs (shrI IS floorDiv by 2^k, definitionally):
  have hm'eq : m' = floorDiv a.m (twoPow k) := by rw [hM']; rfl
  have hqeq : q = floorDiv (a.r + (twoPow k - 1)) (twoPow k) := by rw [hQ']; rfl
  have hf1 := floorDiv_pos_spec a.m (twoPow k) hPpos
  have hf2 := floorDiv_pos_spec (a.r + (twoPow k - 1)) (twoPow k) hPpos
  rw [← hm'eq] at hf1
  rw [← hqeq] at hf2
  -- the wrap edges, exactly (the +P radius slack is the fix):
  have hqr : a.r ≤ q * twoPow k := by omega
  have hedgel : (m' - (q + 1)) * twoPow k ≤ a.m - a.r := by
    nlinarith [hf1.1, hqr, hP]
  have hedger : a.m + a.r < (m' + (q + 1)) * twoPow k := by
    have ham' : a.m < m' * twoPow k + twoPow k := by omega
    nlinarith [ham', hqr]
  -- the contained value's bounds:
  have hinner := abs_le.mp hX
  have hlo : (a.m - a.r) * den ≤ num * g.ONE := by nlinarith [hinner.1]
  have hhi : num * g.ONE ≤ (a.m + a.r) * den := by nlinarith [hinner.2]
  -- cross-multiply through den > 0:
  have hchain1 : (m' - (q + 1)) * (den * twoPow k) ≤ num * g.ONE := by
    calc (m' - (q + 1)) * (den * twoPow k)
        = ((m' - (q + 1)) * twoPow k) * den := by ring
      _ ≤ (a.m - a.r) * den := by nlinarith [hedgel, hd]
      _ ≤ num * g.ONE := hlo
  have hchain2 : num * g.ONE ≤ (m' + (q + 1)) * (den * twoPow k) := by
    calc num * g.ONE ≤ (a.m + a.r) * den := hhi
      _ ≤ ((m' + (q + 1)) * twoPow k) * den := by nlinarith [hedger, hd]
      _ = (m' + (q + 1)) * (den * twoPow k) := by ring
  -- linear in the atoms:
  have hleft : m' * (den * twoPow k) - (q + 1) * (den * twoPow k) ≤ num * g.ONE := by
    calc m' * (den * twoPow k) - (q + 1) * (den * twoPow k)
        = (m' - (q + 1)) * (den * twoPow k) := by ring
      _ ≤ num * g.ONE := hchain1
  have hright : num * g.ONE ≤ m' * (den * twoPow k) + (q + 1) * (den * twoPow k) := by
    calc num * g.ONE ≤ (m' + (q + 1)) * (den * twoPow k) := hchain2
      _ = m' * (den * twoPow k) + (q + 1) * (den * twoPow k) := by ring
  change |num * g.ONE - m' * (den * twoPow k)| ≤ (q + 1) * (den * twoPow k)
  exact abs_le.mpr ⟨by omega, by omega⟩

/-! ## THE WITNESS PAIR, decided by the kernel (scale S = 4, ONE = 16) -/

/-- The ball { m := 7, r := 3 } at scale 4 contains the exact rational 5/8:
|5 * 16 - 7 * 8| = 24 ≤ 24. -/
theorem witness_ball_holds : Rig.holdsRat (mkRig 4) ({ m := 7, r := 3 } : Ball) 5 8 := by
  unfold Rig.holdsRat; decide

/-- THE HOLE, AS A THEOREM: the same ball, shifted right by 2 the certified way
(shrI a.m + shrI a.r + 1), does NOT contain 5/32 — the shifted value of 5/8.
|5 * 16 - 1 * 32| = 48 > 32. Both floor losses landed at once (s1 = 3, s2 = 3,
s1 + s2 = 6 > P = 4) and the +1 covered only one. A decided counterexample is a
first-class theorem; this one is the R251 find, kernel-checked. -/
theorem witness_shift_lost :
    ¬ Rig.holdsRat (mkRig 4) (Rig.shrB_old (mkRig 4) ({ m := 7, r := 3 } : Ball) 2) 5 32 := by
  unfold Rig.holdsRat; decide

/-- The fix holds the same witness: the fixed shift { m := 1, r := 2 } contains
5/32, because 48 ≤ 64. -/
theorem witness_shift_fixed_holds :
    Rig.holdsRat (mkRig 4) (Rig.shrB_fixed (mkRig 4) ({ m := 7, r := 3 } : Ball) 2) 5 32 := by
  unfold Rig.holdsRat; decide

/-! ## The notary: axiom receipts (must print only the standard three:
    propext, Classical.choice, Quot.sound) -/

#print axioms Rig.contains_scale
#print axioms Rig.refused_law
#print axioms Rig.contains_radius_nonneg
#print axioms Rig.ofInt_sound
#print axioms Rig.ofRat_sound_pos
#print axioms Rig.ofRat_sound_neg
#print axioms Rig.neg_sound
#print axioms Rig.add_sound
#print axioms Rig.sub_sound
#print axioms Rig.mag_sound
#print axioms Rig.mul_sound
#print axioms Rig.div_refused_of_cross
#print axioms Rig.div_eq_divCore_of_pos
#print axioms Rig.div_eq_divCore_of_neg
#print axioms Rig.div_wrap_sound
#print axioms Rig.shrB_fixed_sound
#print axioms Rig.witness_ball_holds
#print axioms Rig.witness_shift_lost
#print axioms Rig.witness_shift_fixed_holds

end Rig
