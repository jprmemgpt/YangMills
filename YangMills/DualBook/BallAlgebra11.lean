/-
BallAlgebra11_R269.lean — THE SQRT DOOR (the last op door)
(The Lean4 sqrt-door layer over the deployed walk-migration chain;
the rung pre-registered at the c2575 row of the build roadmap and built
this window from the certified ground: R268, the walk migration onto
shrB_fixed, closed and pushed at 45b121a — BallAlgebra10, 378 lines
deployed, 18,312 jobs, 0 errors, 0 sorry, notary 7/7 clean, wall
8.052s — with the two Monty fixes (mkRig dropped from the two unfold
lines in wit_walk_shift_balls_differ; Real.exp_nat_mul renamed to
Real.exp_natCast_mul in Rig_expFixed_walk_door) already in the deployed
tree. Every rig op now had a real-face door EXCEPT Rig.sqrt; this
module closes the table.)

PROVENANCE
  Built on the C99 engine pin 24d05e80ad0353e01fbb5fe7c06d3bc1, authored
  at the egress fence (codeload 000, elan 000, one probe, one-probe exit,
  the eighth fenced window, probed 2026-12-05 19:39:12Z): author-and-bank,
  compile owed to Monty (the R251-R268 pattern). This module imports the
  45b121a-green chain (BallAlgebra10 pulls 9, 8, 7, 6, 5, 4, 3, 2 and the
  harness) and composes its deployed-green laws verbatim, by their
  deployed names:

    natSqrtF_floor (BallAlgebra4, R262/R260: the Newton floor law on the
      fuel twin, unconditional) and iceilSqrtIF_sq' (BallAlgebra4, R260:
      the ceiling law, unconditional);
    isqrtI_eq_isqrtIF, iceilSqrtI_eq_iceilSqrtIF, natSqrt_eq_natSqrtF,
      Rig_sqrt_eq_sqrtF (BallAlgebra3, R261: the twin bridges, every one
      by rfl — the deployed names and their fuel twins are the same
      function to the kernel);
    isqrtIF_nonneg, iceilSqrtIF_nonneg, twoPow_add (BallAlgebra2, R252);
    tdiv2_bounds and twoPow_pos (R251: the tdiv2 wrap law the deployed
      wrap_sound and ofRat_sound already run on, and the positivity of
      the scale);
    Rig.ofInt_real, Rig.ofRat_real, Rig.neg_real, Rig.add_real
      (BallAlgebra6, R264: the deployed real-face linear doors);
    sqrtF_witness_2_m, sqrtF_witness_2_r (BallAlgebra2, R252: the
      unsitting case's bracket pair, kernel-decided, {22, 4}).

WHAT THIS MODULE PROVES (the soundness table CLOSES as an algebra:
the last op without a real-face door gets it, and the door composes
with the deployed linear doors):

  Stone 1, THE DEPLOYED CORNER LAWS:
    isqrtI_sq — the floor law on the deployed name: for n ≥ 0,
    isqrtI n squares back under n. (The R252/R262 Newton floor law
    carried to the deployed name across the R261 twin bridge.)
    iceilSqrtI_sq — the ceiling law on the deployed name, unconditional:
    n ≤ iceilSqrtI n squared. (The R260 law across the same bridge.)

  Stone 2, THE REAL MIDPOINT WRAP:
    tdiv2_mid_real — the wrap law in ℝ: any real w with lo ≤ w ≤ hi
    lands in the ball {tdiv2 (lo + hi), tdiv2 (hi − lo) + 2}. The
    integer hull is the deployed wrap_sound's own (the R261 tdiv2_bounds
    atoms, read by omega exactly as the deployed wrap reads them); the
    two edges cross the cast by exact arithmetic and close linearly.

  Stone 3, THE SQRT DOOR:
    Rig.sqrt_real — if the ball a holds the real x at scale ONE, the
    sqrt ball holds √x. BOTH FACES: x ≥ 0 walks the bracket pair (the
    floor corner squares under x·ONE, the ceiling corner squares over
    it, the half-scale identity √(x·ONE) = √x·2^(S/2) carries the value
    between the corners scaled by 2^(S/2), and the real midpoint wrap
    holds the midpoint); x < 0 collapses (a.m < a.r, the lower corner
    is zero, √x = 0, and the ball's own +2 radius carries the midpoint).
    No guard on the sign: the door is TOTAL, like the rig's other doors.
    The interval facts ride only the ancient monotone pair
    Real.sqrt_le_sqrt + Real.sqrt_sq (plus Real.sqrt_mul and
    Real.sqrt_negative) — the stable core, no iff-forms whose
    hypothesis shapes drift across Mathlib versions.

  Stone 4, THE TABLE CARD:
    Rig.sqrt_table_card — the door composed with the deployed linear
    doors: the root of the root, the root of the reflection, the root
    of the sum. Three rows, every one a composition, nothing new.

  Stone 5, THE WITNESSES:
    wit_sqrt_one — the perfect square (the ball of 1 roots to the ball
    that holds 1), composed through the door.
    wit_sqrt_two_m / wit_sqrt_two_r — THE UNSITTING CASE's bracket pair
    {22, 4}, kernel-decided on the deployed name (the R252 twins across
    the bridge). The smallest number that never sits still in a ball,
    held by the pair that brackets it.
    wit_sqrt_two — the door holds √2 itself, whole.
    wit_sqrt_negative_m / wit_sqrt_negative_r — the negative site's
    ball {2, 4}, kernel-decided.
    wit_sqrt_negative — the door holds even the imaginary root's real
    face: √(−1) = 0, carried by the ball's own slack.

NEW MATHLIB DEPENDENCIES (all ancient, all listed for the Monty run
card, fallbacks there): Real.sqrt_le_sqrt (monotone, no hypothesis),
Real.sqrt_sq (0 ≤ a → √(a·a) = a), Real.sqrt_mul (0 ≤ a →
√(a·b) = √a·√b), Real.sqrt_negative (x < 0 → √x = 0),
Real.sqrt_one, abs_le (ℝ), Int.abs_le, Int.mul_nonneg, Int.cast
monotonicity through exact_mod_cast / push_cast.

THE HONEST FENCE NOTE: this window is the eighth fenced window: the
chain Papa ordered could not launch here, so the compile is owed to
Monty. The file is authored against the deployed-green shapes verbatim
(the same tactic patterns that already passed on Monty's Mathlib —
omega over the tdiv2_bounds atoms as in wrap_sound, exact_mod_cast and
push_cast as in the B6 doors, nlinarith corner sandwiches as in the B2
sqrt law), so the Monty run is a one-pass check, not a re-derivation.
-/

import Mathlib
import YangMills.DualBook.BallAlgebra10

set_option linter.unusedVariables false

namespace BallAlg2

/-! ## Stone 1: the deployed corner laws -/

/-- THE FLOOR LAW ON THE DEPLOYED NAME: for n ≥ 0, isqrtI n squares
back under n. The R252/R262 Newton floor law (natSqrtF_floor, deployed
unconditionally in BallAlgebra4), carried to the deployed isqrtI
across the R261 twin bridge — the same route the deployed ceiling
law already takes. -/
theorem isqrtI_sq (n : Int) (hn : 0 ≤ n) : isqrtI n * isqrtI n ≤ n := by
  rw [isqrtI_eq_isqrtIF]
  by_cases hn0 : n ≤ 0
  · unfold isqrtIF
    rw [if_pos hn0]
    omega
  · unfold isqrtIF
    rw [if_neg hn0]
    have htn : ((n.toNat : Int)) = n := by omega
    have hfl := natSqrtF_floor n.toNat
    have hcast : ((natSqrtF n.toNat * natSqrtF n.toNat : Nat) : Int)
        = ((natSqrtF n.toNat : Int)) * ((natSqrtF n.toNat : Int)) := by
      push_cast; ring
    have h1 : ((natSqrtF n.toNat * natSqrtF n.toNat : Nat) : Int)
        ≤ ((n.toNat : Nat) : Int) := by exact_mod_cast hfl.1
    omega

/-- THE CEILING LAW ON THE DEPLOYED NAME: n ≤ iceilSqrtI n squared,
unconditional. The R260 law (iceilSqrtIF_sq', deployed in
BallAlgebra4), across the R261 twin bridge. -/
theorem iceilSqrtI_sq (n : Int) : n ≤ iceilSqrtI n * iceilSqrtI n := by
  rw [iceilSqrtI_eq_iceilSqrtIF]
  exact iceilSqrtIF_sq' n

/-! ## Stone 2: the real midpoint wrap -/

/-- THE REAL FACE OF THE DEPLOYED WRAP: any real w with lo ≤ w ≤ hi
lands in the ball {tdiv2 (lo + hi), tdiv2 (hi − lo) + 2}. The integer
hull is the deployed wrap_sound's own — the R251 tdiv2_bounds atoms,
read by omega exactly as the deployed wrap reads them (the same two
hbr equalities, c = 2 here); the two edges cross the cast exactly and
close linearly on both sides. This is the stone the sqrt door's finale
speaks. -/
theorem tdiv2_mid_real (lo hi : Int) (w : ℝ)
    (h1 : ((lo : Int):ℝ) ≤ w) (h2 : w ≤ ((hi : Int):ℝ)) :
    |w - ((tdiv2 (lo + hi) : Int):ℝ)| ≤ ((tdiv2 (hi - lo) + 2 : Int):ℝ) := by
  have hb1 := tdiv2_bounds (lo + hi)
  have hb2 := tdiv2_bounds (hi - lo)
  -- the integer hull: c − rad ≤ lo and hi ≤ c + rad (the wrap_sound shape)
  have hedgel : tdiv2 (lo + hi) - (tdiv2 (hi - lo) + 2) ≤ lo := by
    have hbr : 2 * (tdiv2 (lo + hi) - (tdiv2 (hi - lo) + 2))
        = 2 * tdiv2 (lo + hi) - 2 * tdiv2 (hi - lo) - 4 := by ring
    omega
  have hedger : hi ≤ tdiv2 (lo + hi) + (tdiv2 (hi - lo) + 2) := by
    have hbr : 2 * (tdiv2 (lo + hi) + (tdiv2 (hi - lo) + 2))
        = 2 * tdiv2 (lo + hi) + 2 * tdiv2 (hi - lo) + 4 := by ring
    omega
  -- cross the cast, exactly:
  have hc1 : ((tdiv2 (lo + hi) - (tdiv2 (hi - lo) + 2) : Int):ℝ)
      ≤ ((lo : Int):ℝ) := by exact_mod_cast hedgel
  have hc2 : ((hi : Int):ℝ)
      ≤ ((tdiv2 (lo + hi) + (tdiv2 (hi - lo) + 2) : Int):ℝ) := by
    exact_mod_cast hedger
  push_cast at hc1 hc2 ⊢
  rw [abs_le]
  constructor
  · linarith [hc1, h1]
  · linarith [hc2, h2]

/-! ## Stone 3: THE SQRT DOOR -/

set_option maxHeartbeats 1000000 in
/-- THE SQRT DOOR: if the ball a holds the real x at scale ONE, the
sqrt ball holds √x. Both faces, no sign guard — the door is total,
like the rig's other doors:

  x ≥ 0: the corners bracket √(x·ONE) — the floor corner squares under
  x·ONE (isqrtI_sq under the containment edge), the ceiling corner
  squares over it (iceilSqrtI_sq over the other edge) — the monotone
  pair (Real.sqrt_le_sqrt + Real.sqrt_sq) turns the squared facts into
  the bracket, the half-scale identity √(x·ONE) = √x·2^(S/2) (Real.sqrt_
  mul + Real.sqrt_sq on the scale) carries the value between the
  corners scaled by 2^(S/2), and the real midpoint wrap holds the
  midpoint at radius tdiv2 (hi − lo) + 2.

  x < 0: the containment edge puts a.m < a.r, the lower corner is zero,
  √x = 0 (Real.sqrt_negative), and the ball's own +2 radius carries
  the midpoint of [0, hi]. -/
theorem Rig.sqrt_real (g : Rig) (a : Ball) (x : ℝ)
    (hRig : g.ONE = twoPow g.S) (hEven : 2 * (g.S / 2) = g.S)
    (hx : Rig.holdsReal g a x) :
    Rig.holdsReal g (Rig.sqrt g a) (Real.sqrt x) := by
  have hone : 0 < g.ONE := by rw [hRig]; exact twoPow_pos g.S
  have hONEpos : (0 : ℝ) < ((g.ONE : Int):ℝ) := by exact_mod_cast hone
  have hP : 0 < twoPow (g.S / 2) := twoPow_pos _
  -- the half-scale identity, integer face: (2^(S/2))² = 2^S
  have hS2 : g.S = g.S / 2 + g.S / 2 := by omega
  have hAAint : twoPow (g.S / 2) * twoPow (g.S / 2) = twoPow g.S := by
    rw [← twoPow_add, ← hS2]
  -- the containment edges of a at x, in ℝ
  unfold Rig.holdsReal at hx
  have hinner := abs_le.mp hx
  have hlow : ((a.m : Int):ℝ) - ((a.r : Int):ℝ) ≤ x * ((g.ONE : Int):ℝ) := by
    linarith [hinner.1]
  have hhigh : x * ((g.ONE : Int):ℝ) ≤ ((a.m : Int):ℝ) + ((a.r : Int):ℝ) := by
    linarith [hinner.2]
  -- unfold the door's ball, exactly, by rfl (the lets are zeta)
  have hdef : Rig.sqrt g a
      = { m := tdiv2 ((if a.m < a.r then (0 : Int) else isqrtI (a.m - a.r))
            * twoPow (g.S / 2)
            + iceilSqrtI (a.m + a.r) * twoPow (g.S / 2)),
          r := tdiv2 (iceilSqrtI (a.m + a.r) * twoPow (g.S / 2)
            - (if a.m < a.r then (0 : Int) else isqrtI (a.m - a.r))
            * twoPow (g.S / 2)) + 2 } := rfl
  rw [hdef]
  unfold Rig.holdsReal
  dsimp only
  -- the corner abbreviations (they now occur in the goal)
  set loV : Int := if a.m < a.r then 0 else isqrtI (a.m - a.r) with hloV
  set hiV : Int := iceilSqrtI (a.m + a.r) with hhiV
  set A : Int := twoPow (g.S / 2) with hA
  -- the bracket, both faces:
  have hbracket : ((loV * A : Int):ℝ) ≤ Real.sqrt x * ((g.ONE : Int):ℝ) ∧
      Real.sqrt x * ((g.ONE : Int):ℝ) ≤ ((hiV * A : Int):ℝ) := by
    by_cases hxpos : 0 ≤ x
    · -- THE POSITIVE FACE: the bracket pair walk
      have hPAR : (0 : ℝ) < ((A : Int):ℝ) := by
        rw [hA]; exact_mod_cast hP
      have hApos : (0 : ℝ) ≤ ((A : Int):ℝ) := hPAR.le
      have hxONEpos : (0 : ℝ) ≤ x * ((g.ONE : Int):ℝ) := by
        nlinarith [hxpos, hONEpos]
      have hloV0 : 0 ≤ loV := by
        by_cases hlt : a.m < a.r
        · rw [hloV, if_pos hlt]
        · rw [hloV, if_neg hlt, isqrtI_eq_isqrtIF]
          exact isqrtIF_nonneg _
      have hhiV0 : 0 ≤ hiV := by
        rw [hhiV, iceilSqrtI_eq_iceilSqrtIF]
        exact iceilSqrtIF_nonneg _
      -- the LO corner squares under x·ONE
      have hloVsq : ((loV : Int):ℝ) * ((loV : Int):ℝ)
          ≤ x * ((g.ONE : Int):ℝ) := by
        by_cases hlt : a.m < a.r
        · rw [hloV, if_pos hlt]
          push_cast
          linarith [hxONEpos]
        · rw [hloV, if_neg hlt]
          have hmr : 0 ≤ a.m - a.r := by omega
          have hisq := isqrtI_sq (a.m - a.r) hmr
          have hc : ((isqrtI (a.m - a.r) * isqrtI (a.m - a.r) : Int):ℝ)
              ≤ ((a.m - a.r : Int):ℝ) := by exact_mod_cast hisq
          push_cast at hc
          linarith [hc, hlow]
      -- the HI corner squares over x·ONE
      have hhiVsq : x * ((g.ONE : Int):ℝ)
          ≤ ((hiV : Int):ℝ) * ((hiV : Int):ℝ) := by
        have hc : ((a.m + a.r : Int):ℝ)
            ≤ ((iceilSqrtI (a.m + a.r) * iceilSqrtI (a.m + a.r) : Int):ℝ) := by
          exact_mod_cast iceilSqrtI_sq (a.m + a.r)
        push_cast at hc
        rw [hhiV]
        linarith [hc, hhigh]
      -- the corners bracket √(x·ONE) — the monotone pair, no iff-forms
      have hloV0R : (0 : ℝ) ≤ ((loV : Int):ℝ) := by exact_mod_cast hloV0
      have hhiV0R : (0 : ℝ) ≤ ((hiV : Int):ℝ) := by exact_mod_cast hhiV0
      have hWlo : ((loV : Int):ℝ) ≤ Real.sqrt (x * ((g.ONE : Int):ℝ)) := by
        rw [← Real.sqrt_mul_self hloV0R]
        exact Real.sqrt_le_sqrt hloVsq
      have hWhi : Real.sqrt (x * ((g.ONE : Int):ℝ)) ≤ ((hiV : Int):ℝ) := by
        rw [← Real.sqrt_mul_self hhiV0R]
        exact Real.sqrt_le_sqrt hhiVsq
      -- the half-scale identity, real face: √(x·ONE) = √x·2^(S/2)
      have hAA : ((A : Int):ℝ) * ((A : Int):ℝ) = ((g.ONE : Int):ℝ) := by
        rw [hA, hRig]
        exact_mod_cast hAAint
      have hscal1 : Real.sqrt (x * ((g.ONE : Int):ℝ))
          = Real.sqrt x * ((A : Int):ℝ) := by
        rw [← hAA, Real.sqrt_mul hxpos, Real.sqrt_mul_self hApos]
      have hscal : Real.sqrt x * ((g.ONE : Int):ℝ)
          = Real.sqrt (x * ((g.ONE : Int):ℝ)) * ((A : Int):ℝ) := by
        rw [hscal1, ← hAA]
        ring
      -- the bracket, scaled:
      refine ⟨?_, ?_⟩
      · rw [hscal]
        push_cast
        nlinarith [hWlo, hPAR]
      · rw [hscal]
        push_cast
        nlinarith [hWhi, hPAR]
    · -- THE NEGATIVE FACE: the collapse to zero
      have hxneg : x < 0 := not_le.mp hxpos
      have hxONE : x * ((g.ONE : Int):ℝ) < 0 := by nlinarith [hxneg, hONEpos]
      have hamr : a.m < a.r := by
        have h2 : ((a.m - a.r : Int):ℝ) < 0 := by
          have h3 : ((a.m - a.r : Int):ℝ) ≤ x * ((g.ONE : Int):ℝ) := by
            push_cast; linarith
          linarith [h3, hxONE]
        have h4 : a.m - a.r < 0 := by exact_mod_cast h2
        omega
      have hloV0 : loV = 0 := by rw [hloV, if_pos hamr]
      have hhiV0 : 0 ≤ hiV := by
        rw [hhiV, iceilSqrtI_eq_iceilSqrtIF]
        exact iceilSqrtIF_nonneg _
      have hA0 : 0 ≤ A := by rw [hA]; exact hP.le
      have hhi0 : 0 ≤ hiV * A := Int.mul_nonneg hhiV0 hA0
      have hz : Real.sqrt x = 0 := Real.sqrt_eq_zero_of_nonpos hxneg.le
      refine ⟨?_, ?_⟩
      · rw [hloV0, hz]
        push_cast
        norm_num
      · rw [hz, zero_mul]
        exact_mod_cast hhi0
  obtain ⟨hLO, hHI⟩ := hbracket
  -- the finale: the door's ball is the wrap of the bracket
  exact tdiv2_mid_real (loV * A) (hiV * A)
    (Real.sqrt x * ((g.ONE : Int):ℝ)) hLO hHI

/-! ## Stone 4: the table card -/

/-- THE SOUNDNESS TABLE, COMPLETE: the sqrt door composed with the
deployed linear doors (BallAlgebra6, R264) — the root of the root, the
root of the reflection, the root of the sum. Three rows, every one a
composition of deployed doors and the new one; nothing new is proven
here, the table merely CLOSES, as an algebra closes. -/
theorem Rig.sqrt_table_card (g : Rig) (a : Ball) (x : ℝ)
    (hRig : g.ONE = twoPow g.S) (hEven : 2 * (g.S / 2) = g.S)
    (hx : Rig.holdsReal g a x) :
    Rig.holdsReal g (Rig.sqrt g (Rig.sqrt g a)) (Real.sqrt (Real.sqrt x)) ∧
    Rig.holdsReal g (Rig.sqrt g (Rig.neg g a)) (Real.sqrt (-x)) ∧
    Rig.holdsReal g (Rig.sqrt g (Rig.add g a a)) (Real.sqrt (x + x)) := by
  have h1 := Rig.sqrt_real g a x hRig hEven hx
  have h2 := Rig.sqrt_real g (Rig.sqrt g a) (Real.sqrt x) hRig hEven h1
  have h3 := Rig.neg_real g a x hx
  have h4 := Rig.sqrt_real g (Rig.neg g a) (-x) hRig hEven h3
  have h5 := Rig.add_real g a a x x hx hx
  have h6 := Rig.sqrt_real g (Rig.add g a a) (x + x) hRig hEven h5
  exact ⟨h2, h4, h6⟩

/-! ## Stone 5: the witnesses -/

/-- The perfect square, composed through the door: the ball of 1 at
scale 4 roots to the ball {16, 2}, which holds 1. -/ 
theorem wit_sqrt_one :
    Rig.holdsReal (mkRig 4) (Rig.sqrt (mkRig 4) (Rig.ofInt (mkRig 4) 1)) (1 : ℝ) := by
  have h := Rig.sqrt_real (mkRig 4) (Rig.ofInt (mkRig 4) 1) 1
    rfl (by decide) (Rig.ofInt_real (mkRig 4) 1)
  rwa [Real.sqrt_one] at h

/-- THE UNSITTING CASE's bracket pair, kernel-decided on the deployed
name: the ball of 2 at scale 4 roots to {m := 22, r := 4} — the R252
witness twins across the R261 bridge. The smallest number that never
sits still in a ball, held by the pair that brackets it. -/
theorem wit_sqrt_two_m : (Rig.sqrt (mkRig 4) (Rig.ofRat (mkRig 4) 2 1)).m = 22 := by
  rw [Rig_sqrt_eq_sqrtF]
  exact sqrtF_witness_2_m

theorem wit_sqrt_two_r : (Rig.sqrt (mkRig 4) (Rig.ofRat (mkRig 4) 2 1)).r = 4 := by
  rw [Rig_sqrt_eq_sqrtF]
  exact sqrtF_witness_2_r

/-- The door holds √2 itself, whole: the bracket pair {22, 4} at scale
ONE = 16 means |√2·16 − 22| ≤ 4 — the interval [18, 26] brackets
16√2 ≈ 22.627, and the door proves it without ever naming a digit of
√2. -/
theorem wit_sqrt_two :
    Rig.holdsReal (mkRig 4) (Rig.sqrt (mkRig 4) (Rig.ofRat (mkRig 4) 2 1))
      (Real.sqrt 2) := by
  have h2 : Rig.holdsReal (mkRig 4) (Rig.ofRat (mkRig 4) 2 1) 2 := by
    have h := Rig.ofRat_real (mkRig 4) 2 1 (by decide)
    simpa using h
  exact Rig.sqrt_real (mkRig 4) (Rig.ofRat (mkRig 4) 2 1) 2 rfl (by decide) h2

/-- The negative site, kernel-decided: the ball of −1 at scale 4 roots
to {m := 2, r := 4}. -/
theorem wit_sqrt_negative_m :
    (Rig.sqrt (mkRig 4) (Rig.ofInt (mkRig 4) (-1))).m = 2 := by
  decide

theorem wit_sqrt_negative_r :
    (Rig.sqrt (mkRig 4) (Rig.ofInt (mkRig 4) (-1))).r = 4 := by
  decide

/-- The door holds even the imaginary root's real face: √(−1) = 0,
carried by the ball's own slack — the negative face, witnessed. -/
theorem wit_sqrt_negative :
    Rig.holdsReal (mkRig 4) (Rig.sqrt (mkRig 4) (Rig.ofInt (mkRig 4) (-1)))
      (Real.sqrt (-1)) :=
  Rig.sqrt_real (mkRig 4) (Rig.ofInt (mkRig 4) (-1)) (-1) rfl (by decide)
    (Rig.ofInt_real (mkRig 4) (-1))

/-! ### The notary: every theorem above, its axiom debt on the table. -/

#print axioms isqrtI_sq
#print axioms iceilSqrtI_sq
#print axioms tdiv2_mid_real
#print axioms Rig.sqrt_real
#print axioms Rig.sqrt_table_card
#print axioms wit_sqrt_one
#print axioms wit_sqrt_two_m
#print axioms wit_sqrt_two_r
#print axioms wit_sqrt_two
#print axioms wit_sqrt_negative_m
#print axioms wit_sqrt_negative_r
#print axioms wit_sqrt_negative

end BallAlg2
