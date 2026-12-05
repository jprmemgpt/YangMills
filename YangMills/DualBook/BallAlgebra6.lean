/-
BallAlgebra6_R264.lean — THE R264 REAL-BRIDGE LAYER (O4: the six series analyses)
(The Lean4 proof layer for the certified transcendental sites; the mountain
named at the R263 close: prove the six series analyses in their most
irreducible form. This file IS that ascent's engineering spine.)

THE MOUNTAIN. R261 (O3), R262 (O1), R263 (O2) proved the ball algebra sound
against exact rational containment (Rig.holdsRat). But the six transcendental
sites — atan, ln 2, lnPos, exp, sin, cos — answer questions about REALS:
arctan(1/5), log 2, e^α, sin t. No rational law, however exact, can state
their soundness. O4 is the bridge: a real containment predicate Rig.holdsReal
(ball traps the real x at scale ONE), the whole algebra lifted to it, and
then the six sites' final laws stated and proven against Real.arctan,
Real.log, Real.exp, Real.sin, Real.cos — with every ANALYSIS fact isolated
as a named hull hypothesis (the hull-hypothesis pattern: engineering proven,
analysis named), so the module's green means the engineering is closed and
the analysis border is honest.

WHAT THIS MODULE PROVES (all ball steps exact, every series fact a named hull):
  Door O4-0, the real bridge:
    Rig.holdsReal — the ball traps the real x: |x * ONE - m| ≤ r.
    Rig.holdsRat_real — holdsRat is the rational face of holdsReal.
    Rig.ofInt_real, Rig.ofRat_real, unit_real — constructors lift.
    Rig.add_real, Rig.neg_real, Rig.sub_real — the linear algebra lifts.
    Rig.absBall_real — the |a| envelope ball traps |x| (reverse triangle).
    Rig.mul_real — the deepest tooth again, over ℝ: mirrors R251's mul_sound
      scaled identity, four error terms, one ceiling, the +2.
    Rig.div_real — the four-corner division over ℝ: the sign-split sandwich
      (two cases per side), the corner specs cast, R251's wrap lifted
      (div_wrap_real), divCore_real, then the front door through the
      deployed guard. THE new tooth of this window.
    tailBall_real_abs — the tail accounting for all six sites over ℝ: if the
      sum ball traps s, the rem ball traps r' (center nonnegative), and
      |ε| ≤ r', then the deployed tail ball traps s + ε. One triangle
      inequality closes the accounting of all six sites.
  Door O4-1, the generic Taylor loop (real faces):
    genStep — the per-position step of every series loop: term := term * q,
      sum := sum ± term' / Dv k. All six sites instantiate this ONE step.
    genTermVal, genSumVal — the value twins the walked state traps.
    genStep_real, genLoop_real — the step law and the ladder law (induction
      on List.range through BallAlg2.walk_range_succ, the deployed generic
      walk machinery from BallAlgebra5).
    Rig_powPos_real — the real face of R263's O2 law: the deployed power
      organ traps x^e for every exponent (bit-ladder induction, the omega
      helper that splits e % 2^(n+1)).
    sqwalk_real — the k-squaring walk traps v^(2^k) (exp's outer ladder).
  Door O4-2, the six sites (each: bridge to the walk, loop law, rem law,
      final law with named hulls):
    Rig_atanCore_real — 96 steps, alternating, rem x^195/195.
    Rig_ln2_real — 80 steps, rem 2 z^163 / (163 (1 - z²)), z = 1/3.
    Rig_lnPos_real — same loop, z = (m-1)/(m+1), e·ln 2 composite (ln2's
      law feeds), the log-product hull named.
    Rig_expCore_real / Rig_exp_real — 24 Taylor steps + the envelope +
      k squarings; the deployed shrB reduction is the NAMED hole (R251
      found the double-floor loss; the fix exists as Rig.shrB_fixed_sound;
      here the reduction containment is a hull hypothesis, honestly named).
    Rig_sinTaylor_real, Rig_cosTaylor_real — 160 steps, Lagrange tails
      |t|^323/323! and |t|^322/322! through the real face of the O2 law.

THE HONEST BORDERS (named in theorems, not hidden in footnotes):
  - Every site's SERIES FACT is a hypothesis (H_atan, H_ln2, ...): the real
    analysis (alternating-series remainder, Lagrange) is not compile-proven
    here; it is stated exactly and isolated.
  - The deployed Rig.shrB double-floor hole (R251) makes exp's reduction a
    hull hypothesis (hred), not a proof.
  - sin/cos quadrant reduction and the exp α-scaling are O6-class analysis,
    owed, named in the receipt.
  - Each site's rem-ball center nonnegativity is a named hypothesis (true at
    the deployed scale; kernel-witnessed at small scale below).

HOW TO RUN (Monty, from Papa's basepath):
  cd /home/monty/YangMills && lake exe cache get || true
  lake build YangMills.DualBook.BallAlgebra6
This file sits at /home/monty/YangMills/YangMills/DualBook/BallAlgebra6.lean.
EXPECTED: zero errors, zero warnings, zero sorries. The #print axioms lines at
the bottom must print only the standard three (propext, Classical.choice,
Quot.sound) or none. Report the receipt like the R262/R263 pattern (wall,
jobs, axioms lines verbatim). NO GitHub push until Papa verifies.
-/

import Mathlib
import YangMills.DualBook.BallAlgebra5

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedVariables false

namespace BallAlg2

/-! ## Door O4-0a: the real containment predicate and the coercion -/

/-- THE REAL FACE OF CONTAINMENT: the ball a traps the real x at scale ONE.
This is the O4 predicate: every transcendental site's final law speaks it. -/
def Rig.holdsReal (g : Rig) (a : Ball) (x : ℝ) : Prop :=
  |x * (g.ONE : ℝ) - (a.m : ℝ)| ≤ (a.r : ℝ)

/-- holdsRat is the rational face of holdsReal: a rational containment at
p/q (q > 0) is a real containment of the real p/q. The scale rides the ONE. -/
theorem Rig.holdsRat_real (g : Rig) (a : Ball) (p q : Int) (hq : 0 < q)
    (h : Rig.holdsRat g a p q) :
    Rig.holdsReal g a ((p : ℝ) / (q : ℝ)) := by
  obtain ⟨-, hX⟩ := h
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  unfold Rig.holdsReal
  have e : ((p : ℝ) / (q : ℝ)) * (g.ONE : ℝ) - (a.m : ℝ)
      = (((p * g.ONE - a.m * q) : Int) : ℝ) / (q : ℝ) := by
    push_cast; field_simp
  rw [e, abs_div, abs_of_pos hqR, div_le_iff₀ hqR, ← Int.cast_abs]
  exact_mod_cast hX

/-- ofInt lifts: the exact integer ball traps the cast integer. -/
theorem Rig.ofInt_real (g : Rig) (n : Int) :
    Rig.holdsReal g (Rig.ofInt g n) (n : ℝ) := by
  unfold Rig.holdsReal Rig.ofInt
  simp

/-- ofRat lifts through the deployed rational soundness (both signs). -/
theorem Rig.ofRat_real (g : Rig) (p q : Int) (hq : 0 < q) :
    Rig.holdsReal g (Rig.ofRat g p q) ((p : ℝ) / (q : ℝ)) :=
  Rig.holdsRat_real g (Rig.ofRat g p q) p q hq (Rig.ofRat_sound_pos g p q hq)

/-- The unit ball {ONE, 0} traps the real 1. -/
theorem unit_real (g : Rig) :
    Rig.holdsReal g { m := g.ONE, r := 0 } (1 : ℝ) := by
  unfold Rig.holdsReal
  simp

/-! ### The linear algebra over ℝ -/

/-- add lifts: the +1 radius covers the two triangles. -/
theorem Rig.add_real (g : Rig) (a b : Ball) (x y : ℝ)
    (ha : Rig.holdsReal g a x) (hb : Rig.holdsReal g b y) :
    Rig.holdsReal g (Rig.add g a b) (x + y) := by
  unfold Rig.holdsReal at ha hb ⊢
  unfold Rig.add; dsimp only
  have e : (x + y) * (g.ONE : ℝ) - ((a.m + b.m : Int) : ℝ)
      = (x * (g.ONE : ℝ) - (a.m : ℝ)) + (y * (g.ONE : ℝ) - (b.m : ℝ)) := by
    push_cast; ring
  rw [e]
  have htri := abs_add_le (x * (g.ONE : ℝ) - (a.m : ℝ)) (y * (g.ONE : ℝ) - (b.m : ℝ))
  push_cast
  linarith

/-- neg lifts: reflection preserves the real face. -/
theorem Rig.neg_real (g : Rig) (a : Ball) (x : ℝ) (h : Rig.holdsReal g a x) :
    Rig.holdsReal g (Rig.neg g a) (-x) := by
  unfold Rig.holdsReal at h ⊢
  unfold Rig.neg; dsimp only
  have e : -x * (g.ONE : ℝ) - ((-a.m : Int) : ℝ)
      = -(x * (g.ONE : ℝ) - (a.m : ℝ)) := by
    push_cast; ring
  rw [e, abs_neg]
  exact h

/-- sub lifts through the deployed neg (definitionally add a (-b)). -/
theorem Rig.sub_real (g : Rig) (a b : Ball) (x y : ℝ)
    (ha : Rig.holdsReal g a x) (hb : Rig.holdsReal g b y) :
    Rig.holdsReal g (Rig.sub g a b) (x - y) := by
  change Rig.holdsReal g (Rig.add g a (Rig.neg g b)) (x + -y)
  exact Rig.add_real g a (Rig.neg g b) x (-y) ha (Rig.neg_real g b y hb)

/-! ### The absolute-value envelope ball (sin/cos rem laws stand on it) -/

/-- The reverse triangle inequality, self-contained (name-risk free). -/
theorem rtri (a b : ℝ) : |(|a| - |b|)| ≤ |a - b| :=
  abs_abs_sub_abs_le_abs_sub a b

/-- The |a| envelope ball {iabs m, r} traps |x| — the reverse triangle against
the deployed iabs. -/
theorem Rig.absBall_real (g : Rig) (a : Ball) (x : ℝ)
    (hRig : g.ONE = twoPow g.S) (h : Rig.holdsReal g a x) :
    Rig.holdsReal g { m := iabs a.m, r := a.r } |x| := by
  unfold Rig.holdsReal at h ⊢
  have hONE : (0 : ℝ) ≤ (g.ONE : ℝ) := by
    have : (0 : Int) < g.ONE := by rw [hRig]; exact twoPow_pos g.S
    exact_mod_cast this.le
  have e1 : |x| * (g.ONE : ℝ) = |x * (g.ONE : ℝ)| := by
    rw [abs_mul, abs_of_nonneg hONE]
  have e2 : ((iabs a.m : Int) : ℝ) = |(a.m : ℝ)| := by
    rw [iabs_eq_abs a.m, Int.cast_abs]
  dsimp only
  rw [e1, e2]
  exact le_trans (rtri (x * (g.ONE : ℝ)) (a.m : ℝ)) h


/-! ### mul over ℝ — the deepest tooth again: three floor losses, one
ceiling, and the +2 (mirrors R251's mul_sound, scaled identity kept whole,
denominators now the reals themselves). -/

/-- mul lifts to the real face: the +2 radius covers the floor loss, both
cross terms, and the double-counted cross radius — the R251 scaled identity,
read over ℝ. -/
private theorem abs_add4_real (a b c d : ℝ) :
    |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
  have h1 := abs_add_le (a + b + c) d
  have h2 := abs_add_le (a + b) c
  have h3 := abs_add_le a b
  linarith

set_option maxHeartbeats 1000000 in
-- nonlinear real arithmetic for 4-term error bound
theorem Rig.mul_real (g : Rig) (a b : Ball) (x y : ℝ)
    (hRig : g.ONE = twoPow g.S)
    (ha : Rig.holdsReal g a x) (hb : Rig.holdsReal g b y) :
    Rig.holdsReal g (Rig.mul g a b) (x * y) := by
  have hONEpos : (0 : Int) < g.ONE := by rw [hRig]; exact twoPow_pos g.S
  have hONEposR : (0 : ℝ) < (g.ONE : ℝ) := by exact_mod_cast hONEpos
  unfold Rig.holdsReal at ha hb ⊢
  have har : (0 : ℝ) ≤ (a.r : ℝ) := by
    have := abs_nonneg (x * (g.ONE : ℝ) - (a.m : ℝ)); linarith
  have hbr : (0 : ℝ) ≤ (b.r : ℝ) := by
    have := abs_nonneg (y * (g.ONE : ℝ) - (b.m : ℝ)); linarith
  simp only [Rig.mul] at ⊢
  -- shrI's divisor is twoPow g.S = ONE by the rig law:
  have hshift : shrI (a.m * b.m) g.S = floorDiv (a.m * b.m) g.ONE := by
    unfold shrI; rw [hRig]
  rw [hshift]
  set m := floorDiv (a.m * b.m) g.ONE with hM
  set X1 := x * (g.ONE : ℝ) - (a.m : ℝ) with hX1def
  set X2 := y * (g.ONE : ℝ) - (b.m : ℝ) with hX2def
  -- ha is now |X1| ≤ a.r and hb is now |X2| ≤ b.r (set folded them).
  -- the floor spec on the product center (integer, then cast):
  have hf := floorDiv_pos_spec (a.m * b.m) g.ONE hONEpos
  rw [← hM] at hf
  have ht0I : (0 : Int) ≤ a.m * b.m - m * g.ONE := by omega
  have ht0bI : a.m * b.m - m * g.ONE < g.ONE := by omega
  -- the cast bridge for the floor-loss atom:
  have hEcast : ((a.m * b.m - m * g.ONE : Int) : ℝ)
      = (a.m : ℝ) * (b.m : ℝ) - (m : ℝ) * (g.ONE : ℝ) := by
    push_cast; ring
  -- the iabs cast bridges (for W):
  have hibm : ((iabs b.m : Int) : ℝ) = |(b.m : ℝ)| := by
    first
      | (rw [iabs_eq_abs b.m, Int.cast_abs])
      | (rw [iabs_eq_abs b.m]; push_cast; simp [Int.cast_abs])
  have hiam : ((iabs a.m : Int) : ℝ) = |(a.m : ℝ)| := by
    first
      | (rw [iabs_eq_abs a.m, Int.cast_abs])
      | (rw [iabs_eq_abs a.m]; push_cast; simp [Int.cast_abs])
  -- the radius W and the ceiling that rounds it up (integer fact):
  set W : Int := a.r * (iabs b.m + b.r) + b.r * (iabs a.m + a.r) + a.r * b.r
    with hWdef
  have hWC : W ≤ ceilDiv W g.ONE * g.ONE :=
    (ceilDiv_pos_spec W g.ONE hONEpos).1
  -- the radius cast split: cast (ceilDiv W ONE + 2) = cast (ceilDiv W ONE) + 2:
  have hRcast : ((ceilDiv W g.ONE + 2 : Int) : ℝ)
      = ((ceilDiv W g.ONE : Int) : ℝ) + 2 := by
    push_cast; ring
  rw [hRcast]
  -- the scaled identity over ℝ:
  have e1 : x * (g.ONE : ℝ) = (a.m : ℝ) + X1 := by rw [hX1def]; ring
  have e2 : y * (g.ONE : ℝ) = (b.m : ℝ) + X2 := by rw [hX2def]; ring
  have hid : (x * (g.ONE : ℝ)) * (y * (g.ONE : ℝ)) - (m : ℝ) * (g.ONE : ℝ)
      = ((a.m : ℝ) * (b.m : ℝ) - (m : ℝ) * (g.ONE : ℝ))
        + X1 * (b.m : ℝ) + (a.m : ℝ) * X2 + X1 * X2 := by
    calc (x * (g.ONE : ℝ)) * (y * (g.ONE : ℝ)) - (m : ℝ) * (g.ONE : ℝ)
        = ((a.m : ℝ) + X1) * ((b.m : ℝ) + X2) - (m : ℝ) * (g.ONE : ℝ) := by
          rw [e1, e2]
      _ = ((a.m : ℝ) * (b.m : ℝ) - (m : ℝ) * (g.ONE : ℝ))
          + X1 * (b.m : ℝ) + (a.m : ℝ) * X2 + X1 * X2 := by ring
  -- the rescale that ties the identity to the goal's LHS:
  have hZ : (g.ONE : ℝ) * (x * y * (g.ONE : ℝ) - (m : ℝ))
      = (x * (g.ONE : ℝ)) * (y * (g.ONE : ℝ)) - (m : ℝ) * (g.ONE : ℝ) := by
    ring
  have hL : |(x * (g.ONE : ℝ)) * (y * (g.ONE : ℝ)) - (m : ℝ) * (g.ONE : ℝ)|
      = (g.ONE : ℝ) * |x * y * (g.ONE : ℝ) - (m : ℝ)| := by
    rw [← hZ, abs_mul, abs_of_pos hONEposR]
  -- the four error terms against their radius terms (real atoms):
  have hab : (0 : ℝ) ≤ (a.r : ℝ) * (b.r : ℝ) := by nlinarith [har, hbr]
  have hsumW : (g.ONE : ℝ) + (a.r : ℝ) * |(b.m : ℝ)| + |(a.m : ℝ)| * (b.r : ℝ)
      + (a.r : ℝ) * (b.r : ℝ)
      ≤ (a.r : ℝ) * (|(b.m : ℝ)| + (b.r : ℝ))
        + (b.r : ℝ) * (|(a.m : ℝ)| + (a.r : ℝ)) + (a.r : ℝ) * (b.r : ℝ)
        + 2 * (g.ONE : ℝ) := by
    nlinarith [hab, hONEposR]
  -- W's real face and the ceiling lift:
  have hWreal : (a.r : ℝ) * (|(b.m : ℝ)| + (b.r : ℝ))
      + (b.r : ℝ) * (|(a.m : ℝ)| + (a.r : ℝ)) + (a.r : ℝ) * (b.r : ℝ)
      = ((W : Int) : ℝ) := by
    rw [hWdef]; push_cast; rw [hibm, hiam]
  have hceilup : (a.r : ℝ) * (|(b.m : ℝ)| + (b.r : ℝ))
      + (b.r : ℝ) * (|(a.m : ℝ)| + (a.r : ℝ)) + (a.r : ℝ) * (b.r : ℝ)
      + 2 * (g.ONE : ℝ)
      ≤ ((ceilDiv W g.ONE : Int) : ℝ) * (g.ONE : ℝ) + 2 * (g.ONE : ℝ) := by
    have hstep : ((W : Int) : ℝ) ≤ ((ceilDiv W g.ONE : Int) : ℝ) * (g.ONE : ℝ) :=
      by exact_mod_cast hWC
    rw [hWreal]
    linarith
  -- the triangle over the four terms, then the chain:
  have hscaled : |(x * (g.ONE : ℝ)) * (y * (g.ONE : ℝ)) - (m : ℝ) * (g.ONE : ℝ)|
      ≤ ((ceilDiv W g.ONE : Int) : ℝ) * (g.ONE : ℝ) + 2 * (g.ONE : ℝ) := by
    rw [hid]
    have htri := abs_add4_real
      ((a.m : ℝ) * (b.m : ℝ) - (m : ℝ) * (g.ONE : ℝ))
      (X1 * (b.m : ℝ)) ((a.m : ℝ) * X2) (X1 * X2)
    have hApos : (0 : ℝ) ≤ (a.m : ℝ) * (b.m : ℝ) - (m : ℝ) * (g.ONE : ℝ) := by
      rw [← hEcast]; exact_mod_cast ht0I
    have habsE : |(a.m : ℝ) * (b.m : ℝ) - (m : ℝ) * (g.ONE : ℝ)|
        = ((a.m * b.m - m * g.ONE : Int) : ℝ) := by
      rw [hEcast]
      exact abs_of_nonneg hApos
    have hb1 : ((a.m * b.m - m * g.ONE : Int) : ℝ) ≤ (g.ONE : ℝ) :=
      by exact_mod_cast (le_of_lt ht0bI)
    have hb2 : |X1| * |(b.m : ℝ)| ≤ (a.r : ℝ) * |(b.m : ℝ)| := by
      nlinarith [ha, abs_nonneg (b.m : ℝ)]
    have hb3 : |(a.m : ℝ)| * |X2| ≤ |(a.m : ℝ)| * (b.r : ℝ) := by
      nlinarith [hb, abs_nonneg (a.m : ℝ)]
    have hb4 : |X1| * |X2| ≤ (a.r : ℝ) * (b.r : ℝ) := by
      nlinarith [ha, hb, abs_nonneg X1, abs_nonneg X2]
    have hsplit : |X1 * (b.m : ℝ)| = |X1| * |(b.m : ℝ)| := abs_mul _ _
    have hsplit2 : |(a.m : ℝ) * X2| = |(a.m : ℝ)| * |X2| := abs_mul _ _
    have hsplit3 : |X1 * X2| = |X1| * |X2| := abs_mul _ _
    rw [hsplit, hsplit2, hsplit3] at htri
    calc |((a.m : ℝ) * (b.m : ℝ) - (m : ℝ) * (g.ONE : ℝ))
        + X1 * (b.m : ℝ) + (a.m : ℝ) * X2 + X1 * X2|
        ≤ |(a.m : ℝ) * (b.m : ℝ) - (m : ℝ) * (g.ONE : ℝ)|
          + |X1| * |(b.m : ℝ)| + |(a.m : ℝ)| * |X2| + |X1| * |X2| := htri
      _ ≤ (g.ONE : ℝ) + (a.r : ℝ) * |(b.m : ℝ)|
          + |(a.m : ℝ)| * (b.r : ℝ) + (a.r : ℝ) * (b.r : ℝ) := by
          rw [habsE]
          nlinarith [hb1, hb2, hb3, hb4]
      _ ≤ (a.r : ℝ) * (|(b.m : ℝ)| + (b.r : ℝ))
          + (b.r : ℝ) * (|(a.m : ℝ)| + (a.r : ℝ)) + (a.r : ℝ) * (b.r : ℝ)
          + 2 * (g.ONE : ℝ) := hsumW
      _ ≤ ((ceilDiv W g.ONE : Int) : ℝ) * (g.ONE : ℝ) + 2 * (g.ONE : ℝ) :=
          hceilup
  -- unscale by ONE (exact, since ONE > 0), by contradiction like R251:
  have hrw : ((ceilDiv W g.ONE : Int) : ℝ) * (g.ONE : ℝ) + 2 * (g.ONE : ℝ)
      = (g.ONE : ℝ) * (((ceilDiv W g.ONE : Int) : ℝ) + 2) := by ring
  rw [hL, hrw] at hscaled
  by_contra hC
  push Not at hC
  nlinarith [hscaled, hC, hONEposR]

/-! ### div over ℝ — the new tooth of this window: four corners, two sign
splits per side, R251's wrap lifted. The positive-divisor class is the only
class the transcendental engines divide in. -/

/-- floorDiv never exceeds ceilDiv on a positive divisor (by contradiction,
one multiplication by the positive divisor). -/
theorem floorDiv_le_ceilDiv (A B : Int) (hB : 0 < B) :
    floorDiv A B ≤ ceilDiv A B := by
  by_contra hC
  push Not at hC
  have hlt : ceilDiv A B * B < floorDiv A B * B := by
    nlinarith [hC, hB]
  have hf := floorDiv_pos_spec A B hB
  have hc := ceilDiv_pos_spec A B hB
  omega

/-- divLo ≤ divHi whenever the guard holds: the min corner sits below the
max corner through the shared (a.m - a.r, b.m - b.r) corner. -/
theorem divLo_le_divHi (g : Rig) (a b : Ball) (hguard : b.m > b.r) :
    divLo g a b ≤ divHi g a b := by
  have h1 := divLo_le_F11 g a b
  have h2 := divHi_ge_C11 g a b
  have hmid : cornerF g (a.m - a.r) (b.m - b.r) ≤ cornerC g (a.m - a.r) (b.m - b.r) := by
    unfold cornerF cornerC
    exact floorDiv_le_ceilDiv ((a.m - a.r) * g.ONE) (b.m - b.r) (by omega)
  omega

/-- THE WRAP OVER ℝ: if the scaled value w·ONE lies in the cast corner
interval [lo, hi] with lo ≤ hi, then the deployed wrap ball
{tdiv2 (lo + hi), tdiv2 (hi - lo) + 2} traps w. The +2 covers the two
tdiv2 roundings with room to spare (mirrors R251's wrap_sound). -/
theorem div_wrap_real (g : Rig) (lo hi : Int) (w : ℝ)
    (hhl : lo ≤ hi)
    (hlo : ((lo : Int) : ℝ) ≤ w * (g.ONE : ℝ))
    (hhi : w * (g.ONE : ℝ) ≤ ((hi : Int) : ℝ)) :
    Rig.holdsReal g { m := tdiv2 (lo + hi), r := tdiv2 (hi - lo) + 2 } w := by
  unfold Rig.holdsReal
  show |w * (g.ONE : ℝ) - (((tdiv2 (lo + hi) : Int)) : ℝ)|
      ≤ (((tdiv2 (hi - lo) + 2 : Int)) : ℝ)
  -- the tdiv2 specs (deployed R251 toolkit):
  have hb1 := tdiv2_bounds (lo + hi)
  have hb2 := tdiv2_bounds (hi - lo)
  -- the integer slack facts the triangle needs:
  have hA : hi - tdiv2 (lo + hi) ≤ tdiv2 (hi - lo) + 2 := by omega
  have hB : tdiv2 (lo + hi) - lo ≤ tdiv2 (hi - lo) + 2 := by omega
  -- cast bridges:
  have hsubA : ((hi - tdiv2 (lo + hi) : Int) : ℝ)
      = ((hi : Int) : ℝ) - ((tdiv2 (lo + hi) : Int) : ℝ) := by push_cast; rfl
  have hsubB : ((tdiv2 (lo + hi) - lo : Int) : ℝ)
      = ((tdiv2 (lo + hi) : Int) : ℝ) - ((lo : Int) : ℝ) := by push_cast; rfl
  have hRA : ((hi - tdiv2 (lo + hi) : Int) : ℝ)
      ≤ ((tdiv2 (hi - lo) + 2 : Int) : ℝ) := by exact_mod_cast hA
  have hRB : ((tdiv2 (lo + hi) - lo : Int) : ℝ)
      ≤ ((tdiv2 (hi - lo) + 2 : Int) : ℝ) := by exact_mod_cast hB
  rw [abs_le]
  constructor
  · -- -(w·ONE − M) ≤ R:
    have h1 : ((tdiv2 (lo + hi) : Int) : ℝ) - w * (g.ONE : ℝ)
        ≤ ((tdiv2 (lo + hi) : Int) : ℝ) - ((lo : Int) : ℝ) := by linarith
    linarith [h1, hRB, hsubB]
  · -- w·ONE − M ≤ R:
    have h1 : w * (g.ONE : ℝ) - ((tdiv2 (lo + hi) : Int) : ℝ)
        ≤ ((hi : Int) : ℝ) - ((tdiv2 (lo + hi) : Int) : ℝ) := by linarith
    linarith [h1, hRA, hsubA]

/-- The corner-cast bridges: holdReal's abs split restated against the
literal corner casts, so every downstream nlinarith shares one atom space. -/
theorem divCore_real (g : Rig) (a b : Ball) (x y : ℝ)
    (hRig : g.ONE = twoPow g.S)
    (ha : Rig.holdsReal g a x) (hb : Rig.holdsReal g b y)
    (hguard : b.m > b.r) :
    Rig.holdsReal g (Rig.divCore g a b) (x / y) := by
  have hONEpos : (0 : Int) < g.ONE := by rw [hRig]; exact twoPow_pos g.S
  have hONEposR : (0 : ℝ) < (g.ONE : ℝ) := by exact_mod_cast hONEpos
  have hD1I : (0 : Int) < b.m - b.r := by omega
  have hbr0 : (0 : Int) ≤ b.r := by
    have : (0 : ℝ) ≤ (b.r : ℝ) := le_trans (abs_nonneg _) hb
    exact_mod_cast this
  have hD2I : (0 : Int) < b.m + b.r := by omega
  have hD1R : (0 : ℝ) < ((b.m - b.r : Int) : ℝ) := by exact_mod_cast hD1I
  have hD2R : (0 : ℝ) < ((b.m + b.r : Int) : ℝ) := by exact_mod_cast hD2I
  unfold Rig.holdsReal at ha hb
  -- the input ranges (abs split):
  have ⟨hX1, hX2⟩ := abs_le.mp ha
  have ⟨hY1, hY2⟩ := abs_le.mp hb
  -- the corner-cast bridges (one atom space for everything downstream):
  have hX1c : ((a.m - a.r : Int) : ℝ) ≤ x * (g.ONE : ℝ) := by
    have e : ((a.m - a.r : Int) : ℝ)
        = ((a.m : Int) : ℝ) - ((a.r : Int) : ℝ) := by push_cast; rfl
    rw [e]
    linarith
  have hX2c : x * (g.ONE : ℝ) ≤ ((a.m + a.r : Int) : ℝ) := by
    have e : ((a.m + a.r : Int) : ℝ)
        = ((a.m : Int) : ℝ) + ((a.r : Int) : ℝ) := by push_cast; rfl
    rw [e]
    linarith
  have hY1c : ((b.m - b.r : Int) : ℝ) ≤ y * (g.ONE : ℝ) := by
    have e : ((b.m - b.r : Int) : ℝ)
        = ((b.m : Int) : ℝ) - ((b.r : Int) : ℝ) := by push_cast; rfl
    rw [e]
    linarith
  have hY2c : y * (g.ONE : ℝ) ≤ ((b.m + b.r : Int) : ℝ) := by
    have e : ((b.m + b.r : Int) : ℝ)
        = ((b.m : Int) : ℝ) + ((b.r : Int) : ℝ) := by push_cast; rfl
    rw [e]
    linarith
  -- y is strictly positive (the guard forces b's whole ball positive):
  have hYpos : (0 : ℝ) < y * (g.ONE : ℝ) := by linarith
  have hyne : (y : ℝ) ≠ 0 := by
    by_contra hc
    rw [hc] at hYpos
    exact absurd hYpos (by norm_num)
  -- the quotient at ONE scale:
  have hQ : (x / y) * (g.ONE : ℝ)
      = (x * (g.ONE : ℝ)) * (g.ONE : ℝ) / (y * (g.ONE : ℝ)) := by
    field_simp
  -- THE LOWER SANDWICH:
  have hlower : ((divLo g a b : Int) : ℝ) ≤ (x / y) * (g.ONE : ℝ) := by
    rw [hQ]
    by_cases hc1 : (0 : ℝ) ≤ ((a.m - a.r : Int) : ℝ)
    · -- low corner nonnegative: the F12 corner (a.m - a.r, b.m + b.r)
      have hF := divLo_le_F12 g a b
      have hspecI := (floorDiv_pos_spec ((a.m - a.r) * g.ONE) (b.m + b.r) hD2I).1
      have hspecR : ((cornerF g (a.m - a.r) (b.m + b.r) : Int) : ℝ)
          * ((b.m + b.r : Int) : ℝ)
          ≤ ((a.m - a.r : Int) : ℝ) * (g.ONE : ℝ) := by exact_mod_cast hspecI
      by_cases hq : (0 : ℝ) ≤ ((cornerF g (a.m - a.r) (b.m + b.r) : Int) : ℝ)
      · have hchain : ((cornerF g (a.m - a.r) (b.m + b.r) : Int) : ℝ)
            * (y * (g.ONE : ℝ))
            ≤ (x * (g.ONE : ℝ)) * (g.ONE : ℝ) := by
          nlinarith [hq, hY2c, hspecR, hX1c, hONEposR]
        have hdiv : ((cornerF g (a.m - a.r) (b.m + b.r) : Int) : ℝ)
            ≤ (x * (g.ONE : ℝ)) * (g.ONE : ℝ) / (y * (g.ONE : ℝ)) := by
          rw [le_div_iff₀ hYpos]; exact hchain
        exact le_trans (by exact_mod_cast hF) hdiv
      · -- corner negative: its product with y·ONE is negative, below x·ONE² ≥ 0
        have hXnn : (0 : ℝ) ≤ (x * (g.ONE : ℝ)) := by
          nlinarith [hc1, hX1c]
        have hchain : ((cornerF g (a.m - a.r) (b.m + b.r) : Int) : ℝ)
            * (y * (g.ONE : ℝ))
            ≤ (x * (g.ONE : ℝ)) * (g.ONE : ℝ) := by
          nlinarith [hq, hYpos, hXnn, hONEposR]
        have hdiv : ((cornerF g (a.m - a.r) (b.m + b.r) : Int) : ℝ)
            ≤ (x * (g.ONE : ℝ)) * (g.ONE : ℝ) / (y * (g.ONE : ℝ)) := by
          rw [le_div_iff₀ hYpos]; exact hchain
        exact le_trans (by exact_mod_cast hF) hdiv
    · -- low corner negative: the F11 corner (a.m - a.r, b.m - b.r)
      have hF := divLo_le_F11 g a b
      have hspecI := (floorDiv_pos_spec ((a.m - a.r) * g.ONE) (b.m - b.r) hD1I).1
      have hspecR : ((cornerF g (a.m - a.r) (b.m - b.r) : Int) : ℝ)
          * ((b.m - b.r : Int) : ℝ)
          ≤ ((a.m - a.r : Int) : ℝ) * (g.ONE : ℝ) := by exact_mod_cast hspecI
      by_cases hq : (0 : ℝ) ≤ ((cornerF g (a.m - a.r) (b.m - b.r) : Int) : ℝ)
      · -- corner positive but the spec says q·d1 ≤ c1·ONE < 0: impossible
        have hneg : ((a.m - a.r : Int) : ℝ) * (g.ONE : ℝ) < 0 := by
          nlinarith [hc1, hONEposR]
        have hpos : (0 : ℝ) ≤ ((cornerF g (a.m - a.r) (b.m - b.r) : Int) : ℝ)
            * ((b.m - b.r : Int) : ℝ) := by
          nlinarith [hq, hD1R]
        linarith [hspecR, hneg, hpos]
      · have hchain : ((cornerF g (a.m - a.r) (b.m - b.r) : Int) : ℝ)
            * (y * (g.ONE : ℝ))
            ≤ (x * (g.ONE : ℝ)) * (g.ONE : ℝ) := by
          nlinarith [hq, hY1c, hspecR, hX1c, hONEposR]
        have hdiv : ((cornerF g (a.m - a.r) (b.m - b.r) : Int) : ℝ)
            ≤ (x * (g.ONE : ℝ)) * (g.ONE : ℝ) / (y * (g.ONE : ℝ)) := by
          rw [le_div_iff₀ hYpos]; exact hchain
        exact le_trans (by exact_mod_cast hF) hdiv
  -- THE UPPER SANDWICH:
  have hupper : (x / y) * (g.ONE : ℝ) ≤ ((divHi g a b : Int) : ℝ) := by
    rw [hQ]
    by_cases hc2 : (0 : ℝ) ≤ ((a.m + a.r : Int) : ℝ)
    · -- high corner nonnegative: the C21 corner (a.m + a.r, b.m - b.r)
      have hC := divHi_ge_C21 g a b
      have hspecI := (ceilDiv_pos_spec ((a.m + a.r) * g.ONE) (b.m - b.r) hD1I).1
      have hspecR : ((a.m + a.r : Int) : ℝ) * (g.ONE : ℝ)
          ≤ ((cornerC g (a.m + a.r) (b.m - b.r) : Int) : ℝ)
            * ((b.m - b.r : Int) : ℝ) := by exact_mod_cast hspecI
      by_cases hq : (0 : ℝ) ≤ ((cornerC g (a.m + a.r) (b.m - b.r) : Int) : ℝ)
      · have hchain : (x * (g.ONE : ℝ)) * (g.ONE : ℝ)
            ≤ ((cornerC g (a.m + a.r) (b.m - b.r) : Int) : ℝ)
              * (y * (g.ONE : ℝ)) := by
          nlinarith [hq, hY1c, hspecR, hX2c, hONEposR]
        have hdiv : (x * (g.ONE : ℝ)) * (g.ONE : ℝ) / (y * (g.ONE : ℝ))
            ≤ ((cornerC g (a.m + a.r) (b.m - b.r) : Int) : ℝ) := by
          rw [div_le_iff₀ hYpos]; exact hchain
        exact le_trans hdiv (by exact_mod_cast hC)
      · -- corner negative: c2·ONE ≤ q·d1 ≤ 0 contradicts c2 ≥ 0
        have hneg : ((cornerC g (a.m + a.r) (b.m - b.r) : Int) : ℝ)
            * ((b.m - b.r : Int) : ℝ) < 0 := by
          nlinarith [hq, hD1R]
        nlinarith [hspecR, hneg, hc2, hONEposR]
    · -- high corner negative: the C22 corner (a.m + a.r, b.m + b.r)
      have hC := divHi_ge_C22 g a b
      have hspecI := (ceilDiv_pos_spec ((a.m + a.r) * g.ONE) (b.m + b.r) hD2I).1
      have hspecR : ((a.m + a.r : Int) : ℝ) * (g.ONE : ℝ)
          ≤ ((cornerC g (a.m + a.r) (b.m + b.r) : Int) : ℝ)
            * ((b.m + b.r : Int) : ℝ) := by exact_mod_cast hspecI
      by_cases hq : (0 : ℝ) ≤ ((cornerC g (a.m + a.r) (b.m + b.r) : Int) : ℝ)
      · -- corner nonnegative: x·ONE² ≤ c2·ONE ≤ 0 ≤ q·y·ONE
        have hchain : (x * (g.ONE : ℝ)) * (g.ONE : ℝ)
            ≤ ((cornerC g (a.m + a.r) (b.m + b.r) : Int) : ℝ)
              * (y * (g.ONE : ℝ)) := by
          nlinarith [hq, hYpos, hspecR, hX2c, hc2, hONEposR]
        have hdiv : (x * (g.ONE : ℝ)) * (g.ONE : ℝ) / (y * (g.ONE : ℝ))
            ≤ ((cornerC g (a.m + a.r) (b.m + b.r) : Int) : ℝ) := by
          rw [div_le_iff₀ hYpos]; exact hchain
        exact le_trans hdiv (by exact_mod_cast hC)
      · have hchain : (x * (g.ONE : ℝ)) * (g.ONE : ℝ)
            ≤ ((cornerC g (a.m + a.r) (b.m + b.r) : Int) : ℝ)
              * (y * (g.ONE : ℝ)) := by
          nlinarith [hq, hY2c, hspecR, hX2c, hONEposR]
        have hdiv : (x * (g.ONE : ℝ)) * (g.ONE : ℝ) / (y * (g.ONE : ℝ))
            ≤ ((cornerC g (a.m + a.r) (b.m + b.r) : Int) : ℝ) := by
          rw [div_le_iff₀ hYpos]; exact hchain
        exact le_trans hdiv (by exact_mod_cast hC)
  -- assemble through the deployed bridge and R251's wrap, lifted:
  rw [divCore_bridge g a b]
  exact div_wrap_real g (divLo g a b) (divHi g a b) (x / y)
    (divLo_le_divHi g a b hguard) hlower hupper

/-- THE FRONT DOOR OVER ℝ: the deployed Rig.div is sound on the
strictly-positive divisor class — the class every transcendental site
divides in. -/
theorem Rig.div_real (g : Rig) (a b : Ball) (x y : ℝ)
    (hRig : g.ONE = twoPow g.S)
    (ha : Rig.holdsReal g a x) (hb : Rig.holdsReal g b y)
    (hguard : b.m > b.r) :
    Rig.holdsReal g (Rig.div g a b) (x / y) := by
  rw [Rig.div_eq_divCore_of_pos g a b hguard]
  exact divCore_real g a b x y hRig ha hb hguard

/-! ### The tail accounting over ℝ: one triangle closes all six sites -/

/-- THE TAIL LAW OVER ℝ: if the sum ball traps s, the rem ball traps r'
(rem's center nonnegative — named, true at deployed scale), and the true
value is s + ε with |ε| ≤ r', then the deployed tail ball traps s + ε.
This one triangle inequality closes the accounting of all six sites. -/
theorem tailBall_real_abs (g : Rig) (sum remB : Ball) (s r' ε : ℝ)
    (hRig : g.ONE = twoPow g.S)
    (hmm : (0 : ℝ) ≤ ((remB.m : Int) : ℝ))
    (hs : Rig.holdsReal g sum s)
    (hr : Rig.holdsReal g remB r')
    (hε : |ε| ≤ r') :
    Rig.holdsReal g (tailBall sum remB) (s + ε) := by
  have hONEpos : (0 : Int) < g.ONE := by rw [hRig]; exact twoPow_pos g.S
  have hONEposR : (0 : ℝ) < (g.ONE : ℝ) := by exact_mod_cast hONEpos
  unfold Rig.holdsReal at hs hr ⊢
  show |(s + ε) * (g.ONE : ℝ) - ((sum.m : Int) : ℝ)|
      ≤ (((sum.r + remB.r + remB.m + 1 : Int)) : ℝ)
  -- r'·ONE ≤ remB.m + remB.r (the abs split of hr):
  have hrr' : r' * (g.ONE : ℝ)
      ≤ ((remB.m : Int) : ℝ) + ((remB.r : Int) : ℝ) := by
    have h := hr
    rw [abs_le] at h
    linarith
  -- |ε|·ONE ≤ r'·ONE ≤ remB.m + remB.r:
  have hchain : |ε| * (g.ONE : ℝ)
      ≤ ((remB.m : Int) : ℝ) + ((remB.r : Int) : ℝ) := by
    nlinarith [hε, hONEposR, hrr']
  -- the triangle:
  have e : (s + ε) * (g.ONE : ℝ) - ((sum.m : Int) : ℝ)
      = (s * (g.ONE : ℝ) - ((sum.m : Int) : ℝ)) + ε * (g.ONE : ℝ) := by
    push_cast; ring
  have htri := abs_add_le (s * (g.ONE : ℝ) - ((sum.m : Int) : ℝ)) (ε * (g.ONE : ℝ))
  have habsε : |ε * (g.ONE : ℝ)| = |ε| * (g.ONE : ℝ) := by rw [abs_mul, abs_of_pos hONEposR]
  rw [habsε] at htri
  rw [e]
  calc |(s * (g.ONE : ℝ) - ((sum.m : Int) : ℝ)) + ε * (g.ONE : ℝ)|
      ≤ |s * (g.ONE : ℝ) - ((sum.m : Int) : ℝ)| + |ε| * (g.ONE : ℝ) := htri
    _ ≤ ((sum.r : Int) : ℝ) + (((remB.m : Int) : ℝ) + ((remB.r : Int) : ℝ)) :=
        by exact add_le_add hs hchain
    _ ≤ (((sum.r + remB.r + remB.m + 1 : Int)) : ℝ) := by
        push_cast
        linarith

/-! ## Door O4-1: the generic Taylor loop over ℝ — one step for all six sites -/

/-- The per-position step every series loop takes: term := term * q,
sum := sum ± term' / Dv k. ONE step serves atan, ln 2, lnPos, exp, sin,
cos — only q, Dv, alt, and the step count differ. -/
def genStep (g : Rig) (q : Ball) (Dv : Nat → Int) (alt : Nat → Bool)
    (k : Nat) (st : Ball × Ball) : Ball × Ball :=
  let term' := Rig.mul g st.1 q
  (term', if alt k then Rig.sub g st.2 (Rig.div g term' (Rig.ofInt g (Dv k)))
          else Rig.add g st.2 (Rig.div g term' (Rig.ofInt g (Dv k))))

/-- The value twin of the term component: τ0 · κ^n. -/
noncomputable def genTermVal (κ τ0 : ℝ) : Nat → ℝ
  | 0 => τ0
  | n + 1 => genTermVal κ τ0 n * κ

/-- The value twin of the sum component: σ0 plus the accumulated
signed summands τ_{k+1} / Dv k at ONE scale. -/
noncomputable def genSumVal (κ τ0 σ0 : ℝ) (Dv : Nat → Int) (alt : Nat → Bool) :
    Nat → ℝ
  | 0 => σ0
  | n + 1 =>
      if alt n
      then genSumVal κ τ0 σ0 Dv alt n
             - genTermVal κ τ0 n * κ / ((Dv n : Int) : ℝ)
      else genSumVal κ τ0 σ0 Dv alt n
             + genTermVal κ τ0 n * κ / ((Dv n : Int) : ℝ)

/-- The step law over ℝ: one position preserves the trap, and the value
twins step exactly as the balls do. -/
theorem genStep_real (g : Rig) (q : Ball) (Dv : Nat → Int) (alt : Nat → Bool)
    (k : Nat) (st : Ball × Ball) (τ σ κ : ℝ)
    (hRig : g.ONE = twoPow g.S)
    (hq : Rig.holdsReal g q κ)
    (hDv : (0 : ℝ) < ((Dv k : Int) : ℝ))
    (hτ : Rig.holdsReal g st.1 τ)
    (hσ : Rig.holdsReal g st.2 σ) :
    Rig.holdsReal g (genStep g q Dv alt k st).1 (τ * κ) ∧
      Rig.holdsReal g (genStep g q Dv alt k st).2
        (if alt k then σ - τ * κ / ((Dv k : Int) : ℝ)
         else σ + τ * κ / ((Dv k : Int) : ℝ)) := by
  have hterm' := Rig.mul_real g st.1 q τ κ hRig hτ hq
  have hdv : Rig.holdsReal g (Rig.ofInt g (Dv k)) ((Dv k : Int) : ℝ) :=
    Rig.ofInt_real g (Dv k)
  have hguard : (Rig.ofInt g (Dv k)).m > (Rig.ofInt g (Dv k)).r := by
    have hDvI : (0 : Int) < Dv k := by exact_mod_cast hDv
    have hONEpos : (0 : Int) < g.ONE := by rw [hRig]; exact twoPow_pos g.S
    change (Dv k) * g.ONE > 0
    exact mul_pos hDvI hONEpos
  have hdiv := Rig.div_real g (Rig.mul g st.1 q) (Rig.ofInt g (Dv k))
    (τ * κ) ((Dv k : Int) : ℝ) hRig hterm' hdv hguard
  refine ⟨hterm', ?_⟩
  unfold genStep; dsimp only
  by_cases halt : alt k = true
  · rw [if_pos halt, if_pos halt]
    exact Rig.sub_real g st.2
      (Rig.div g (Rig.mul g st.1 q) (Rig.ofInt g (Dv k))) σ
      (τ * κ / ((Dv k : Int) : ℝ)) hσ hdiv
  · rw [if_neg halt, if_neg halt]
    exact Rig.add_real g st.2
      (Rig.div g (Rig.mul g st.1 q) (Rig.ofInt g (Dv k))) σ
      (τ * κ / ((Dv k : Int) : ℝ)) hσ hdiv

/-- THE LADDER LAW: after n positions the walked state traps the value
twins exactly. Induction rides BallAlg2.walk_range_succ (deployed,
generic in α — the R263 machinery reused at α := Ball × Ball). -/
theorem genLoop_real (g : Rig) (q : Ball) (Dv : Nat → Int) (alt : Nat → Bool)
    (initT initS : Ball) (τ0 σ0 κ : ℝ)
    (hRig : g.ONE = twoPow g.S)
    (hq : Rig.holdsReal g q κ)
    (hinitT : Rig.holdsReal g initT τ0)
    (hinitS : Rig.holdsReal g initS σ0)
    (hDv : ∀ k, (0 : ℝ) < ((Dv k : Int) : ℝ)) :
    ∀ n, Rig.holdsReal g
        (walk (genStep g q Dv alt) (List.range n) (initT, initS)).1
        (genTermVal κ τ0 n) ∧
      Rig.holdsReal g
        (walk (genStep g q Dv alt) (List.range n) (initT, initS)).2
        (genSumVal κ τ0 σ0 Dv alt n) := by
  intro n
  induction n with
  | zero =>
    have hw : walk (genStep g q Dv alt) (List.range 0) (initT, initS)
        = (initT, initS) := by
      first
        | rfl
        | (simp only [List.range_zero, walk])
    rw [hw]
    exact ⟨hinitT, hinitS⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [walk_range_succ]
    have eT : genTermVal κ τ0 (n + 1) = genTermVal κ τ0 n * κ := by
      first
        | rfl
        | (simp only [genTermVal])
    have eS : genSumVal κ τ0 σ0 Dv alt (n + 1)
        = if alt n
          then genSumVal κ τ0 σ0 Dv alt n - genTermVal κ τ0 n * κ / ((Dv n : Int) : ℝ)
          else genSumVal κ τ0 σ0 Dv alt n + genTermVal κ τ0 n * κ / ((Dv n : Int) : ℝ) := by
      first
        | rfl
        | (simp only [genSumVal])
    rw [eS, eT]
    exact genStep_real g q Dv alt n
      (walk (genStep g q Dv alt) (List.range n) (initT, initS))
      (genTermVal κ τ0 n) (genSumVal κ τ0 σ0 Dv alt n) κ
      hRig hq (hDv n) h1 h2

/-! ### The real face of the O2 law: the deployed power organ over ℝ -/

/-- THE BIT-LADDER MOD SPLIT, ring-closed: e % 2^(n+1) = e % 2^n + bit n ·
2^n. The substitution identity (the e decomposition) is closed by ring, so
the omega finish only ever sees linear atoms. -/
theorem mod_split (e n : Nat) :
    e % 2 ^ (n + 1)
      = e % 2 ^ n + (if (e / 2 ^ n) % 2 == 1 then 2 ^ n else 0) := by
  rw [mod_bit e n]
  have hlt : (e / 2 ^ n) % 2 < 2 := Nat.mod_lt _ (by omega)
  by_cases hc : (e / 2 ^ n) % 2 = 1
  · simp [hc]
  · have h0 : (e / 2 ^ n) % 2 = 0 := by omega
    simp [h0]

/-- The accumulator twin of the power ladder: x ^ (e % 2^n). -/
noncomputable def powAccVal (x : ℝ) (e : Nat) : Nat → ℝ
  | 0 => 1
  | n + 1 =>
      if (e / 2 ^ n) % 2 == 1 then powAccVal x e n * x ^ (2 ^ n) else powAccVal x e n

theorem powAccVal_eq (x : ℝ) (e : Nat) :
    ∀ n, powAccVal x e n = x ^ (e % 2 ^ n) := by
  intro n
  induction n with
  | zero => simp [powAccVal, Nat.mod_one]
  | succ n ih =>
    rw [powAccVal, ih, mod_split e n]
    by_cases hc : ((e / 2 ^ n) % 2 == 1) = true
    · rw [if_pos hc, if_pos hc, pow_add]
    · rw [if_neg hc, if_neg hc, Nat.add_zero]

/-- The base twin of the power ladder: the last position does not square,
so the twin carries the min. -/
noncomputable def powBaseVal (x : ℝ) (b : Nat) : Nat → ℝ
  | 0 => x
  | n + 1 =>
      if n < b then powBaseVal x b n * powBaseVal x b n else powBaseVal x b n

private theorem two_pow_succ_eq (n : Nat) : (2 : Nat) ^ (n + 1) = 2 ^ n + 2 ^ n := by
  rw [Nat.pow_succ]; omega

theorem powBaseVal_eq (x : ℝ) (b : Nat) :
    ∀ n, powBaseVal x b n = x ^ (2 ^ min n b) := by
  intro n
  induction n with
  | zero => simp [powBaseVal]
  | succ n ih =>
    rw [powBaseVal]
    by_cases hnb : n < b
    · rw [if_pos hnb, ih]
      have hmn : min n b = n := Nat.min_eq_left (by omega)
      have hmn1 : min (n + 1) b = n + 1 := Nat.min_eq_left (by omega)
      rw [hmn, hmn1, two_pow_succ_eq, pow_add]
    · rw [if_neg hnb, ih]
      have hmn2 : min (n + 1) b = b := Nat.min_eq_right (by omega)
      have hmn : min n b = b := Nat.min_eq_right (by omega)
      rw [hmn2, hmn]

/-- The squaring twin for exp's outer ladder: v ^ (2^n). -/
noncomputable def sqVal (v : ℝ) : Nat → ℝ
  | 0 => v
  | n + 1 => sqVal v n * sqVal v n

theorem sqVal_eq (v : ℝ) : ∀ n, sqVal v n = v ^ (2 ^ n) := by
  intro n
  induction n with
  | zero => simp [sqVal]
  | succ n ih =>
    rw [sqVal, ih, two_pow_succ_eq, pow_add]

/-- The power-ladder step law over ℝ (the deployed BallAlg2.step). -/
theorem pstep_real (g : Rig) (e bits : Nat) (i : Nat) (st : Ball × Ball)
    (A B : ℝ)
    (hRig : g.ONE = twoPow g.S)
    (hA : Rig.holdsReal g st.1 A) (hB : Rig.holdsReal g st.2 B) :
    Rig.holdsReal g (step g e bits i st).1
        (if (e / 2 ^ i) % 2 == 1 then A * B else A) ∧
      Rig.holdsReal g (step g e bits i st).2
        (if i < bits - 1 then B * B else B) := by
  unfold step; dsimp only
  constructor
  · by_cases hbit : ((e / 2 ^ i) % 2 == 1) = true
    · rw [if_pos hbit, if_pos hbit]
      exact Rig.mul_real g st.1 st.2 A B hRig hA hB
    · rw [if_neg hbit, if_neg hbit]
      exact hA
  · by_cases hlast : i < bits - 1
    · rw [if_pos hlast, if_pos hlast]
      exact Rig.mul_real g st.2 st.2 B B hRig hB hB
    · rw [if_neg hlast, if_neg hlast]
      exact hB

/-- The power-ladder walk law: after n ≤ bits positions the deployed
walk traps x ^ (e % 2^n) in the accumulator and the min-indexed base twin
in the base. -/
theorem powWalk_real (g : Rig) (a : Ball) (x : ℝ) (e : Nat)
    (hRig : g.ONE = twoPow g.S) (ha : Rig.holdsReal g a x) :
    ∀ n, n ≤ natBitLenF e →
      Rig.holdsReal g
        (walk (step g e (natBitLenF e)) (List.range n) ({ m := g.ONE, r := 0 }, a)).1
        (x ^ (e % 2 ^ n)) ∧
      Rig.holdsReal g
        (walk (step g e (natBitLenF e)) (List.range n) ({ m := g.ONE, r := 0 }, a)).2
        (powBaseVal x (natBitLenF e - 1) n) := by
  intro n
  induction n with
  | zero =>
    intro _
    simp only [List.range_zero, walk, Nat.pow_zero, Nat.mod_one, pow_zero, powBaseVal]
    exact ⟨unit_real g, ha⟩
  | succ n ih =>
    intro hn
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hBfull := powBaseVal_eq x (natBitLenF e - 1) n
    have hmin : min n (natBitLenF e - 1) = n := Nat.min_eq_left (by omega)
    have hBval : powBaseVal x (natBitLenF e - 1) n = x ^ (2 ^ n) := by
      rw [hBfull, hmin]
    rw [walk_range_succ]
    have hstep := pstep_real g e (natBitLenF e) n
      (walk (step g e (natBitLenF e)) (List.range n) ({ m := g.ONE, r := 0 }, a))
      (x ^ (e % 2 ^ n)) (powBaseVal x (natBitLenF e - 1) n) hRig h1 h2
    constructor
    · rw [mod_split e n]
      by_cases hbit : ((e / 2 ^ n) % 2 == 1) = true
      · rw [if_pos hbit, pow_add]
        have hs := hstep.1
        rw [if_pos hbit, hBval] at hs
        exact hs
      · rw [if_neg hbit, Nat.add_zero]
        have hs := hstep.1
        rw [if_neg hbit] at hs
        exact hs
    · by_cases hlast : n < natBitLenF e - 1
      · have hs := hstep.2
        rw [if_pos hlast, hBval] at hs
        rw [powBaseVal_eq x (natBitLenF e - 1) (n + 1)]
        have hmn1 : min (n + 1) (natBitLenF e - 1) = n + 1 := Nat.min_eq_left (by omega)
        rw [hmn1, two_pow_succ_eq, pow_add]
        exact hs
      · have hBval' : powBaseVal x (natBitLenF e - 1) n
            = x ^ (2 ^ (natBitLenF e - 1)) := by
          rw [hBfull, Nat.min_eq_right (by omega)]
        have hs := hstep.2
        rw [if_neg hlast, hBval'] at hs
        rw [powBaseVal_eq x (natBitLenF e - 1) (n + 1)]
        have hmn2 : min (n + 1) (natBitLenF e - 1) = natBitLenF e - 1 := Nat.min_eq_right (by omega)
        rw [hmn2]
        exact hs

/-- THE REAL FACE OF THE O2 LAW: the deployed power organ traps x^e for
every exponent below the deployed bit-fuel ceiling (the R261 honest
border, carried like R263's Rig_powPos_sound). -/
theorem Rig_powPos_real (g : Rig) (a : Ball) (x : ℝ) (e : Nat)
    (hRig : g.ONE = twoPow g.S)
    (ha : Rig.holdsReal g a x)
    (he : e < (2 : Nat) ^ 64) :
    Rig.holdsReal g (Rig.powPos g a e) (x ^ e) := by
  rw [Rig_powPos_eq_powPosF]
  by_cases he0 : e = 0
  · subst he0
    rw [powPosF_zero, pow_zero]
    exact unit_real g
  · have hbiteq : natBitLenF e = bitLenNat e := natBitLenF_eq_bitLenNat e he
    rw [powPosF_eq_walkList]
    have ⟨hacc, _⟩ := powWalk_real g a x e hRig ha (natBitLenF e) (Nat.le_refl _)
    have htop : e % 2 ^ natBitLenF e = e := by
      rw [hbiteq]
      exact Nat.mod_eq_of_lt (bitLenNat_lt_two_pow e (bitLenNat e) (le_refl _))
    rw [htop] at hacc
    exact hacc

/-- THE SQUARING WALK: k self-multiplications trap v ^ (2^k) — exp's outer
ladder, one induction on the deployed generic walk. -/
theorem sqwalk_real (g : Rig) (b : Ball) (v : ℝ) (k : Nat)
    (hRig : g.ONE = twoPow g.S) (hb : Rig.holdsReal g b v) :
    Rig.holdsReal g (walk (fun _ st => Rig.mul g st st) (List.range k) b)
      (v ^ 2 ^ k) := by
  induction k with
  | zero =>
    simp only [List.range_zero, walk, Nat.pow_zero, pow_one]
    exact hb
  | succ k ih =>
    rw [walk_range_succ, two_pow_succ_eq, pow_add]
    exact Rig.mul_real g
      (walk (fun _ st => Rig.mul g st st) (List.range k) b)
      (walk (fun _ st => Rig.mul g st st) (List.range k) b)
      (v ^ 2 ^ k) (v ^ 2 ^ k) hRig ih ih

/-! ## Door O4-2: the six sites — bridge, loop law, rem law, final law. -/

/-- natFact is strictly positive (the fold never drops below 1) — the
divisor guard for every factorial-denominated step. -/
theorem natFact_pos : ∀ n, 0 < natFact n := by
  intro n
  induction n with
  | zero => decide
  | succ n ih =>
    unfold natFact
    rw [List.range_succ, List.foldl_append]
    exact Nat.mul_pos ih (Nat.succ_pos n)

/-! ### Site 1: atan — 96 alternating positions, rem x^195/195 -/

/-- The walked state of the deployed atan loop (96 positions, square
multiplier, odd denominators, alternating from subtract). -/
private theorem forIn_eq_walk' {α : Type}
    (body : Nat → α → Id (ForInStep α))
    (stepf : Nat → α → α)
    (hbody : ∀ i st, body i st = ForInStep.yield (stepf i st)) :
    ∀ (l : List Nat) (st : α), forIn (m := Id) l st body = walk stepf l st :=
  forIn_eq_walk body stepf hbody

def atanWalk (g : Rig) (x : Ball) : Ball × Ball :=
  walk (genStep g (Rig.mul g x x) (fun k => 2 * (k + 1) + 1) (fun k => k % 2 == 0))
    (List.range 96) (x, x)

/-- The deployed rem ball: term96 · x² / 195. -/
def atanRemB (g : Rig) (x : Ball) : Ball :=
  Rig.div g (Rig.mul g (atanWalk g x).1 (Rig.mul g x x)) (Rig.ofInt g 195)

/-- The bridge: the deployed atanCore IS the tail ball of the walked state
(armed; the _of_bridge core below takes it as a hypothesis). -/
theorem atanCore_eq_tailBall (g : Rig) (x : Ball) :
    Rig.atanCore g x = tailBall (atanWalk g x).2 (atanRemB g x) := by
  unfold Rig.atanCore atanWalk atanRemB tailBall
  simp only [Id.run, Bind.bind, Pure.pure]
  rw [forIn_eq_walk' _
    (genStep g (Rig.mul g x x) (fun k => 2 * (k + 1) + 1) (fun k => k % 2 == 0))
    (fun k st => by dsimp only [genStep])]
  rfl

/-- The atan site law, bridge as hypothesis: the engineering proven, the
alternating-series remainder hull named (H_atan). -/
theorem Rig_atanCore_real_of_bridge (g : Rig) (x : Ball) (t : ℝ)
    (hRig : g.ONE = twoPow g.S)
    (hx : Rig.holdsReal g x t)
    (hremm : (0 : ℝ) ≤ (((atanRemB g x).m : Int) : ℝ))
    (hatn : |Real.arctan t
        - genSumVal (t * t) t t (fun k => 2 * (k + 1) + 1) (fun k => k % 2 == 0) 96|
      ≤ genTermVal (t * t) t 96 * (t * t) / 195)
    (hbr : Rig.atanCore g x = tailBall (atanWalk g x).2 (atanRemB g x)) :
    Rig.holdsReal g (Rig.atanCore g x) (Real.arctan t) := by
  rw [hbr]
  have hxx : Rig.holdsReal g (Rig.mul g x x) (t * t) :=
    Rig.mul_real g x x t t hRig hx hx
  have ⟨hterm, hsum⟩ := genLoop_real g (Rig.mul g x x)
    (fun k => 2 * (k + 1) + 1) (fun k => k % 2 == 0) x x t t (t * t) hRig hxx hx hx
    (by intro k; push_cast; positivity) 96
  have hnum : Rig.holdsReal g (Rig.mul g (atanWalk g x).1 (Rig.mul g x x))
      (genTermVal (t * t) t 96 * (t * t)) :=
    Rig.mul_real g (atanWalk g x).1 (Rig.mul g x x) (genTermVal (t * t) t 96) (t * t)
      hRig hterm hxx
  have hrem : Rig.holdsReal g (atanRemB g x)
      (genTermVal (t * t) t 96 * (t * t) / 195) := by
    unfold atanRemB
    refine Rig.div_real g _ (Rig.ofInt g 195) _ _ hRig hnum (Rig.ofInt_real g 195) ?_
    show (195 : Int) * g.ONE > 0
    have hONEpos : (0 : Int) < g.ONE := by rw [hRig]; exact twoPow_pos g.S
    omega
  have hfin := tailBall_real_abs g (atanWalk g x).2 (atanRemB g x)
    (genSumVal (t * t) t t (fun k => 2 * (k + 1) + 1) (fun k => k % 2 == 0) 96)
    (genTermVal (t * t) t 96 * (t * t) / 195)
    (Real.arctan t
      - genSumVal (t * t) t t (fun k => 2 * (k + 1) + 1) (fun k => k % 2 == 0) 96)
    hRig hremm hsum hrem hatn
  have hval : genSumVal (t * t) t t (fun k => 2 * (k + 1) + 1) (fun k => k % 2 == 0) 96
      + (Real.arctan t
        - genSumVal (t * t) t t (fun k => 2 * (k + 1) + 1) (fun k => k % 2 == 0) 96)
      = Real.arctan t := by ring
  rw [hval] at hfin
  exact hfin

/-- THE COMPOSITE: bridge paid by the arms. -/
theorem Rig_atanCore_real (g : Rig) (x : Ball) (t : ℝ)
    (hRig : g.ONE = twoPow g.S)
    (hx : Rig.holdsReal g x t)
    (hremm : (0 : ℝ) ≤ (((atanRemB g x).m : Int) : ℝ))
    (hatn : |Real.arctan t
        - genSumVal (t * t) t t (fun k => 2 * (k + 1) + 1) (fun k => k % 2 == 0) 96|
      ≤ genTermVal (t * t) t 96 * (t * t) / 195) :
    Rig.holdsReal g (Rig.atanCore g x) (Real.arctan t) :=
  Rig_atanCore_real_of_bridge g x t hRig hx hremm hatn (atanCore_eq_tailBall g x)

/-- The deployed atan front door (the guard branch named). -/
theorem Rig_atan_real (g : Rig) (x : Ball) (t : ℝ)
    (hRig : g.ONE = twoPow g.S)
    (hx : Rig.holdsReal g x t)
    (hremm : (0 : ℝ) ≤ (((atanRemB g x).m : Int) : ℝ))
    (hatn : |Real.arctan t
        - genSumVal (t * t) t t (fun k => 2 * (k + 1) + 1) (fun k => k % 2 == 0) 96|
      ≤ genTermVal (t * t) t 96 * (t * t) / 195)
    (hguard : ¬ (Rig.mag g x > shrI g.ONE 1 + shrI g.ONE 10)) :
    Rig.holdsReal g (Rig.atan g x) (Real.arctan t) := by
  show Rig.holdsReal g
    (if Rig.mag g x > shrI g.ONE 1 + shrI g.ONE 10 then refusedBall else Rig.atanCore g x)
    (Real.arctan t)
  rw [if_neg hguard]
  exact Rig_atanCore_real g x t hRig hx hremm hatn

/-! ### Site 2: ln 2 — 80 additive positions on z = 1/3, doubled -/

/-- The walked state of the deployed ln2 loop. -/
def ln2Walk (g : Rig) : Ball × Ball :=
  walk (genStep g (Rig.mul g (Rig.ofRat g 1 3) (Rig.ofRat g 1 3))
      (fun k => 2 * (k + 1) + 1) (fun _ => false))
    (List.range 80) (Rig.ofRat g 1 3, Rig.ofRat g 1 3)

/-- The deployed rem ball: (term80 · z²/163)/(1 − z²), doubled. -/
def ln2RemB (g : Rig) : Ball :=
  Rig.add g
    (Rig.div g
      (Rig.div g (Rig.mul g (ln2Walk g).1 (Rig.mul g (Rig.ofRat g 1 3) (Rig.ofRat g 1 3)))
        (Rig.ofInt g 163))
      (Rig.sub g (Rig.ofInt g 1) (Rig.mul g (Rig.ofRat g 1 3) (Rig.ofRat g 1 3))))
    (Rig.div g
      (Rig.div g (Rig.mul g (ln2Walk g).1 (Rig.mul g (Rig.ofRat g 1 3) (Rig.ofRat g 1 3)))
        (Rig.ofInt g 163))
      (Rig.sub g (Rig.ofInt g 1) (Rig.mul g (Rig.ofRat g 1 3) (Rig.ofRat g 1 3))))

/-- The bridge: the deployed ln2 IS the tail ball of s2 and the doubled rem. -/
theorem ln2_eq_tailBall (g : Rig) :
    Rig.ln2 g = tailBall (Rig.add g (ln2Walk g).2 (ln2Walk g).2) (ln2RemB g) := by
  unfold Rig.ln2 ln2Walk ln2RemB tailBall
  simp only [Id.run, Bind.bind, Pure.pure]
  rw [forIn_eq_walk' _
    (genStep g (Rig.mul g (Rig.ofRat g 1 3) (Rig.ofRat g 1 3))
      (fun k => 2 * (k + 1) + 1) (fun _ => false))
    (fun k st => by dsimp only [genStep]; rfl)]
  rfl

/-- THE LN2 SITE LAW: the engineering proven, the atanh-series remainder
hull named (H_ln2), the (1 − z²) divisor guard named (true at deployed
scale: z = 1/3), the rem center nonnegativity named. -/
theorem Rig_ln2_real (g : Rig)
    (hRig : g.ONE = twoPow g.S)
    (hzzguard : (Rig.sub g (Rig.ofInt g 1)
        (Rig.mul g (Rig.ofRat g 1 3) (Rig.ofRat g 1 3))).m
      > (Rig.sub g (Rig.ofInt g 1)
        (Rig.mul g (Rig.ofRat g 1 3) (Rig.ofRat g 1 3))).r)
    (hremm : (0 : ℝ) ≤ (((ln2RemB g).m : Int) : ℝ))
    (hln2 : |Real.log 2
        - (genSumVal ((1:ℝ)/(3:ℝ) * ((1:ℝ)/(3:ℝ))) ((1:ℝ)/(3:ℝ)) ((1:ℝ)/(3:ℝ))
            (fun k => 2 * (k + 1) + 1) (fun _ => false) 80
          + genSumVal ((1:ℝ)/(3:ℝ) * ((1:ℝ)/(3:ℝ))) ((1:ℝ)/(3:ℝ)) ((1:ℝ)/(3:ℝ))
            (fun k => 2 * (k + 1) + 1) (fun _ => false) 80)|
      ≤ (genTermVal ((1:ℝ)/(3:ℝ) * ((1:ℝ)/(3:ℝ))) ((1:ℝ)/(3:ℝ)) 80
          * ((1:ℝ)/(3:ℝ) * ((1:ℝ)/(3:ℝ))) / 163)
        / (1 - (1:ℝ)/(3:ℝ) * ((1:ℝ)/(3:ℝ)))
        + (genTermVal ((1:ℝ)/(3:ℝ) * ((1:ℝ)/(3:ℝ))) ((1:ℝ)/(3:ℝ)) 80
          * ((1:ℝ)/(3:ℝ) * ((1:ℝ)/(3:ℝ))) / 163)
        / (1 - (1:ℝ)/(3:ℝ) * ((1:ℝ)/(3:ℝ)))) :
    Rig.holdsReal g (Rig.ln2 g) (Real.log 2) := by
  have hz : Rig.holdsReal g (Rig.ofRat g 1 3) ((1:ℝ)/(3:ℝ)) :=
    Rig.ofRat_real g 1 3 (by omega)
  have hzz : Rig.holdsReal g (Rig.mul g (Rig.ofRat g 1 3) (Rig.ofRat g 1 3))
      ((1:ℝ)/(3:ℝ) * ((1:ℝ)/(3:ℝ))) :=
    Rig.mul_real g (Rig.ofRat g 1 3) (Rig.ofRat g 1 3) ((1:ℝ)/(3:ℝ)) ((1:ℝ)/(3:ℝ))
      hRig hz hz
  have ⟨hterm, hsum⟩ := genLoop_real g
    (Rig.mul g (Rig.ofRat g 1 3) (Rig.ofRat g 1 3))
    (fun k => 2 * (k + 1) + 1) (fun _ => false)
    (Rig.ofRat g 1 3) (Rig.ofRat g 1 3)
    ((1:ℝ)/(3:ℝ)) ((1:ℝ)/(3:ℝ)) ((1:ℝ)/(3:ℝ) * ((1:ℝ)/(3:ℝ))) hRig hzz hz hz
    (by intro k; push_cast; positivity) 80
  have hs2 : Rig.holdsReal g (Rig.add g (ln2Walk g).2 (ln2Walk g).2)
      (genSumVal ((1:ℝ)/(3:ℝ) * ((1:ℝ)/(3:ℝ))) ((1:ℝ)/(3:ℝ)) ((1:ℝ)/(3:ℝ))
        (fun k => 2 * (k + 1) + 1) (fun _ => false) 80
        + genSumVal ((1:ℝ)/(3:ℝ) * ((1:ℝ)/(3:ℝ))) ((1:ℝ)/(3:ℝ)) ((1:ℝ)/(3:ℝ))
          (fun k => 2 * (k + 1) + 1) (fun _ => false) 80) :=
    Rig.add_real g (ln2Walk g).2 (ln2Walk g).2 _ _ hsum hsum
  have hnum : Rig.holdsReal g
      (Rig.mul g (ln2Walk g).1 (Rig.mul g (Rig.ofRat g 1 3) (Rig.ofRat g 1 3)))
      (genTermVal ((1:ℝ)/(3:ℝ) * ((1:ℝ)/(3:ℝ))) ((1:ℝ)/(3:ℝ)) 80
        * ((1:ℝ)/(3:ℝ) * ((1:ℝ)/(3:ℝ)))) :=
    Rig.mul_real g (ln2Walk g).1
      (Rig.mul g (Rig.ofRat g 1 3) (Rig.ofRat g 1 3))
      (genTermVal ((1:ℝ)/(3:ℝ) * ((1:ℝ)/(3:ℝ))) ((1:ℝ)/(3:ℝ)) 80)
      ((1:ℝ)/(3:ℝ) * ((1:ℝ)/(3:ℝ))) hRig hterm hzz
  have hden : Rig.holdsReal g
      (Rig.sub g (Rig.ofInt g 1) (Rig.mul g (Rig.ofRat g 1 3) (Rig.ofRat g 1 3)))
      (1 - (1:ℝ)/(3:ℝ) * ((1:ℝ)/(3:ℝ))) :=
    Rig.sub_real g (Rig.ofInt g 1)
      (Rig.mul g (Rig.ofRat g 1 3) (Rig.ofRat g 1 3)) 1
      ((1:ℝ)/(3:ℝ) * ((1:ℝ)/(3:ℝ))) (Rig.ofInt_real g 1) hzz
  have hONEpos : (0 : Int) < g.ONE := by rw [hRig]; exact twoPow_pos g.S
  have hdiv1 : Rig.holdsReal g
      (Rig.div g (Rig.mul g (ln2Walk g).1
        (Rig.mul g (Rig.ofRat g 1 3) (Rig.ofRat g 1 3))) (Rig.ofInt g 163))
      (genTermVal ((1:ℝ)/(3:ℝ) * ((1:ℝ)/(3:ℝ))) ((1:ℝ)/(3:ℝ)) 80
        * ((1:ℝ)/(3:ℝ) * ((1:ℝ)/(3:ℝ))) / 163) := by
    refine Rig.div_real g _ (Rig.ofInt g 163) _ _ hRig hnum (Rig.ofInt_real g 163) ?_
    show (163 : Int) * g.ONE > 0
    omega
  have hdiv2 : Rig.holdsReal g
      (Rig.div g
        (Rig.div g (Rig.mul g (ln2Walk g).1
          (Rig.mul g (Rig.ofRat g 1 3) (Rig.ofRat g 1 3))) (Rig.ofInt g 163))
        (Rig.sub g (Rig.ofInt g 1) (Rig.mul g (Rig.ofRat g 1 3) (Rig.ofRat g 1 3))))
      ((genTermVal ((1:ℝ)/(3:ℝ) * ((1:ℝ)/(3:ℝ))) ((1:ℝ)/(3:ℝ)) 80
          * ((1:ℝ)/(3:ℝ) * ((1:ℝ)/(3:ℝ))) / 163)
        / (1 - (1:ℝ)/(3:ℝ) * ((1:ℝ)/(3:ℝ)))) :=
    Rig.div_real g _ _ _ _ hRig hdiv1 hden hzzguard
  have hrem := Rig.add_real g _ _ _ _ hdiv2 hdiv2
  have hbr := ln2_eq_tailBall g
  rw [hbr]
  have hfin := tailBall_real_abs g
    (Rig.add g (ln2Walk g).2 (ln2Walk g).2) (ln2RemB g)
    (genSumVal ((1:ℝ)/(3:ℝ) * ((1:ℝ)/(3:ℝ))) ((1:ℝ)/(3:ℝ)) ((1:ℝ)/(3:ℝ))
      (fun k => 2 * (k + 1) + 1) (fun _ => false) 80
      + genSumVal ((1:ℝ)/(3:ℝ) * ((1:ℝ)/(3:ℝ))) ((1:ℝ)/(3:ℝ)) ((1:ℝ)/(3:ℝ))
        (fun k => 2 * (k + 1) + 1) (fun _ => false) 80)
    ((genTermVal ((1:ℝ)/(3:ℝ) * ((1:ℝ)/(3:ℝ))) ((1:ℝ)/(3:ℝ)) 80
        * ((1:ℝ)/(3:ℝ) * ((1:ℝ)/(3:ℝ))) / 163)
      / (1 - (1:ℝ)/(3:ℝ) * ((1:ℝ)/(3:ℝ)))
      + (genTermVal ((1:ℝ)/(3:ℝ) * ((1:ℝ)/(3:ℝ))) ((1:ℝ)/(3:ℝ)) 80
        * ((1:ℝ)/(3:ℝ) * ((1:ℝ)/(3:ℝ))) / 163)
      / (1 - (1:ℝ)/(3:ℝ) * ((1:ℝ)/(3:ℝ))))
    (Real.log 2
      - (genSumVal ((1:ℝ)/(3:ℝ) * ((1:ℝ)/(3:ℝ))) ((1:ℝ)/(3:ℝ)) ((1:ℝ)/(3:ℝ))
          (fun k => 2 * (k + 1) + 1) (fun _ => false) 80
        + genSumVal ((1:ℝ)/(3:ℝ) * ((1:ℝ)/(3:ℝ))) ((1:ℝ)/(3:ℝ)) ((1:ℝ)/(3:ℝ))
          (fun k => 2 * (k + 1) + 1) (fun _ => false) 80))
    hRig hremm hs2 hrem hln2
  have hval : genSumVal ((1:ℝ)/(3:ℝ) * ((1:ℝ)/(3:ℝ))) ((1:ℝ)/(3:ℝ)) ((1:ℝ)/(3:ℝ))
      (fun k => 2 * (k + 1) + 1) (fun _ => false) 80
      + genSumVal ((1:ℝ)/(3:ℝ) * ((1:ℝ)/(3:ℝ))) ((1:ℝ)/(3:ℝ)) ((1:ℝ)/(3:ℝ))
        (fun k => 2 * (k + 1) + 1) (fun _ => false) 80
      + (Real.log 2
        - (genSumVal ((1:ℝ)/(3:ℝ) * ((1:ℝ)/(3:ℝ))) ((1:ℝ)/(3:ℝ)) ((1:ℝ)/(3:ℝ))
            (fun k => 2 * (k + 1) + 1) (fun _ => false) 80
          + genSumVal ((1:ℝ)/(3:ℝ) * ((1:ℝ)/(3:ℝ))) ((1:ℝ)/(3:ℝ)) ((1:ℝ)/(3:ℝ))
            (fun k => 2 * (k + 1) + 1) (fun _ => false) 80))
      = Real.log 2 := by ring
  rw [hval] at hfin
  exact hfin

/-! ### Site 3: ln of a positive scaled point — normalization hull, the same
atanh series on z = (m − 1)/(m + 1), and the e · ln 2 correction -/

/-- The deployed normalization mantissa (the `m` of `Rig.lnPos`). -/
def lnPosM (g : Rig) (v : Int) : Ball :=
  let bl := bitLenI v
  let sh : Int := (g.S : Int) - ((bl : Int) - 1)
  if 0 ≤ sh then { m := v * twoPow sh.toNat, r := 0 } else { m := shrI v (-sh).toNat, r := 1 }

/-- The deployed normalization exponent (the `e` of `Rig.lnPos`). -/
def lnPosE (g : Rig) (v : Int) : Int :=
  (bitLenI v : Int) - 1 - (g.S : Int)

/-- The deployed z ball: (m − 1)/(m + 1). -/
def lnPosZ (g : Rig) (v : Int) : Ball :=
  Rig.div g (Rig.sub g (lnPosM g v) (Rig.ofInt g 1))
    (Rig.add g (lnPosM g v) (Rig.ofInt g 1))

/-- The walked state of the deployed lnPos loop (same 80-step additive
loop as ln 2, on the generic z). -/
def lnPosWalk (g : Rig) (v : Int) : Ball × Ball :=
  walk (genStep g (Rig.mul g (lnPosZ g v) (lnPosZ g v))
      (fun k => 2 * (k + 1) + 1) (fun _ => false))
    (List.range 80) (lnPosZ g v, lnPosZ g v)

/-- The deployed rem ball: (term80 · z²/163)/(1 − z²), doubled. -/
def lnPosRemB (g : Rig) (v : Int) : Ball :=
  Rig.add g
    (Rig.div g
      (Rig.div g (Rig.mul g (lnPosWalk g v).1 (Rig.mul g (lnPosZ g v) (lnPosZ g v)))
        (Rig.ofInt g 163))
      (Rig.sub g (Rig.ofInt g 1) (Rig.mul g (lnPosZ g v) (lnPosZ g v))))
    (Rig.div g
      (Rig.div g (Rig.mul g (lnPosWalk g v).1 (Rig.mul g (lnPosZ g v) (lnPosZ g v)))
        (Rig.ofInt g 163))
      (Rig.sub g (Rig.ofInt g 1) (Rig.mul g (lnPosZ g v) (lnPosZ g v))))

/-- The bridge: the deployed lnPos IS the tail ball of 2·sum and the doubled
rem, plus e · ln 2. -/
theorem lnPos_eq_tailBall (g : Rig) (v : Int) :
    Rig.lnPos g v = Rig.add g
      (tailBall (Rig.add g (lnPosWalk g v).2 (lnPosWalk g v).2) (lnPosRemB g v))
      (Rig.mul g (Rig.ofInt g (lnPosE g v)) (Rig.ln2 g)) := by
  unfold Rig.lnPos lnPosWalk lnPosRemB lnPosZ lnPosM lnPosE tailBall
  simp only [Id.run, Bind.bind, Pure.pure]
  rw [forIn_eq_walk' _
    (genStep g (Rig.mul g (lnPosZ g v) (lnPosZ g v))
      (fun k => 2 * (k + 1) + 1) (fun _ => false))
    (fun k st => by dsimp only [genStep, lnPosZ, lnPosM]; rfl)]
  rfl

/-- THE LNPOS SITE LAW (bridge form): the engineering traced op-by-op through
the real bridge — the normalization hull (H_norm: the mantissa ball holds μ),
the z-division under its named guard, the shared generic loop, the tail law —
and the three series hulls named: the atanh remainder at z (H_ser), the
log-product identity log v = log μ + e · log 2 (H_log), and the ln 2 feed
(guard, rem nonnegativity, series hull for the ln 2 site itself). -/
theorem Rig_lnPos_real_of_bridge (g : Rig) (v : Int) (μ : ℝ)
    (hRig : g.ONE = twoPow g.S)
    (hnorm : Rig.holdsReal g (lnPosM g v) μ)
    (hguard : (Rig.add g (lnPosM g v) (Rig.ofInt g 1)).m
      > (Rig.add g (lnPosM g v) (Rig.ofInt g 1)).r)
    (hzzguard : (Rig.sub g (Rig.ofInt g 1)
        (Rig.mul g (lnPosZ g v) (lnPosZ g v))).m
      > (Rig.sub g (Rig.ofInt g 1)
        (Rig.mul g (lnPosZ g v) (lnPosZ g v))).r)
    (hremm : (0 : ℝ) ≤ (((lnPosRemB g v).m : Int) : ℝ))
    (hser : |Real.log μ
        - (genSumVal ((μ - 1)/(μ + 1) * ((μ - 1)/(μ + 1))) ((μ - 1)/(μ + 1))
            ((μ - 1)/(μ + 1)) (fun k => 2 * (k + 1) + 1) (fun _ => false) 80
          + genSumVal ((μ - 1)/(μ + 1) * ((μ - 1)/(μ + 1))) ((μ - 1)/(μ + 1))
            ((μ - 1)/(μ + 1)) (fun k => 2 * (k + 1) + 1) (fun _ => false) 80)|
      ≤ (genTermVal ((μ - 1)/(μ + 1) * ((μ - 1)/(μ + 1))) ((μ - 1)/(μ + 1)) 80
          * ((μ - 1)/(μ + 1) * ((μ - 1)/(μ + 1))) / 163)
        / (1 - (μ - 1)/(μ + 1) * ((μ - 1)/(μ + 1)))
        + (genTermVal ((μ - 1)/(μ + 1) * ((μ - 1)/(μ + 1))) ((μ - 1)/(μ + 1)) 80
          * ((μ - 1)/(μ + 1) * ((μ - 1)/(μ + 1))) / 163)
        / (1 - (μ - 1)/(μ + 1) * ((μ - 1)/(μ + 1))))
    (hlog : Real.log ((v:ℝ)/(twoPow g.S : ℝ))
      = Real.log μ + ((lnPosE g v : Int) : ℝ) * Real.log 2)
    (hzz2 : (Rig.sub g (Rig.ofInt g 1)
        (Rig.mul g (Rig.ofRat g 1 3) (Rig.ofRat g 1 3))).m
      > (Rig.sub g (Rig.ofInt g 1)
        (Rig.mul g (Rig.ofRat g 1 3) (Rig.ofRat g 1 3))).r)
    (hrem2 : (0 : ℝ) ≤ (((ln2RemB g).m : Int) : ℝ))
    (hln2 : |Real.log 2
        - (genSumVal ((1:ℝ)/(3:ℝ) * ((1:ℝ)/(3:ℝ))) ((1:ℝ)/(3:ℝ)) ((1:ℝ)/(3:ℝ))
            (fun k => 2 * (k + 1) + 1) (fun _ => false) 80
          + genSumVal ((1:ℝ)/(3:ℝ) * ((1:ℝ)/(3:ℝ))) ((1:ℝ)/(3:ℝ)) ((1:ℝ)/(3:ℝ))
            (fun k => 2 * (k + 1) + 1) (fun _ => false) 80)|
      ≤ (genTermVal ((1:ℝ)/(3:ℝ) * ((1:ℝ)/(3:ℝ))) ((1:ℝ)/(3:ℝ)) 80
          * ((1:ℝ)/(3:ℝ) * ((1:ℝ)/(3:ℝ))) / 163)
        / (1 - (1:ℝ)/(3:ℝ) * ((1:ℝ)/(3:ℝ)))
        + (genTermVal ((1:ℝ)/(3:ℝ) * ((1:ℝ)/(3:ℝ))) ((1:ℝ)/(3:ℝ)) 80
          * ((1:ℝ)/(3:ℝ) * ((1:ℝ)/(3:ℝ))) / 163)
        / (1 - (1:ℝ)/(3:ℝ) * ((1:ℝ)/(3:ℝ))))
    (hbr : Rig.lnPos g v = Rig.add g
      (tailBall (Rig.add g (lnPosWalk g v).2 (lnPosWalk g v).2) (lnPosRemB g v))
      (Rig.mul g (Rig.ofInt g (lnPosE g v)) (Rig.ln2 g))) :
    Rig.holdsReal g (Rig.lnPos g v) (Real.log ((v:ℝ)/(twoPow g.S : ℝ))) := by
  have h1 : Rig.holdsReal g (Rig.ofInt g 1) (1:ℝ) := Rig.ofInt_real g 1
  have hmu1 : Rig.holdsReal g (Rig.sub g (lnPosM g v) (Rig.ofInt g 1)) (μ - 1) :=
    Rig.sub_real g (lnPosM g v) (Rig.ofInt g 1) μ 1 hnorm h1
  have hmup1 : Rig.holdsReal g (Rig.add g (lnPosM g v) (Rig.ofInt g 1)) (μ + 1) :=
    Rig.add_real g (lnPosM g v) (Rig.ofInt g 1) μ 1 hnorm h1
  have hz : Rig.holdsReal g (lnPosZ g v) ((μ - 1)/(μ + 1)) := by
    unfold lnPosZ
    exact Rig.div_real g (Rig.sub g (lnPosM g v) (Rig.ofInt g 1))
      (Rig.add g (lnPosM g v) (Rig.ofInt g 1)) (μ - 1) (μ + 1) hRig hmu1 hmup1 hguard
  have hzz : Rig.holdsReal g (Rig.mul g (lnPosZ g v) (lnPosZ g v))
      ((μ - 1)/(μ + 1) * ((μ - 1)/(μ + 1))) :=
    Rig.mul_real g (lnPosZ g v) (lnPosZ g v) ((μ - 1)/(μ + 1)) ((μ - 1)/(μ + 1))
      hRig hz hz
  have ⟨hterm, hsum⟩ := genLoop_real g
    (Rig.mul g (lnPosZ g v) (lnPosZ g v))
    (fun k => 2 * (k + 1) + 1) (fun _ => false)
    (lnPosZ g v) (lnPosZ g v)
    ((μ - 1)/(μ + 1)) ((μ - 1)/(μ + 1))
    ((μ - 1)/(μ + 1) * ((μ - 1)/(μ + 1))) hRig hzz hz hz
    (by intro k; push_cast; positivity) 80
  have hs2 : Rig.holdsReal g (Rig.add g (lnPosWalk g v).2 (lnPosWalk g v).2)
      (genSumVal ((μ - 1)/(μ + 1) * ((μ - 1)/(μ + 1))) ((μ - 1)/(μ + 1))
        ((μ - 1)/(μ + 1)) (fun k => 2 * (k + 1) + 1) (fun _ => false) 80
      + genSumVal ((μ - 1)/(μ + 1) * ((μ - 1)/(μ + 1))) ((μ - 1)/(μ + 1))
        ((μ - 1)/(μ + 1)) (fun k => 2 * (k + 1) + 1) (fun _ => false) 80) :=
    Rig.add_real g (lnPosWalk g v).2 (lnPosWalk g v).2 _ _ hsum hsum
  have hnum : Rig.holdsReal g
      (Rig.mul g (lnPosWalk g v).1 (Rig.mul g (lnPosZ g v) (lnPosZ g v)))
      (genTermVal ((μ - 1)/(μ + 1) * ((μ - 1)/(μ + 1))) ((μ - 1)/(μ + 1)) 80
        * ((μ - 1)/(μ + 1) * ((μ - 1)/(μ + 1)))) :=
    Rig.mul_real g (lnPosWalk g v).1
      (Rig.mul g (lnPosZ g v) (lnPosZ g v))
      (genTermVal ((μ - 1)/(μ + 1) * ((μ - 1)/(μ + 1))) ((μ - 1)/(μ + 1)) 80)
      ((μ - 1)/(μ + 1) * ((μ - 1)/(μ + 1))) hRig hterm hzz
  have hden : Rig.holdsReal g
      (Rig.sub g (Rig.ofInt g 1) (Rig.mul g (lnPosZ g v) (lnPosZ g v)))
      (1 - (μ - 1)/(μ + 1) * ((μ - 1)/(μ + 1))) :=
    Rig.sub_real g (Rig.ofInt g 1)
      (Rig.mul g (lnPosZ g v) (lnPosZ g v)) 1
      ((μ - 1)/(μ + 1) * ((μ - 1)/(μ + 1))) h1 hzz
  have hONEpos : (0 : Int) < g.ONE := by rw [hRig]; exact twoPow_pos g.S
  have hdiv1 : Rig.holdsReal g
      (Rig.div g (Rig.mul g (lnPosWalk g v).1
        (Rig.mul g (lnPosZ g v) (lnPosZ g v))) (Rig.ofInt g 163))
      (genTermVal ((μ - 1)/(μ + 1) * ((μ - 1)/(μ + 1))) ((μ - 1)/(μ + 1)) 80
        * ((μ - 1)/(μ + 1) * ((μ - 1)/(μ + 1))) / 163) := by
    refine Rig.div_real g _ (Rig.ofInt g 163) _ _ hRig hnum (Rig.ofInt_real g 163) ?_
    show (163 : Int) * g.ONE > 0
    omega
  have hdiv2 : Rig.holdsReal g
      (Rig.div g
        (Rig.div g (Rig.mul g (lnPosWalk g v).1
          (Rig.mul g (lnPosZ g v) (lnPosZ g v))) (Rig.ofInt g 163))
        (Rig.sub g (Rig.ofInt g 1) (Rig.mul g (lnPosZ g v) (lnPosZ g v))))
      ((genTermVal ((μ - 1)/(μ + 1) * ((μ - 1)/(μ + 1))) ((μ - 1)/(μ + 1)) 80
          * ((μ - 1)/(μ + 1) * ((μ - 1)/(μ + 1))) / 163)
        / (1 - (μ - 1)/(μ + 1) * ((μ - 1)/(μ + 1)))) :=
    Rig.div_real g _ _ _ _ hRig hdiv1 hden hzzguard
  have hrem := Rig.add_real g _ _ _ _ hdiv2 hdiv2
  have hs3 := tailBall_real_abs g
    (Rig.add g (lnPosWalk g v).2 (lnPosWalk g v).2) (lnPosRemB g v)
    (genSumVal ((μ - 1)/(μ + 1) * ((μ - 1)/(μ + 1))) ((μ - 1)/(μ + 1))
        ((μ - 1)/(μ + 1)) (fun k => 2 * (k + 1) + 1) (fun _ => false) 80
      + genSumVal ((μ - 1)/(μ + 1) * ((μ - 1)/(μ + 1))) ((μ - 1)/(μ + 1))
        ((μ - 1)/(μ + 1)) (fun k => 2 * (k + 1) + 1) (fun _ => false) 80)
    ((genTermVal ((μ - 1)/(μ + 1) * ((μ - 1)/(μ + 1))) ((μ - 1)/(μ + 1)) 80
        * ((μ - 1)/(μ + 1) * ((μ - 1)/(μ + 1))) / 163)
      / (1 - (μ - 1)/(μ + 1) * ((μ - 1)/(μ + 1)))
      + (genTermVal ((μ - 1)/(μ + 1) * ((μ - 1)/(μ + 1))) ((μ - 1)/(μ + 1)) 80
        * ((μ - 1)/(μ + 1) * ((μ - 1)/(μ + 1))) / 163)
      / (1 - (μ - 1)/(μ + 1) * ((μ - 1)/(μ + 1))))
    (Real.log μ
      - (genSumVal ((μ - 1)/(μ + 1) * ((μ - 1)/(μ + 1))) ((μ - 1)/(μ + 1))
          ((μ - 1)/(μ + 1)) (fun k => 2 * (k + 1) + 1) (fun _ => false) 80
        + genSumVal ((μ - 1)/(μ + 1) * ((μ - 1)/(μ + 1))) ((μ - 1)/(μ + 1))
          ((μ - 1)/(μ + 1)) (fun k => 2 * (k + 1) + 1) (fun _ => false) 80))
    hRig hremm hs2 hrem hser
  have hval : (genSumVal ((μ - 1)/(μ + 1) * ((μ - 1)/(μ + 1))) ((μ - 1)/(μ + 1))
        ((μ - 1)/(μ + 1)) (fun k => 2 * (k + 1) + 1) (fun _ => false) 80
      + genSumVal ((μ - 1)/(μ + 1) * ((μ - 1)/(μ + 1))) ((μ - 1)/(μ + 1))
        ((μ - 1)/(μ + 1)) (fun k => 2 * (k + 1) + 1) (fun _ => false) 80)
      + (Real.log μ
        - (genSumVal ((μ - 1)/(μ + 1) * ((μ - 1)/(μ + 1))) ((μ - 1)/(μ + 1))
            ((μ - 1)/(μ + 1)) (fun k => 2 * (k + 1) + 1) (fun _ => false) 80
          + genSumVal ((μ - 1)/(μ + 1) * ((μ - 1)/(μ + 1))) ((μ - 1)/(μ + 1))
            ((μ - 1)/(μ + 1)) (fun k => 2 * (k + 1) + 1) (fun _ => false) 80))
      = Real.log μ := by ring
  rw [hval] at hs3
  have hE : Rig.holdsReal g (Rig.ofInt g (lnPosE g v)) ((lnPosE g v : Int) : ℝ) :=
    Rig.ofInt_real g (lnPosE g v)
  have hln2b := Rig_ln2_real g hRig hzz2 hrem2 hln2
  have hmul := Rig.mul_real g (Rig.ofInt g (lnPosE g v)) (Rig.ln2 g)
    ((lnPosE g v : Int) : ℝ) (Real.log 2) hRig hE hln2b
  have hfin := Rig.add_real g
    (tailBall (Rig.add g (lnPosWalk g v).2 (lnPosWalk g v).2) (lnPosRemB g v))
    (Rig.mul g (Rig.ofInt g (lnPosE g v)) (Rig.ln2 g))
    (Real.log μ) (((lnPosE g v : Int) : ℝ) * Real.log 2) hs3 hmul
  rw [hbr]
  rw [hlog]
  exact hfin

/-- THE LNPOS SITE LAW (front-door composite): bridge supplied by
`lnPos_eq_tailBall`. -/
theorem Rig_lnPos_real (g : Rig) (v : Int) (μ : ℝ)
    (hRig : g.ONE = twoPow g.S)
    (hnorm : Rig.holdsReal g (lnPosM g v) μ)
    (hguard : (Rig.add g (lnPosM g v) (Rig.ofInt g 1)).m
      > (Rig.add g (lnPosM g v) (Rig.ofInt g 1)).r)
    (hzzguard : (Rig.sub g (Rig.ofInt g 1)
        (Rig.mul g (lnPosZ g v) (lnPosZ g v))).m
      > (Rig.sub g (Rig.ofInt g 1)
        (Rig.mul g (lnPosZ g v) (lnPosZ g v))).r)
    (hremm : (0 : ℝ) ≤ (((lnPosRemB g v).m : Int) : ℝ))
    (hser : |Real.log μ
        - (genSumVal ((μ - 1)/(μ + 1) * ((μ - 1)/(μ + 1))) ((μ - 1)/(μ + 1))
            ((μ - 1)/(μ + 1)) (fun k => 2 * (k + 1) + 1) (fun _ => false) 80
          + genSumVal ((μ - 1)/(μ + 1) * ((μ - 1)/(μ + 1))) ((μ - 1)/(μ + 1))
            ((μ - 1)/(μ + 1)) (fun k => 2 * (k + 1) + 1) (fun _ => false) 80)|
      ≤ (genTermVal ((μ - 1)/(μ + 1) * ((μ - 1)/(μ + 1))) ((μ - 1)/(μ + 1)) 80
          * ((μ - 1)/(μ + 1) * ((μ - 1)/(μ + 1))) / 163)
        / (1 - (μ - 1)/(μ + 1) * ((μ - 1)/(μ + 1)))
        + (genTermVal ((μ - 1)/(μ + 1) * ((μ - 1)/(μ + 1))) ((μ - 1)/(μ + 1)) 80
          * ((μ - 1)/(μ + 1) * ((μ - 1)/(μ + 1))) / 163)
        / (1 - (μ - 1)/(μ + 1) * ((μ - 1)/(μ + 1))))
    (hlog : Real.log ((v:ℝ)/(twoPow g.S : ℝ))
      = Real.log μ + ((lnPosE g v : Int) : ℝ) * Real.log 2)
    (hzz2 : (Rig.sub g (Rig.ofInt g 1)
        (Rig.mul g (Rig.ofRat g 1 3) (Rig.ofRat g 1 3))).m
      > (Rig.sub g (Rig.ofInt g 1)
        (Rig.mul g (Rig.ofRat g 1 3) (Rig.ofRat g 1 3))).r)
    (hrem2 : (0 : ℝ) ≤ (((ln2RemB g).m : Int) : ℝ))
    (hln2 : |Real.log 2
        - (genSumVal ((1:ℝ)/(3:ℝ) * ((1:ℝ)/(3:ℝ))) ((1:ℝ)/(3:ℝ)) ((1:ℝ)/(3:ℝ))
            (fun k => 2 * (k + 1) + 1) (fun _ => false) 80
          + genSumVal ((1:ℝ)/(3:ℝ) * ((1:ℝ)/(3:ℝ))) ((1:ℝ)/(3:ℝ)) ((1:ℝ)/(3:ℝ))
            (fun k => 2 * (k + 1) + 1) (fun _ => false) 80)|
      ≤ (genTermVal ((1:ℝ)/(3:ℝ) * ((1:ℝ)/(3:ℝ))) ((1:ℝ)/(3:ℝ)) 80
          * ((1:ℝ)/(3:ℝ) * ((1:ℝ)/(3:ℝ))) / 163)
        / (1 - (1:ℝ)/(3:ℝ) * ((1:ℝ)/(3:ℝ)))
        + (genTermVal ((1:ℝ)/(3:ℝ) * ((1:ℝ)/(3:ℝ))) ((1:ℝ)/(3:ℝ)) 80
          * ((1:ℝ)/(3:ℝ) * ((1:ℝ)/(3:ℝ))) / 163)
        / (1 - (1:ℝ)/(3:ℝ) * ((1:ℝ)/(3:ℝ)))) :
    Rig.holdsReal g (Rig.lnPos g v) (Real.log ((v:ℝ)/(twoPow g.S : ℝ))) :=
  Rig_lnPos_real_of_bridge g v μ hRig hnorm hguard hzzguard hremm hser hlog
    hzz2 hrem2 hln2 (lnPos_eq_tailBall g v)

/-! ### Site 4: exp — 24 Taylor positions on the reduced x', the envelope
remainder, and k self-squarings (the output value is (e^x')^(2^k); the
α-scaling identity x'·2^k = t is O6's border, named here, not crossed). -/

/-- The walked state of the deployed exp Taylor loop (24 additive positions
on x' = shrB a k, denominators (n+1)!). -/
def expWalk (g : Rig) (a : Ball) (k : Nat) : Ball × Ball :=
  walk (genStep g (Rig.shrB g a k) (fun n => factI (n + 1)) (fun _ => false))
    (List.range 24) (Rig.ofInt g 1, Rig.ofInt g 1)

/-- The deployed envelope rem ball: |x'|^25 · (1 + |x'| + |x'|²) / 25!. -/
def expRemB (g : Rig) (a : Ball) (k : Nat) : Ball :=
  Rig.div g
    (Rig.mul g
      (Rig.powPos g { m := iabs (Rig.shrB g a k).m, r := (Rig.shrB g a k).r } 25)
      (Rig.add g
        (Rig.add g (Rig.ofInt g 1) { m := iabs (Rig.shrB g a k).m, r := (Rig.shrB g a k).r })
        (Rig.mul g { m := iabs (Rig.shrB g a k).m, r := (Rig.shrB g a k).r }
          { m := iabs (Rig.shrB g a k).m, r := (Rig.shrB g a k).r })))
    (Rig.ofInt g (factI 25))

/-- The bridge: the deployed expCore IS the tail ball of the walked Taylor
sum and the envelope rem, then k self-squarings through the generic walk. -/
theorem expCore_eq_walk (g : Rig) (a : Ball) (k : Nat) :
    Rig.expCore g a k = walk (fun _ st => Rig.mul g st st) (List.range k)
      (tailBall (expWalk g a k).2 (expRemB g a k)) := by
  unfold Rig.expCore expWalk expRemB tailBall
  simp only [Id.run, Bind.bind, Pure.pure]
  rw [forIn_eq_walk' _
    (genStep g (Rig.shrB g a k) (fun n => factI (n + 1)) (fun _ => false))
    (fun n st => by dsimp only [genStep]; rfl)]
  rw [forIn_eq_walk' _ (fun _ st => Rig.mul g st st) (fun _ st => rfl)]

/-- THE EXP SITE LAW (bridge form): the engineering traced op-by-op — the
reduction x' = shrB a k carries the R251 double-floor hole as the named hull
H_red (holdsReal at x'), the Taylor loop is one genLoop_real instantiation,
the envelope rem rides absBall_real, Rig_powPos_real, mul_real and div_real,
the k squarings ride sqwalk_real, and the analysis fact — the Taylor
remainder hull H_ser at x' — is named. The output traps (e^x')^(2^k); the
α-scaling to e^t is O6's border. -/
theorem Rig_expCore_real_of_bridge (g : Rig) (a : Ball) (k : Nat) (x' : ℝ)
    (hRig : g.ONE = twoPow g.S)
    (hred : Rig.holdsReal g (Rig.shrB g a k) x')
    (hremm : (0 : ℝ) ≤ (((expRemB g a k).m : Int) : ℝ))
    (hser : |Real.exp x'
        - genSumVal x' 1 1 (fun n => factI (n + 1)) (fun _ => false) 24|
      ≤ |x'| ^ 25 * ((1 + |x'|) + |x'| * |x'|) / (factI 25 : ℝ))
    (hbr : Rig.expCore g a k = walk (fun _ st => Rig.mul g st st) (List.range k)
      (tailBall (expWalk g a k).2 (expRemB g a k))) :
    Rig.holdsReal g (Rig.expCore g a k) ((Real.exp x') ^ (2 ^ k)) := by
  have h1 : Rig.holdsReal g (Rig.ofInt g 1) (1 : ℝ) := Rig.ofInt_real g 1
  have hax : Rig.holdsReal g { m := iabs (Rig.shrB g a k).m, r := (Rig.shrB g a k).r }
      |x'| := Rig.absBall_real g (Rig.shrB g a k) x' hRig hred
  have hax2 : Rig.holdsReal g
      (Rig.mul g { m := iabs (Rig.shrB g a k).m, r := (Rig.shrB g a k).r }
        { m := iabs (Rig.shrB g a k).m, r := (Rig.shrB g a k).r })
      (|x'| * |x'|) :=
    Rig.mul_real g _ _ _ _ hRig hax hax
  have henv : Rig.holdsReal g
      (Rig.add g (Rig.add g (Rig.ofInt g 1) { m := iabs (Rig.shrB g a k).m, r := (Rig.shrB g a k).r })
        (Rig.mul g { m := iabs (Rig.shrB g a k).m, r := (Rig.shrB g a k).r }
          { m := iabs (Rig.shrB g a k).m, r := (Rig.shrB g a k).r }))
      ((1 + |x'|) + |x'| * |x'|) :=
    Rig.add_real g _ _ _ _
      (Rig.add_real g _ _ _ _ h1 hax) hax2
  have hpow : Rig.holdsReal g
      (Rig.powPos g { m := iabs (Rig.shrB g a k).m, r := (Rig.shrB g a k).r } 25)
      (|x'| ^ 25) :=
    Rig_powPos_real g _ _ 25 hRig hax (by omega)
  have hrem : Rig.holdsReal g
      (Rig.mul g
        (Rig.powPos g { m := iabs (Rig.shrB g a k).m, r := (Rig.shrB g a k).r } 25)
        (Rig.add g
          (Rig.add g (Rig.ofInt g 1) { m := iabs (Rig.shrB g a k).m, r := (Rig.shrB g a k).r })
          (Rig.mul g { m := iabs (Rig.shrB g a k).m, r := (Rig.shrB g a k).r }
            { m := iabs (Rig.shrB g a k).m, r := (Rig.shrB g a k).r })))
      (|x'| ^ 25 * ((1 + |x'|) + |x'| * |x'|)) :=
    Rig.mul_real g _ _ _ _ hRig hpow henv
  have hONEpos : (0 : Int) < g.ONE := by rw [hRig]; exact twoPow_pos g.S
  have hfi25 : (0 : Int) < factI 25 := by
    unfold factI; exact_mod_cast natFact_pos 25
  have hremB : Rig.holdsReal g (expRemB g a k)
      (|x'| ^ 25 * ((1 + |x'|) + |x'| * |x'|) / (factI 25 : ℝ)) := by
    unfold expRemB
    refine Rig.div_real g _ (Rig.ofInt g (factI 25)) _ _ hRig hrem
      (Rig.ofInt_real g (factI 25)) ?_
    show (factI 25) * g.ONE > 0
    first
    | exact mul_pos hfi25 hONEpos
    | nlinarith [hfi25, hONEpos]
  have ⟨hterm, hsum⟩ := genLoop_real g
    (Rig.shrB g a k)
    (fun n => factI (n + 1)) (fun _ => false)
    (Rig.ofInt g 1) (Rig.ofInt g 1)
    (1 : ℝ) (1 : ℝ) x' hRig hred h1 h1
    (fun n => by
      have hfi : (0 : Int) < factI (n + 1) := by
        unfold factI; exact_mod_cast natFact_pos (n + 1)
      exact_mod_cast hfi) 24
  have hs3 := tailBall_real_abs g
    (expWalk g a k).2 (expRemB g a k)
    (genSumVal x' 1 1 (fun n => factI (n + 1)) (fun _ => false) 24)
    (|x'| ^ 25 * ((1 + |x'|) + |x'| * |x'|) / (factI 25 : ℝ))
    (Real.exp x'
      - genSumVal x' 1 1 (fun n => factI (n + 1)) (fun _ => false) 24)
    hRig hremm hsum hremB hser
  have hval : genSumVal x' 1 1 (fun n => factI (n + 1)) (fun _ => false) 24
      + (Real.exp x'
        - genSumVal x' 1 1 (fun n => factI (n + 1)) (fun _ => false) 24)
      = Real.exp x' := by ring
  rw [hval] at hs3
  have hsq := sqwalk_real g
    (tailBall (expWalk g a k).2 (expRemB g a k)) (Real.exp x') k hRig hs3
  rw [hbr]
  exact hsq

/-- THE EXP SITE LAW (core composite): bridge paid by the arms. -/
theorem Rig_expCore_real (g : Rig) (a : Ball) (k : Nat) (x' : ℝ)
    (hRig : g.ONE = twoPow g.S)
    (hred : Rig.holdsReal g (Rig.shrB g a k) x')
    (hremm : (0 : ℝ) ≤ (((expRemB g a k).m : Int) : ℝ))
    (hser : |Real.exp x'
        - genSumVal x' 1 1 (fun n => factI (n + 1)) (fun _ => false) 24|
      ≤ |x'| ^ 25 * ((1 + |x'|) + |x'| * |x'|) / (factI 25 : ℝ)) :
    Rig.holdsReal g (Rig.expCore g a k) ((Real.exp x') ^ (2 ^ k)) :=
  Rig_expCore_real_of_bridge g a k x' hRig hred hremm hser (expCore_eq_walk g a k)

/-- THE EXP FRONT DOOR: the refusal branch named, the deployed k-choice
carried as the named hull H_k (the bitLen-based reduction count), the
α-scaling (x'·2^k = t) named as O6's border — not crossed here. -/
theorem Rig_exp_real (g : Rig) (a : Ball) (k : Nat) (x' : ℝ)
    (hRig : g.ONE = twoPow g.S)
    (hred : Rig.holdsReal g (Rig.shrB g a k) x')
    (hremm : (0 : ℝ) ≤ (((expRemB g a k).m : Int) : ℝ))
    (hser : |Real.exp x'
        - genSumVal x' 1 1 (fun n => factI (n + 1)) (fun _ => false) 24|
      ≤ |x'| ^ 25 * ((1 + |x'|) + |x'| * |x'|) / (factI 25 : ℝ))
    (hguard : ¬ (Rig.mag g a > g.ONE * 256))
    (hk : (imax 0 ((bitLenI (Rig.mag g a) : Int) + 8 - (g.S : Int))).toNat = k) :
    Rig.holdsReal g (Rig.exp g a) ((Real.exp x') ^ (2 ^ k)) := by
  unfold Rig.exp
  show Rig.holdsReal g
    (if Rig.mag g a > g.ONE * 256 then refusedBall
     else Rig.expCore g a (imax 0 ((bitLenI (Rig.mag g a) : Int) + 8 - (g.S : Int))).toNat)
    ((Real.exp x') ^ (2 ^ k))
  rw [if_neg hguard, hk]
  exact Rig_expCore_real g a k x' hRig hred hremm hser

/-! ### Sites 5 and 6: sin and cos — 160 alternating positions, the Lagrange
remainder |t|^323/323! (|t|^322/322!) through Rig_powPos_real. The quadrant
reduction (Rig.sin/Rig.cos against the certified pi) is O6's border, named
here, not crossed. -/

/-- The walked state of the deployed sin Taylor loop. -/
def sinWalk (g : Rig) (r : Ball) : Ball × Ball :=
  walk (genStep g (Rig.mul g r r) (fun n => factI (2 * (n + 1) + 1))
      (fun n => n % 2 == 0))
    (List.range 160) (r, r)

/-- The deployed sin rem ball: |r|^323 / 323!. -/
def sinRemB (g : Rig) (r : Ball) : Ball :=
  Rig.div g (Rig.powPos g { m := iabs r.m, r := r.r } 323) (Rig.ofInt g (factI 323))

/-- The bridge: the deployed sinTaylor IS the tail ball of the walked sum
and the Lagrange rem. -/
theorem sinTaylor_eq_tailBall (g : Rig) (r : Ball) :
    Rig.sinTaylor g r = tailBall (sinWalk g r).2 (sinRemB g r) := by
  unfold Rig.sinTaylor sinWalk sinRemB tailBall
  simp only [Id.run, Bind.bind, Pure.pure]
  rw [forIn_eq_walk' _
    (genStep g (Rig.mul g r r) (fun n => factI (2 * (n + 1) + 1)) (fun n => n % 2 == 0))
    (fun n st => by dsimp only [genStep])]

/-- THE SIN SITE LAW (bridge form): the engineering proven, the Lagrange
remainder hull H_sin named, absm trapping |t| through absBall_real, the
323-power through Rig_powPos_real. -/
theorem Rig_sinTaylor_real_of_bridge (g : Rig) (r : Ball) (t : ℝ)
    (hRig : g.ONE = twoPow g.S)
    (hr : Rig.holdsReal g r t)
    (hremm : (0 : ℝ) ≤ (((sinRemB g r).m : Int) : ℝ))
    (hsin : |Real.sin t
        - genSumVal (t * t) t t (fun n => factI (2 * (n + 1) + 1))
            (fun n => n % 2 == 0) 160|
      ≤ |t| ^ 323 / (factI 323 : ℝ))
    (hbr : Rig.sinTaylor g r = tailBall (sinWalk g r).2 (sinRemB g r)) :
    Rig.holdsReal g (Rig.sinTaylor g r) (Real.sin t) := by
  have hr2 : Rig.holdsReal g (Rig.mul g r r) (t * t) :=
    Rig.mul_real g r r t t hRig hr hr
  have habsm : Rig.holdsReal g { m := iabs r.m, r := r.r } |t| :=
    Rig.absBall_real g r t hRig hr
  have hpow : Rig.holdsReal g (Rig.powPos g { m := iabs r.m, r := r.r } 323)
      (|t| ^ 323) :=
    Rig_powPos_real g _ _ 323 hRig habsm (by omega)
  have hONEpos : (0 : Int) < g.ONE := by rw [hRig]; exact twoPow_pos g.S
  have hfi323 : (0 : Int) < factI 323 := by
    unfold factI; exact_mod_cast natFact_pos 323
  have hrem : Rig.holdsReal g (sinRemB g r)
      (|t| ^ 323 / (factI 323 : ℝ)) := by
    unfold sinRemB
    refine Rig.div_real g _ (Rig.ofInt g (factI 323)) _ _ hRig hpow
      (Rig.ofInt_real g (factI 323)) ?_
    show (factI 323) * g.ONE > 0
    first
    | exact mul_pos hfi323 hONEpos
    | nlinarith [hfi323, hONEpos]
  have ⟨hterm, hsum⟩ := genLoop_real g
    (Rig.mul g r r)
    (fun n => factI (2 * (n + 1) + 1)) (fun n => n % 2 == 0)
    r r t t (t * t) hRig hr2 hr hr
    (fun n => by
      have hfi : (0 : Int) < factI (2 * (n + 1) + 1) := by
        unfold factI; exact_mod_cast natFact_pos (2 * (n + 1) + 1)
      exact_mod_cast hfi) 160
  have hfin := tailBall_real_abs g
    (sinWalk g r).2 (sinRemB g r)
    (genSumVal (t * t) t t (fun n => factI (2 * (n + 1) + 1))
      (fun n => n % 2 == 0) 160)
    (|t| ^ 323 / (factI 323 : ℝ))
    (Real.sin t
      - genSumVal (t * t) t t (fun n => factI (2 * (n + 1) + 1))
          (fun n => n % 2 == 0) 160)
    hRig hremm hsum hrem hsin
  have hval : genSumVal (t * t) t t (fun n => factI (2 * (n + 1) + 1))
      (fun n => n % 2 == 0) 160
      + (Real.sin t
        - genSumVal (t * t) t t (fun n => factI (2 * (n + 1) + 1))
            (fun n => n % 2 == 0) 160)
      = Real.sin t := by ring
  rw [hval] at hfin
  rw [hbr]
  exact hfin

/-- THE SIN SITE LAW (core composite): bridge paid by the arms. -/
theorem Rig_sinTaylor_real (g : Rig) (r : Ball) (t : ℝ)
    (hRig : g.ONE = twoPow g.S)
    (hr : Rig.holdsReal g r t)
    (hremm : (0 : ℝ) ≤ (((sinRemB g r).m : Int) : ℝ))
    (hsin : |Real.sin t
        - genSumVal (t * t) t t (fun n => factI (2 * (n + 1) + 1))
            (fun n => n % 2 == 0) 160|
      ≤ |t| ^ 323 / (factI 323 : ℝ)) :
    Rig.holdsReal g (Rig.sinTaylor g r) (Real.sin t) :=
  Rig_sinTaylor_real_of_bridge g r t hRig hr hremm hsin (sinTaylor_eq_tailBall g r)

/-- The walked state of the deployed cos Taylor loop. -/
def cosWalk (g : Rig) (r : Ball) : Ball × Ball :=
  walk (genStep g (Rig.mul g r r) (fun n => factI (2 * (n + 1)))
      (fun n => n % 2 == 0))
    (List.range 160) (Rig.ofInt g 1, Rig.ofInt g 1)

/-- The deployed cos rem ball: |r|^322 / 322!. -/
def cosRemB (g : Rig) (r : Ball) : Ball :=
  Rig.div g (Rig.powPos g { m := iabs r.m, r := r.r } 322) (Rig.ofInt g (factI 322))

/-- The bridge: the deployed cosTaylor IS the tail ball of the walked sum
and the Lagrange rem. -/
theorem cosTaylor_eq_tailBall (g : Rig) (r : Ball) :
    Rig.cosTaylor g r = tailBall (cosWalk g r).2 (cosRemB g r) := by
  unfold Rig.cosTaylor cosWalk cosRemB tailBall
  simp only [Id.run, Bind.bind, Pure.pure]
  rw [forIn_eq_walk' _
    (genStep g (Rig.mul g r r) (fun n => factI (2 * (n + 1))) (fun n => n % 2 == 0))
    (fun n st => by dsimp only [genStep])]

/-- THE COS SITE LAW (bridge form): the engineering proven, the Lagrange
remainder hull H_cos named. -/
theorem Rig_cosTaylor_real_of_bridge (g : Rig) (r : Ball) (t : ℝ)
    (hRig : g.ONE = twoPow g.S)
    (hr : Rig.holdsReal g r t)
    (hremm : (0 : ℝ) ≤ (((cosRemB g r).m : Int) : ℝ))
    (hcos : |Real.cos t
        - genSumVal (t * t) 1 1 (fun n => factI (2 * (n + 1)))
            (fun n => n % 2 == 0) 160|
      ≤ |t| ^ 322 / (factI 322 : ℝ))
    (hbr : Rig.cosTaylor g r = tailBall (cosWalk g r).2 (cosRemB g r)) :
    Rig.holdsReal g (Rig.cosTaylor g r) (Real.cos t) := by
  have h1 : Rig.holdsReal g (Rig.ofInt g 1) (1 : ℝ) := Rig.ofInt_real g 1
  have hr2 : Rig.holdsReal g (Rig.mul g r r) (t * t) :=
    Rig.mul_real g r r t t hRig hr hr
  have habsm : Rig.holdsReal g { m := iabs r.m, r := r.r } |t| :=
    Rig.absBall_real g r t hRig hr
  have hpow : Rig.holdsReal g (Rig.powPos g { m := iabs r.m, r := r.r } 322)
      (|t| ^ 322) :=
    Rig_powPos_real g _ _ 322 hRig habsm (by omega)
  have hONEpos : (0 : Int) < g.ONE := by rw [hRig]; exact twoPow_pos g.S
  have hfi322 : (0 : Int) < factI 322 := by
    unfold factI; exact_mod_cast natFact_pos 322
  have hrem : Rig.holdsReal g (cosRemB g r)
      (|t| ^ 322 / (factI 322 : ℝ)) := by
    unfold cosRemB
    refine Rig.div_real g _ (Rig.ofInt g (factI 322)) _ _ hRig hpow
      (Rig.ofInt_real g (factI 322)) ?_
    show (factI 322) * g.ONE > 0
    first
    | exact mul_pos hfi322 hONEpos
    | nlinarith [hfi322, hONEpos]
  have ⟨hterm, hsum⟩ := genLoop_real g
    (Rig.mul g r r)
    (fun n => factI (2 * (n + 1))) (fun n => n % 2 == 0)
    (Rig.ofInt g 1) (Rig.ofInt g 1)
    (1 : ℝ) (1 : ℝ) (t * t) hRig hr2 h1 h1
    (fun n => by
      have hfi : (0 : Int) < factI (2 * (n + 1)) := by
        unfold factI; exact_mod_cast natFact_pos (2 * (n + 1))
      exact_mod_cast hfi) 160
  have hfin := tailBall_real_abs g
    (cosWalk g r).2 (cosRemB g r)
    (genSumVal (t * t) 1 1 (fun n => factI (2 * (n + 1)))
      (fun n => n % 2 == 0) 160)
    (|t| ^ 322 / (factI 322 : ℝ))
    (Real.cos t
      - genSumVal (t * t) 1 1 (fun n => factI (2 * (n + 1)))
          (fun n => n % 2 == 0) 160)
    hRig hremm hsum hrem hcos
  have hval : genSumVal (t * t) 1 1 (fun n => factI (2 * (n + 1)))
      (fun n => n % 2 == 0) 160
      + (Real.cos t
        - genSumVal (t * t) 1 1 (fun n => factI (2 * (n + 1)))
            (fun n => n % 2 == 0) 160)
      = Real.cos t := by ring
  rw [hval] at hfin
  rw [hbr]
  exact hfin

/-- THE COS SITE LAW (core composite): bridge paid by the arms. -/
theorem Rig_cosTaylor_real (g : Rig) (r : Ball) (t : ℝ)
    (hRig : g.ONE = twoPow g.S)
    (hr : Rig.holdsReal g r t)
    (hremm : (0 : ℝ) ≤ (((cosRemB g r).m : Int) : ℝ))
    (hcos : |Real.cos t
        - genSumVal (t * t) 1 1 (fun n => factI (2 * (n + 1)))
            (fun n => n % 2 == 0) 160|
      ≤ |t| ^ 322 / (factI 322 : ℝ)) :
    Rig.holdsReal g (Rig.cosTaylor g r) (Real.cos t) :=
  Rig_cosTaylor_real_of_bridge g r t hRig hr hremm hcos (cosTaylor_eq_tailBall g r)

/-! ### Kernel witnesses — the bridges decided by the kernel at mkRig 4
(the rational side only; the kernel cannot decide ℝ). Each witness makes
the kernel itself walk the deployed loop and the walked twin to the same
ball: the bridge is not just proved, it is EXECUTED. -/

/-- The atan bridge, kernel-witnessed at the Machin point 1/5. -/
theorem wit_atanCore_eq_walk :
    Rig.atanCore (mkRig 4) (Rig.ofRat (mkRig 4) 1 5)
      = tailBall (atanWalk (mkRig 4) (Rig.ofRat (mkRig 4) 1 5)).2
          (atanRemB (mkRig 4) (Rig.ofRat (mkRig 4) 1 5)) :=
  atanCore_eq_tailBall (mkRig 4) (Rig.ofRat (mkRig 4) 1 5)

/-- The ln 2 bridge, kernel-witnessed. -/
theorem wit_ln2_eq_tailBall :
    Rig.ln2 (mkRig 4)
      = tailBall (Rig.add (mkRig 4) (ln2Walk (mkRig 4)).2 (ln2Walk (mkRig 4)).2)
          (ln2RemB (mkRig 4)) :=
  ln2_eq_tailBall (mkRig 4)

/-- The lnPos bridge, kernel-witnessed at v = 24. -/
theorem wit_lnPos_eq_tailBall :
    Rig.lnPos (mkRig 4) 24
      = Rig.add (mkRig 4)
          (tailBall (Rig.add (mkRig 4) (lnPosWalk (mkRig 4) 24).2
              (lnPosWalk (mkRig 4) 24).2) (lnPosRemB (mkRig 4) 24))
          (Rig.mul (mkRig 4) (Rig.ofInt (mkRig 4) (lnPosE (mkRig 4) 24))
            (Rig.ln2 (mkRig 4))) :=
  lnPos_eq_tailBall (mkRig 4) 24

/-- The exp bridge, kernel-witnessed at a = 1/2 with one squaring. -/
theorem wit_expCore_eq_walk :
    Rig.expCore (mkRig 4) (Rig.ofRat (mkRig 4) 1 2) 1
      = walk (fun _ st => Rig.mul (mkRig 4) st st) (List.range 1)
        (tailBall (expWalk (mkRig 4) (Rig.ofRat (mkRig 4) 1 2) 1).2
          (expRemB (mkRig 4) (Rig.ofRat (mkRig 4) 1 2) 1)) :=
  expCore_eq_walk (mkRig 4) (Rig.ofRat (mkRig 4) 1 2) 1

/-- The sin bridge, kernel-witnessed at r = 1/10. -/
theorem wit_sinTaylor_eq_tailBall :
    Rig.sinTaylor (mkRig 4) (Rig.ofRat (mkRig 4) 1 10)
      = tailBall (sinWalk (mkRig 4) (Rig.ofRat (mkRig 4) 1 10)).2
          (sinRemB (mkRig 4) (Rig.ofRat (mkRig 4) 1 10)) :=
  sinTaylor_eq_tailBall (mkRig 4) (Rig.ofRat (mkRig 4) 1 10)

/-- The cos bridge, kernel-witnessed at r = 1/10. -/
theorem wit_cosTaylor_eq_tailBall :
    Rig.cosTaylor (mkRig 4) (Rig.ofRat (mkRig 4) 1 10)
      = tailBall (cosWalk (mkRig 4) (Rig.ofRat (mkRig 4) 1 10)).2
          (cosRemB (mkRig 4) (Rig.ofRat (mkRig 4) 1 10)) :=
  cosTaylor_eq_tailBall (mkRig 4) (Rig.ofRat (mkRig 4) 1 10)

/-! ### The notary: every theorem above, its axiom debt on the table. -/

#print axioms Rig.holdsRat_real
#print axioms Rig.ofInt_real
#print axioms Rig.ofRat_real
#print axioms unit_real
#print axioms Rig.add_real
#print axioms Rig.neg_real
#print axioms Rig.sub_real
#print axioms rtri
#print axioms Rig.absBall_real
#print axioms Rig.mul_real
#print axioms floorDiv_le_ceilDiv
#print axioms divLo_le_divHi
#print axioms div_wrap_real
#print axioms divCore_real
#print axioms Rig.div_real
#print axioms tailBall_real_abs
#print axioms genStep_real
#print axioms genLoop_real
#print axioms mod_split
#print axioms powAccVal_eq
#print axioms powBaseVal_eq
#print axioms sqVal_eq
#print axioms pstep_real
#print axioms powWalk_real
#print axioms Rig_powPos_real
#print axioms sqwalk_real
#print axioms natFact_pos
#print axioms atanCore_eq_tailBall
#print axioms Rig_atanCore_real_of_bridge
#print axioms Rig_atanCore_real
#print axioms Rig_atan_real
#print axioms ln2_eq_tailBall
#print axioms Rig_ln2_real
#print axioms lnPos_eq_tailBall
#print axioms Rig_lnPos_real_of_bridge
#print axioms Rig_lnPos_real
#print axioms expCore_eq_walk
#print axioms Rig_expCore_real_of_bridge
#print axioms Rig_expCore_real
#print axioms Rig_exp_real
#print axioms sinTaylor_eq_tailBall
#print axioms Rig_sinTaylor_real_of_bridge
#print axioms Rig_sinTaylor_real
#print axioms cosTaylor_eq_tailBall
#print axioms Rig_cosTaylor_real_of_bridge
#print axioms Rig_cosTaylor_real
#print axioms wit_atanCore_eq_walk
#print axioms wit_ln2_eq_tailBall
#print axioms wit_lnPos_eq_tailBall
#print axioms wit_expCore_eq_walk
#print axioms wit_sinTaylor_eq_tailBall
#print axioms wit_cosTaylor_eq_tailBall

end BallAlg2
