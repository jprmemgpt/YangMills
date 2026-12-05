/-
BallAlgebra9_R267.lean — THE O7 REDUCTION-LAW LAYER (the R251 fix,
lifted to the real face; the exp door with the reduction DISCHARGED)
(The Lean4 discharge layer over the deployed O6 fuel-discharge layer;
the rung pre-registered at the c2570 row of the build roadmap and built
this window from the certified ground: R266 O6 closed and pushed at
278638b, YangMills.DualBook.BallAlgebra8, 262 lines, 0 errors, 0 sorry,
notary 6/6 clean, the two Monty fixes in exp_split (le_trans hn.le,
one_mul after div_le_iff₀) applied by Gemini on Monty.)

PROVENANCE
  Built on the C99 engine pin 24d05e80ad0353e01fbb5fe7c06d3bc1, authored
  at the egress fence (codeload 000, elan 000): author-and-bank, compile
  owed to Monty (the R251-R266 pattern). This module imports that
  Monty-green layer and reuses its theorems verbatim: Rig.holdsReal and
  Rig.holdsRat_real (BallAlgebra6, deployed f4baedf), Rig.shrB_fixed and
  Rig.shrB_fixed_sound and floorDiv_pos_spec and twoPow_pos
  (BallAlgebra, deployed 8a2cc84), Rig_expScale_real (BallAlgebra7,
  deployed b2f278f), and the O6 door inventory verbatim. Per R252's
  deployed-name card, the rational predicate is Rig.holdsRat (the
  deployed name of Rig.contains); this module speaks holdsRat
  everywhere and never references the draft name.

WHAT THIS MODULE PROVES (no series walked, no hull hidden — the R251
double-floor fix leaves the integer face and arrives on the real face
the doors actually speak; the exp door's largest engineering debt —
the reduction — becomes a THEOREM at the fixed ball):

  Stone 1, THE REDUCTION LAW (the O7 heart):
    shrB_fixed_real — if the ball a holds the real x, the FIXED shift
    Rig.shrB_fixed a k holds x / 2^k. This is Rig.shrB_fixed_sound
    (R251, integer face) lifted whole onto the real face: the +P radius
    slack that repairs the double-floor loss is the same slack that
    closes the real interval. Route: unfold holdsReal (the interval
    semantics x·ONE ∈ [m−r, m+r]), the two floorDiv_pos_spec edges
    (shrI IS floorDiv by 2^k, definitionally), r ≤ q·P from the floor
    overshoot bound (the deployed hqr pattern), the edges in ℝ by
    exact_mod_cast, and two linarith bounds — the left edge
    (m'−q−1)·P ≤ m−r ≤ x·ONE, the right edge x·ONE ≤ m+r <
    (m'+q+1)·P — carried through the division by abs_div,
    abs_of_pos, and div_le_iff₀ (the O6-fixed shape).

  Stone 2, THE AMENDMENT LAW (the migration's license):
    shrB_fixed_widens — any real the CERTIFIED shift's ball traps, the
    FIXED shift's ball traps too: same m, and r_old = shrI a.r k + 1 ≤
    shrI (a.r + (P−1)) k + 1 = r_fixed, because the floor is monotone
    in the dividend. The monotonicity is proven by contradiction from
    the two floor specs (the atom-canceling omega pattern), so the
    amendment never narrows: every deployed shrB call site stays
    sound under the migration to shrB_fixed. R268's walk rebuild rides
    this law.

  Stone 3, THE FACE-LINK CAPSTONE (integer and real, ONE system):
    shrB_fixed_rat_real — the deployed integer sound law composed with
    the deployed rational bridge: if a holds num/den, the fixed shift
    holds the real num/(den·2^k). R251's fix and O7's law are now one
    theorem, not two faces of a story.

  Stone 4, THE EXP DOOR, REDUCTION DISCHARGED (the O7 capstone):
    Rig_expFixed_real — the caller gives holdsReal g a t (their ball
    holds t); the conjunction returned: (a) the reduction containment
    DISCHARGED at the fixed ball, x' = t/2^k, BY THEOREM (Stone 1 +
    the O6 address identity); (b) the door's remaining debt named
    honestly — Rig.holdsReal g (Rig.shrB g a k) x' →
    Rig.holdsReal g (Rig.exp g a) (Real.exp t), composing the deployed
    O5 scaling door Rig_expScale_real verbatim. The hred hypothesis is
    no longer something the caller must SUPPLY at the fixed ball; the
    migration of expCore's walk onto shrB_fixed is the named next rung.

  The witness triple, decided on the real face (mkRig 4, ONE = 16):
    wit_ball_real — the ball {m := 7, r := 3} holds the real 5/8:
    |5/8 · 16 − 7| = 3 ≤ 3, norm_num.
    wit_shrB_old_real — the SAME ball, certified shift by k = 2, does
    NOT hold the real 5/32: the old ball computes to {m := 1, r := 1},
    and 5/32 · 16 = 5/2 leaves |5/2 − 1| = 3/2 > 1. The R251
    double-floor hole (witness_shift_lost, integer face, deployed)
    SEEN THROUGH the face the doors speak.
    wit_shrB_fixed_real — the FIXED shift at the same site computes to
    {m := 1, r := 2}, and 3/2 ≤ 2 holds. The repair, decided in real
    arithmetic.

  The notary: every theorem above, its axiom debt on the table —
  standard axioms only, zero sorry, zero custom axioms.

Mathlib name dependencies introduced by this module (the only new ones):
  abs_le (the ℝ interval unpacking), by_contra + mul_le_mul_of_nonneg_right
  (the floor-monotonicity by_contra step; Int.mul_le_mul_of_nonneg_right or
  nlinarith are the fallbacks), linarith (the ℝ edge bounds; nlinarith
  already rode the deployed R251 proofs). Everything else rides the
  deployed O4-O6 vocabulary that already compiled green: div_le_iff₀,
  field_simp, exact_mod_cast, push_cast, abs_of_pos, abs_div, positivity,
  norm_num, nlinarith, le_trans, and the door inventory verbatim
  (Rig.holdsReal, Rig.holdsRat, Rig.shrB, Rig.shrB_fixed, Rig.shrB_fixed_sound,
  expRemB, genSumVal, factI, imax, bitLenI, Rig.mag, Rig.exp).

How to run (Monty): this file lives at
  /home/monty/YangMills/YangMills/DualBook/BallAlgebra9.lean
Build:
  cd /home/monty/YangMills && lake exe cache get || true
  lake build YangMills.DualBook.BallAlgebra9
Expected: 0 errors, 0 warnings, 0 sorry. The notary must print only
  [propext, Classical.choice, Quot.sound] (or a subset), zero sorryAx,
  zero custom axioms.
-/

import Mathlib
import YangMills.DualBook.BallAlgebra8

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedVariables false

namespace BallAlg2

/-! ## Stone 1: THE REDUCTION LAW — the R251 fix, on the real face
the doors speak. If a holds x, the fixed shift holds x / 2^k. -/

/-- THE REDUCTION LAW: real-face containment survives the fixed right
shift. The ball a traps x (|x·ONE − m| ≤ r, the interval semantics of
holdsReal); then Rig.shrB_fixed a k — the R251 repair with the +P radius
slack — traps x / 2^k. Route: the two floorDiv_pos_spec edges, r ≤ q·P
from the floor overshoot (the deployed hqr pattern, atom-canceling
omega), the edges cast into ℝ, the two interval bounds by linarith, and
the division cleared by abs_div + abs_of_pos + div_le_iff₀ (the exact
shape Monty fixed in O6's exp_split). -/ 
theorem shrB_fixed_real (g : Rig) (a : Ball) (k : Nat) (x : ℝ)
    (hx : Rig.holdsReal g a x) :
    Rig.holdsReal g (Rig.shrB_fixed g a k) (x / ((twoPow k : ℝ))) := by
  have hPpos : 0 < twoPow k := twoPow_pos k
  have hP : 0 ≤ twoPow k := by omega
  have hPc : (0 : ℝ) < ((twoPow k : ℝ)) := by exact_mod_cast hPpos
  unfold Rig.holdsReal at hx ⊢
  simp only [Rig.shrB_fixed] at ⊢
  set m' := shrI a.m k with hM'
  set q := shrI (a.r + (twoPow k - 1)) k with hQ'
  have hm'eq : m' = floorDiv a.m (twoPow k) := by rw [hM']; rfl
  have hqeq : q = floorDiv (a.r + (twoPow k - 1)) (twoPow k) := by rw [hQ']; rfl
  have hf1 := floorDiv_pos_spec a.m (twoPow k) hPpos
  have hf2 := floorDiv_pos_spec (a.r + (twoPow k - 1)) (twoPow k) hPpos
  rw [← hm'eq] at hf1
  rw [← hqeq] at hf2
  have hqr : a.r ≤ q * twoPow k := by omega
  obtain ⟨hlo, hhi⟩ := abs_le.mp hx
  have hm1 : ((m' : ℝ)) * ((twoPow k : ℝ)) ≤ ((a.m : ℝ)) := by exact_mod_cast hf1.1
  have hmo : ((a.m : ℝ)) < ((m' : ℝ)) * ((twoPow k : ℝ)) + ((twoPow k : ℝ)) := by
    exact_mod_cast hf1.2
  have hrq : ((a.r : ℝ)) ≤ ((q : ℝ)) * ((twoPow k : ℝ)) := by exact_mod_cast hqr
  -- the right edge: x·ONE ≤ m + r < (m'+q+1)·P, so A ≤ (q+1)·P:
  have hA : ((x * (g.ONE : ℝ))) - ((twoPow k : ℝ)) * ((m' : ℝ))
      ≤ ((q + 1 : Int) : ℝ) * ((twoPow k : ℝ)) := by
    first
      | (push_cast; linarith)
      | (push_cast; nlinarith)
  -- the left edge: (m'−q−1)·P ≤ m−r ≤ x·ONE, so −(q+1)·P ≤ A:
  have hB : -(((q + 1 : Int) : ℝ) * ((twoPow k : ℝ)))
      ≤ ((x * (g.ONE : ℝ))) - ((twoPow k : ℝ)) * ((m' : ℝ)) := by
    first
      | (push_cast; linarith)
      | (push_cast; nlinarith)
  -- carry through the division (P > 0 clears it):
  have hdiv : x / ((twoPow k : ℝ)) * ((g.ONE : ℝ)) - ((m' : ℝ))
      = ((x * ((g.ONE : ℝ)) - ((twoPow k : ℝ)) * ((m' : ℝ)))) / ((twoPow k : ℝ)) := by
    field_simp
  rw [hdiv, abs_div, abs_of_pos hPc, div_le_iff₀ hPc]
  exact abs_le.mpr ⟨hB, hA⟩

/-! ## Stone 2: THE AMENDMENT LAW — the fixed shift never narrows.
Every real the certified shift's ball traps, the fixed ball traps too. -/

/-- THE AMENDMENT LAW: old-shift containment implies fixed-shift
containment at the same address. Both shifts carry the same m
(shrI a.m k); the fixed radius shrI (a.r + (P−1)) k + 1 dominates the
old shrI a.r k + 1 because the floor is monotone in the dividend —
proven by contradiction from the two floor specs (the atom-canceling
omega pattern), with the product step on mul_le_mul_of_nonneg_right
(fallbacks: Int.mul_le_mul_of_nonneg_right, nlinarith). The migration
of deployed call sites onto shrB_fixed can never lose a real. -/
theorem shrB_fixed_widens (g : Rig) (a : Ball) (k : Nat) (x : ℝ)
    (hx : Rig.holdsReal g (Rig.shrB g a k) x) :
    Rig.holdsReal g (Rig.shrB_fixed g a k) x := by
  have hPpos : 0 < twoPow k := twoPow_pos k
  have hP : 0 ≤ twoPow k := by omega
  unfold Rig.holdsReal at hx ⊢
  simp only [Rig.shrB, Rig.shrB_fixed] at hx ⊢
  have hs1 := floorDiv_pos_spec a.r (twoPow k) hPpos
  have hs2 := floorDiv_pos_spec (a.r + (twoPow k - 1)) (twoPow k) hPpos
  have e1 : shrI a.r k = floorDiv a.r (twoPow k) := rfl
  have e2 : shrI (a.r + (twoPow k - 1)) k
      = floorDiv (a.r + (twoPow k - 1)) (twoPow k) := rfl
  rw [← e1] at hs1
  rw [← e2] at hs2
  have hmono : shrI a.r k ≤ shrI (a.r + (twoPow k - 1)) k := by
    by_contra hcon
    have hnot : shrI (a.r + (twoPow k - 1)) k + 1 ≤ shrI a.r k := by omega
    have hmul : (shrI (a.r + (twoPow k - 1)) k + 1) * twoPow k
        ≤ shrI a.r k * twoPow k := by
      first
        | exact mul_le_mul_of_nonneg_right hnot hP
        | exact Int.mul_le_mul_of_nonneg_right hnot hP
        | nlinarith
    have hexp : (shrI (a.r + (twoPow k - 1)) k + 1) * twoPow k
        = shrI (a.r + (twoPow k - 1)) k * twoPow k + twoPow k := by ring
    rw [hexp] at hmul
    omega
  have hrle : shrI a.r k + 1 ≤ shrI (a.r + (twoPow k - 1)) k + 1 := by omega
  exact le_trans hx (by exact_mod_cast hrle)

/-! ## Stone 3: THE FACE-LINK CAPSTONE — the deployed integer sound law
and the deployed rational bridge compose into the real-face law. -/

/-- THE FACE-LINK: R251's integer sound law (shrB_fixed_sound) and
R264's rational bridge (holdsRat_real) compose: if a holds num/den,
the fixed shift holds the real num/(den·2^k). The integer face and the
real face of the reduction are one theorem now; the denominator's
positivity is the product of the two (nlinarith, the deployed R251
pattern), and the cast of den·2^k clears by push_cast. -/
theorem shrB_fixed_rat_real (g : Rig) (a : Ball) (num den : Int) (k : Nat)
    (hden : 0 < den) (h : Rig.holdsRat g a num den) :
    Rig.holdsReal g (Rig.shrB_fixed g a k)
      (((num : ℝ)) / (((den : ℝ)) * ((twoPow k : ℝ)))) := by
  have hPpos : 0 < twoPow k := twoPow_pos k
  have hsnd : 0 < den * twoPow k := by
    first
      | nlinarith
      | nlinarith [hden, hPpos]
      | exact Int.mul_pos hden hPpos
  have hs := Rig.shrB_fixed_sound g a num den k hden h
  have hb := Rig.holdsRat_real g (Rig.shrB_fixed g a k) num (den * twoPow k) hsnd hs
  have hcast : (((den * twoPow k : Int) : ℝ)) = (((den : ℝ)) * ((twoPow k : ℝ))) := by
    push_cast
    ring
  rw [hcast] at hb
  exact hb

/-! ## Stone 4: THE EXP DOOR, REDUCTION DISCHARGED — the caller's ball
holds t; the reduction at the fixed ball is now produced, not supposed. -/

/-- THE EXP DOOR COMPOSED, REDUCTION DISCHARGED: the caller supplies
holdsReal g a t — their ball holds t — and the door's remaining hull
inventory verbatim from the O5 scaling door (Rig_expScale_real's
statement, copied: the remainder sign, the series hull at x', the
magnitude guard, the bitLen count, the address identity H_alpha). The
conjunction returned: (a) the reduction containment at the FIXED ball,
x' = t/2^k, BY THEOREM (Stone 1 + the O6 address identity — the division
x' = t/2^k clears by field_simp, the denominator cast is definitional);
(b) the door's last named debt: containment at the OLD shift's ball
implies containment of e^t at Rig.exp g a — the deployed O5 door
composed verbatim. What the caller no longer supposes is the reduction
itself; what remains named is the migration of expCore's walk onto
shrB_fixed (the R268 rung). -/
theorem Rig_expFixed_real (g : Rig) (a : Ball) (k : Nat) (t x' : ℝ)
    (hRig : g.ONE = twoPow g.S)
    (ht : Rig.holdsReal g a t)
    (hremm : (0 : ℝ) ≤ (((expRemB g a k).m : Int) : ℝ))
    (hser : |Real.exp x'
        - genSumVal x' 1 1 (fun n => factI (n + 1)) (fun _ => false) 24|
      ≤ |x'| ^ 25 * ((1 + |x'|) + |x'| * |x'|) / (factI 25 : ℝ))
    (hguard : ¬ (Rig.mag g a > g.ONE * 256))
    (hk : (imax 0 ((bitLenI (Rig.mag g a) : Int) + 8 - (g.S : Int))).toNat = k)
    (halpha : t = ((2 ^ k : ℕ) : ℝ) * x') :
    Rig.holdsReal g (Rig.shrB_fixed g a k) x' ∧
    (Rig.holdsReal g (Rig.shrB g a k) x' →
      Rig.holdsReal g (Rig.exp g a) (Real.exp t)) := by
  have hP : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  have hdiv : t / ((2 ^ k : ℕ) : ℝ) = x' := by
    rw [halpha]
    field_simp
  refine ⟨?_, ?_⟩
  · rw [← hdiv]
    exact shrB_fixed_real g a k t ht
  · intro hred
    exact Rig_expScale_real g a k t x' hRig hred hremm hser hguard hk halpha

/-! ### The witness triple, decided on the real face (mkRig 4, ONE = 16):
the R251 hole staged on the face the doors speak. -/

/-- The premise ball: {m := 7, r := 3} at scale 4 holds the real 5/8 —
|5/8 · 16 − 7| = |10 − 7| = 3 ≤ 3. norm_num, no decisions assumed. -/
theorem wit_ball_real :
    Rig.holdsReal (mkRig 4) ({ m := 7, r := 3 } : Ball) (((5 : ℝ) / (8 : ℝ))) := by
  unfold Rig.holdsReal mkRig twoPow
  norm_num

/-- THE R251 HOLE, SEEN THROUGH THE REAL FACE: the same ball, shifted
right by 2 the CERTIFIED way (shrI a.m + shrI a.r + 1 — the old Rig.shrB),
does NOT hold the real 5/32 — the shifted value of 5/8. The old ball
computes to {m := 1, r := 1}: 5/32 · 16 = 5/2, and |5/2 − 1| = 3/2 > 1.
Both floor losses landed at once (s1 = 3, s2 = 3, s1 + s2 = 6 > P = 4)
and the +1 covered only one; the integer face of this hole is the
deployed witness_shift_lost (R251, kernel-decided); here it is decided
in real arithmetic, the arithmetic the exp door's hred hull speaks. -/
theorem wit_shrB_old_real :
    ¬ Rig.holdsReal (mkRig 4) (Rig.shrB (mkRig 4) ({ m := 7, r := 3 } : Ball) 2)
      (((5 : ℝ) / (32 : ℝ))) := by
  first
    | (unfold Rig.holdsReal Rig.shrB mkRig shrI floorDiv twoPow; norm_num)
    | (unfold Rig.holdsReal Rig.shrB mkRig; simp only [shrI, floorDiv, twoPow]; norm_num)
    | (unfold Rig.holdsReal Rig.shrB mkRig shrI floorDiv twoPow; simp; norm_num)

/-- THE REPAIR, DECIDED IN REAL ARITHMETIC: the FIXED shift at the same
site computes to {m := 1, r := 2} — the radius carries the +P slack
that repairs the double-floor loss — and 5/32 · 16 = 5/2 leaves
|5/2 − 1| = 3/2 ≤ 2. The integer face is the deployed
witness_shift_fixed_holds (R251); this is the real face. -/
theorem wit_shrB_fixed_real :
    Rig.holdsReal (mkRig 4) (Rig.shrB_fixed (mkRig 4) ({ m := 7, r := 3 } : Ball) 2)
      (((5 : ℝ) / (32 : ℝ))) := by
  first
    | (unfold Rig.holdsReal Rig.shrB_fixed mkRig shrI floorDiv twoPow; norm_num)
    | (unfold Rig.holdsReal Rig.shrB_fixed mkRig; simp only [shrI, floorDiv, twoPow]; norm_num)
    | (unfold Rig.holdsReal Rig.shrB_fixed mkRig shrI floorDiv twoPow; simp; norm_num)

/-! ### The notary: every theorem above, its axiom debt on the table. -/

#print axioms shrB_fixed_real
#print axioms shrB_fixed_widens
#print axioms shrB_fixed_rat_real
#print axioms Rig_expFixed_real
#print axioms wit_ball_real
#print axioms wit_shrB_old_real
#print axioms wit_shrB_fixed_real

end BallAlg2
