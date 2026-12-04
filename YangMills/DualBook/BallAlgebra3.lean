/-
YangMills.DualBook.BallAlgebra3 — R261, O3: THE REFUEL-TO-DEPLOYED BRIDGE.

  Built on the C99 engine pin 24d05e80, authored at the egress fence (codeload 000,
  elan 000): author-and-bank, compile owed to Monty (the R250/R251 pattern). The
  R260 receipt: BallAlgebra2 GREEN and pushed at origin/master 47be8db on
  jprmemgpt/YangMills (18,296 jobs, 0 errors, 0 sorry, battery 22/22, referee
  300/300, wall 19.7s, divCore_bridge closed by the one-way not_lt_of_ge inside
  simp_all after payload_match_ite could not fire across per-declaration matcher
  constants; notary 20/20 clean, standard axioms only).

THE DOOR THIS RUNG CLOSES
  O3 THE REFUEL-TO-DEPLOYED SWAP. IntervalHarness437's three partial defs
  (natSqrtAux, natBitLenAux, splitAux) were KERNEL-OPAQUE: a partial def has no
  definitional unfolding, so no theorem and no decide could ever touch the
  deployed Rig.sqrt, Rig.powPos, Rig.ofDec — the whole soundness layer proved
  in R251/R260 lived on the BallAlg2 twins with NO bridge to the deployed
  machinery. The R252 law named the route: fuel-parametrized twins that compute
  the same function definitionally, the swap paid in the harness, and then the
  twin-vs-deployed equalities are rfl. This module IS that bridge, and it
  exists only because the harness swap (IntervalHarness437_R261, applied by
  r261_harness_patch.cjs with exact-count assertions, twin bodies byte-identical
  to the Monty-green BallAlg2 twins modulo name) landed first:
    1. THE REFUEL EQUALITIES: deployed natSqrt / natBitLen / splitDot /
       isqrtI / iceilSqrtI / Rig.sqrt / Rig.ofDec / Rig.powPos all equal their
       BallAlg2 twins BY rfl — byte-identical bodies, delta-unfolding meets.
    2. THE DEPLOYED-NAME WITNESSES: the kernel itself decides, on the DEPLOYED
       names, the exact witness values the referee ran on ("0.5" → {8, 1},
       "-1.25" → {-20, 1} containing -5/4, (3/2)^5 → {121, 92}, sqrt(ball 2) →
       {22, 4}, natSqrt 10 = 3, natSqrt 101 = 10). Before the swap every one of
       these decides was IMPOSSIBLE; now they are one-line theorems.
    3. THE SOUNDNESS TRANSFER: the conditional square law
       (sqrtF_sound_squares_of_floor, R260 green) transfers to the DEPLOYED
       Rig.sqrt by the equality — the first soundness corollary ever stated
       on a deployed transcendental organ. When O1 pays the Newton floor law,
       this corollary drops its hypothesis verbatim.

NUMERIC PRE-FLIGHT (r261_preflight.js, network-free, banked beside this module):
  126,073 checks, 0 mismatches — the fuel twins against the unbounded partial
  loops (natSqrt sweep 0..20000 + perfect squares/neighbors to k = 3000 +
  large samples to 2^53; natBitLen sweep 0..100000 + powers of two to 2^52;
  splitDot on the deployed literal domain to 64 chars).

THE HONEST BORDER (the fuel is a NAMED guard, not a hidden cap)
  The partials were total-but-opaque; the twins are transparent-but-fueled.
  natSqrtAux's fuel n+2 is provably generous (the chain from (n+1)/2 strictly
  decreases while it runs). natBitLenAux's fuel 64 and splitAux's fuel 64 are
  adequate on the DEPLOYED domain (Int-scale exponents, bitLen ≤ 63; decimal
  literals ≤ 64 chars — every literal in the tree). The fuel-adequacy lemmas
  are the owed O5: bitLen n ≤ 64 for n < 2^64, and the split chain bound.

OWED (named, with routes)
  O1. The Newton floor law: natSqrtF n * natSqrtF n ≤ n < (natSqrtF n + 1)^2
      for all n — pays hfsq, drops the hypothesis of
      Rig_sqrt_sound_squares_of_floor below verbatim.
  O2. powPosF loop-invariant soundness — now transfers to Rig.powPos the same
      hour it is proved (the bridge below already exists).
  O4. The six series analyses (the tailBall door is open; the bounds are next).
  O5. The fuel-adequacy lemmas for the 64-fuel twins (deployed-domain guard).

NAME RISKS (Monty fix at most one line each)
  N1. The eight rfl equalities: byte-identical bodies modulo constant names, so
      rfl meets; if any single one refuses, the fallback is
      ` theorem ... := by unfold ...; rfl` with the two unfolded names — the
      pointwise form is deliberately stated (no function-extensionality demand).
  N2. The decide witnesses: same shapes as the R260 twin witnesses that
      compiled green at 47be8db (decide on Rig.* applied to mkRig 4 literals).
  N3. _root_. prefixes: the five root-namespace names (natSqrt, natBitLen,
      splitDot, isqrtI, iceilSqrtI) are written _root_.-explicit to kill the
      open-namespace resolution ambiguity the R251 namespace law named; the
      Rig.* names ride plain, the exact shape BallAlgebra2 used green.

HOW TO RUN (Monty)
  1. Apply the harness patch FIRST (it gates this module's compile):
     the three def-block replacements + the three wrapper fuel arguments of
     IntervalHarness437_R261 (blocks and assertions in r261_harness_patch.cjs;
     the deployed file is byte-authority — on any single-occurrence assertion
     failure STOP and report, never fuzzy-apply). Expect: 0 `partial def`.
  2. Place this file at YangMills/DualBook/BallAlgebra3.lean.
  3. cd /home/monty/YangMills && lake exe cache get || true
     lake build YangMills.DualBook.BallAlgebra3
  4. Expect: 0 errors, 0 sorry; #print axioms prints only propext,
     Classical.choice, Quot.sound (or nothing at all). Report wall time, job
     count, and the axiom lines verbatim.
  5. THE FALSE-COMMIT LAW: the GitHub push gates on the build's exit code, and
     NO update before Papa verifies the receipt.
-/

import Mathlib
import YangMills.DualBook.BallAlgebra2

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedVariables false

namespace BallAlg2

/-! ## Door O3a: the refuel equalities — the deployed names ARE the twins

Every equality is rfl because the harness swap replaced the partial bodies with
the twin bodies byte-identically (modulo the constant's own name): delta-
unfolding both sides meets at the same term. Pointwise form throughout — no
function extensionality demand anywhere. -/

private theorem natSqrtAux_eq_natSqrtAuxF (n x fuel : Nat) :
    _root_.natSqrtAux n x fuel = natSqrtAuxF n x fuel := by
  induction fuel generalizing x with
  | zero => rfl
  | succ fuel ih =>
    unfold _root_.natSqrtAux natSqrtAuxF
    dsimp only
    split_ifs
    · rfl
    · exact ih _

theorem natSqrt_eq_natSqrtF (n : Nat) : _root_.natSqrt n = natSqrtF n := by
  unfold _root_.natSqrt natSqrtF
  split_ifs
  · rfl
  · exact natSqrtAux_eq_natSqrtAuxF _ _ _

private theorem natBitLenAux_eq_natBitLenAuxF (n c fuel : Nat) :
    _root_.natBitLenAux n c fuel = natBitLenAuxF n c fuel := by
  induction fuel generalizing n c with
  | zero => rfl
  | succ fuel ih =>
    unfold _root_.natBitLenAux natBitLenAuxF
    split_ifs
    · rfl
    · exact ih _ _

theorem natBitLen_eq_natBitLenF (n : Nat) : _root_.natBitLen n = natBitLenF n := by
  unfold _root_.natBitLen natBitLenF
  split_ifs
  · rfl
  · exact natBitLenAux_eq_natBitLenAuxF _ _ _

private theorem splitAux_eq_splitAuxF (c : Char) (s acc : String) (out : List String) (fuel : Nat) :
    _root_.splitAux c s acc out fuel = splitAuxF c s acc out fuel := by
  induction fuel generalizing s acc out with
  | zero => rfl
  | succ fuel ih =>
    unfold _root_.splitAux splitAuxF
    split_ifs
    · rfl
    · exact ih _ _ _
    · exact ih _ _ _

theorem splitDot_eq_splitDotF (s : String) : _root_.splitDot s = splitDotF s :=
  splitAux_eq_splitAuxF '.' s "" [] 64

theorem isqrtI_eq_isqrtIF (n : Int) : _root_.isqrtI n = isqrtIF n := by
  unfold _root_.isqrtI isqrtIF
  rw [natSqrt_eq_natSqrtF]

theorem iceilSqrtI_eq_iceilSqrtIF (n : Int) : _root_.iceilSqrtI n = iceilSqrtIF n := by
  unfold _root_.iceilSqrtI iceilSqrtIF
  dsimp only
  rw [isqrtI_eq_isqrtIF]

/-- The deployed ball-sqrt IS the twin: the last opacity wall is down. -/
theorem Rig_sqrt_eq_sqrtF (g : Rig) (a : Ball) : Rig.sqrt g a = sqrtF g a := by
  unfold Rig.sqrt sqrtF
  dsimp only
  rw [isqrtI_eq_isqrtIF, iceilSqrtI_eq_iceilSqrtIF]

/-- The deployed decimal parser IS the twin. -/
theorem Rig_ofDec_eq_ofDecF (g : Rig) (s : String) : Rig.ofDec g s = ofDecF g s := by
  unfold Rig.ofDec ofDecF
  dsimp only
  rw [splitDot_eq_splitDotF]
  generalize splitDotF _ = parts
  rcases parts with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> rfl

/-- The deployed power IS the twin. -/
theorem Rig_powPos_eq_powPosF (g : Rig) (a : Ball) (e : Nat) :
    Rig.powPos g a e = powPosF g a e := by
  unfold Rig.powPos powPosF
  simp only [natBitLen_eq_natBitLenF]

/-! ## Door O3b: the deployed-name witnesses — the kernel decides on the
    DEPLOYED machinery (impossible before the swap: partial defs are
    kernel-opaque; every one of these is the receipt the refuel bought) -/

/-- The deployed parser reads "0.5" as the ball {8, 1} at scale 4. -/
theorem Rig_ofDec_half_m : (Rig.ofDec (mkRig 4) "0.5").m = 8 := by decide
theorem Rig_ofDec_half_r : (Rig.ofDec (mkRig 4) "0.5").r = 1 := by decide

/-- And the parsed ball really contains 1/2 — decided by the kernel itself,
    on the deployed name. -/
theorem Rig_ofDec_half_holds :
    Rig.holdsRat (mkRig 4) (Rig.ofDec (mkRig 4) "0.5") 1 2 := by
  unfold Rig.holdsRat; decide

/-- The negative decimal parses on the deployed name and contains -5/4. -/
theorem Rig_ofDec_neg_holds :
    Rig.holdsRat (mkRig 4) (Rig.ofDec (mkRig 4) "-1.25") (-5) 4 := by
  unfold Rig.holdsRat; decide

/-- The deployed splitter, kernel-decided: the exact parse of "0.5". -/
theorem splitDot_witness : _root_.splitDot "0.5" = ["0", "5"] := by decide

/-- The deployed power, kernel-decided at the referee's witness values
    (scale 4, base 3/2): e = 5 → {121, 92}. -/
theorem Rig_powPos_witness_5 :
    (Rig.powPos (mkRig 4) (Rig.ofRat (mkRig 4) 3 2) 5).m = 121 ∧
    (Rig.powPos (mkRig 4) (Rig.ofRat (mkRig 4) 3 2) 5).r = 92 := by decide

/-- The deployed ball-sqrt, kernel-decided: sqrt of the ball of 2 at
    scale 4 is {22, 4}. -/
theorem Rig_sqrt_witness_2 :
    (Rig.sqrt (mkRig 4) (Rig.ofRat (mkRig 4) 2 1)).m = 22 ∧
    (Rig.sqrt (mkRig 4) (Rig.ofRat (mkRig 4) 2 1)).r = 4 := by decide

/-- The deployed Newton sqrt, kernel-decided at the referee's own samples:
    the floor property the count machinery leans on. -/
theorem natSqrt_witness : _root_.natSqrt 10 = 3 ∧ _root_.natSqrt 101 = 10 := by decide

/-! ## Door O3c: the soundness transfer — the first soundness corollary on a
    DEPLOYED organ. The R260 conditional square law, restated on Rig.sqrt
    through the equality; when O1 pays hfsq the hypothesis drops verbatim. -/

theorem Rig_sqrt_sound_squares_of_floor (g : Rig) (a : Ball) (u q : Int)
    (hu : 0 ≤ u) (hq : q = 1)
    (h : Rig.holdsRat g a (u * u) q)
    (hEven : 2 * (g.S / 2) = g.S) (hRig : g.ONE = twoPow g.S)
    (hfsq : ∀ n : Nat,
      natSqrtF n * natSqrtF n ≤ n ∧ n < (natSqrtF n + 1) * (natSqrtF n + 1)) :
    Rig.holdsRat g (Rig.sqrt g a) u 1 := by
  rw [Rig_sqrt_eq_sqrtF]
  exact sqrtF_sound_squares_of_floor g a u q hu hq h hEven hRig hfsq

/-! ## The notary: axiom receipts (must print only the standard three:
    propext, Classical.choice, Quot.sound — or nothing at all) -/

#print axioms natSqrt_eq_natSqrtF
#print axioms natBitLen_eq_natBitLenF
#print axioms splitDot_eq_splitDotF
#print axioms isqrtI_eq_isqrtIF
#print axioms iceilSqrtI_eq_iceilSqrtIF
#print axioms Rig_sqrt_eq_sqrtF
#print axioms Rig_ofDec_eq_ofDecF
#print axioms Rig_powPos_eq_powPosF
#print axioms Rig_ofDec_half_m
#print axioms Rig_ofDec_half_r
#print axioms Rig_ofDec_half_holds
#print axioms Rig_ofDec_neg_holds
#print axioms splitDot_witness
#print axioms Rig_powPos_witness_5
#print axioms Rig_sqrt_witness_2
#print axioms natSqrt_witness
#print axioms Rig_sqrt_sound_squares_of_floor

end BallAlg2
