/-
  YangMills / DualBook / R278 — THE EXP MACHINE ROW (irreducible form)
  Target path: YangMills/DualBook/BallAlgebra20.lean

  Provenance (Gen, the 239th ask, Sun 2026-12-06, CT):
  - Baseline: C99 snapshot pin 24d05e80ad0353e01fbb5fe7c06d3bc1.
  - Egress fence standing this window (codeload/elan/objects all refused,
    ONE-PROBE EXIT taken): no local compile available; compile is owed to
    Monty, per the standing author-and-bank pattern. NOTHING is pushed to
    GitHub until Papa's word.
  - Green layer underneath: R277 at 5a73728 (BallAlgebra19, FullComposite
    18,478 jobs, 0 errors, notary 16/16, zero drift). This module imports
    that layer and adds exactly one rung.

  THE RUNG (irreducible):
  The deployed exp front door `Rig_exp_composite_real` (B17, green at
  5a73728) takes five machine rows: hRig, ht, hdom, hremm, hfuel. R278
  derives THE LAST MACHINE ROW — hremm, the exp remainder-ball midpoint
  sign — on the deployed machinery alone, and closes the capstone
  `Rig_exp_front_prime`: the exp front door now takes hRig, ht, hdom,
  hfuel ONLY. hdom (the domain guard on the input ball) stays by design:
  it is the guard against balls outside the fuel class, and the bonus
  stone `r278_dom_of_fuel` below shows exactly what it costs: any ball in
  the fuel class with S ≥ 55 discharges it for free.

  The sign chain (every link deployed-green, no new definitions, no sorry):
    0 ≤ a.r
      → 0 < (Rig.shrB g a k).r                  (A: r278_shrB_r_pos,
         rides B17's rfl `shrB_eq_fixed` + R277's `r277_floorDiv_nonneg`)
      → 0 ≤ iabs (shrB).m                       (A: r278_abs_nonneg)
      → the bit ladder preserves the pair sign  (B: r278_step_pair_nonneg,
         r278_powWalk_pair_nonneg; the deployed `step` def's own two ifs,
         mirroring B6's deployed pstep_real pattern)
      → 0 ≤ (Rig.powPos g ax e).m and .r         (B: rides B3's rfl
         `Rig_powPos_eq_powPosF` + B5's `powPosF_eq_walkList`)
      → 0 ≤ (expRemB g a k).m                    (C, D: the env ball via
         R277's add/ofInt/mul rows; the outer mul via R277's mul rows;
         the division via R277's `r277_div_mid_nonneg`, guard from
         `natFact_pos` (B6) + `mul_pos`)
  and the capstone (F) derives har from ht through the deployed trap
  (`Int.cast_nonneg.mp`), feeds the composite door, and the hremm row is
  GONE from the prime's face.

  Notary (G): 11 theorems, expected `[propext, Classical.choice,
  Quot.sound]` on every one, zero sorryAx, zero custom axioms.
-/

import Mathlib
import YangMills.DualBook.BallAlgebra19

set_option maxHeartbeats 1000000

namespace BallAlg2

/-! ## Section A: the shift's radius and the absolute midpoint -/

/-- The deployed `iabs` is `|·|` (B1), so it is nonnegative. -/
theorem r278_abs_nonneg (x : Int) : 0 ≤ iabs x := by
  rw [iabs_eq_abs]
  exact abs_nonneg x

/-- The deployed shift's radius is strictly positive on a nonnegative
input radius: the R251 repair (in place, certified by B17's rfl
`shrB_eq_fixed`) prescales the radius by the full `2^k - 1` slack before
the floor, and the floor of a nonnegative over a positive is nonnegative
(R277), so `shrI (...) k + 1 ≥ 1`. -/
theorem r278_shrB_r_pos (g : Rig) (a : Ball) (k : Nat) (har : 0 ≤ a.r) :
    0 < (Rig.shrB g a k).r := by
  have htp : (0 : Int) < twoPow k := twoPow_pos k
  rw [shrB_eq_fixed]
  show 0 < shrI (a.r + (twoPow k - 1)) k + 1
  rw [shrI]
  have h1 : (0 : Int) ≤ a.r + (twoPow k - 1) := by omega
  have h2 := r277_floorDiv_nonneg (a.r + (twoPow k - 1)) (twoPow k) htp h1
  omega

/-! ## Section B: the bit ladder preserves the pair sign -/

/-- One position of the deployed `step` (B5) preserves the four sign
components of the working pair. The deployed def's own two ifs decide
everything; every branch is R277's mul rows (`r277_mul_mid_nonneg` for the
midpoints, `r277_mul_r_pos` for the radii, its strict `2 ≤` bridged to
`0 ≤` by omega). -/
theorem r278_step_pair_nonneg (g : Rig) (e bits i : Nat) (st : Ball × Ball)
    (hRig : g.ONE = twoPow g.S)
    (h1 : 0 ≤ st.1.m) (h2 : 0 ≤ st.2.m) (h3 : 0 ≤ st.1.r) (h4 : 0 ≤ st.2.r) :
    0 ≤ (step g e bits i st).1.m ∧ 0 ≤ (step g e bits i st).2.m ∧
      0 ≤ (step g e bits i st).1.r ∧ 0 ≤ (step g e bits i st).2.r := by
  unfold step
  by_cases hbit : ((e / (2 ^ i)) % 2 == 1) = true
  · rw [if_pos hbit]
    by_cases hlast : i < bits - 1
    · rw [if_pos hlast]
      refine ⟨r277_mul_mid_nonneg g st.1 st.2 hRig h1 h2,
        r277_mul_mid_nonneg g st.2 st.2 hRig h2 h2, ?_, ?_⟩
      · have h := r277_mul_r_pos g st.1 st.2 hRig h3 h4
        dsimp only; omega
      · have h := r277_mul_r_pos g st.2 st.2 hRig h4 h4
        dsimp only; omega
    · rw [if_neg hlast]
      refine ⟨r277_mul_mid_nonneg g st.1 st.2 hRig h1 h2, h2, ?_, h4⟩
      have h := r277_mul_r_pos g st.1 st.2 hRig h3 h4
      dsimp only; omega
  · rw [if_neg hbit]
    by_cases hlast : i < bits - 1
    · rw [if_pos hlast]
      refine ⟨h1, r277_mul_mid_nonneg g st.2 st.2 hRig h2 h2, h3, ?_⟩
      have h := r277_mul_r_pos g st.2 st.2 hRig h4 h4
      dsimp only; omega
    · rw [if_neg hlast]
      exact ⟨h1, h2, h3, h4⟩

/-- The whole deployed ladder (`walkList` over `List.range n`, B5's
`walkList_range_succ` riding the induction) preserves the pair sign:
the seed pair is (`{m := g.ONE, r := 0}`, ax), nonnegative on both faces
once `g.ONE > 0` (B1's `twoPow_pos` through hRig). -/
theorem r278_powWalk_pair_nonneg (g : Rig) (ax : Ball) (e : Nat)
    (hRig : g.ONE = twoPow g.S) (ham : 0 ≤ ax.m) (har : 0 ≤ ax.r)
    (n : Nat) :
    0 ≤ (walkList g e (natBitLenF e) (List.range n) ({ m := g.ONE, r := 0 }, ax)).1.m ∧
    0 ≤ (walkList g e (natBitLenF e) (List.range n) ({ m := g.ONE, r := 0 }, ax)).2.m ∧
    0 ≤ (walkList g e (natBitLenF e) (List.range n) ({ m := g.ONE, r := 0 }, ax)).1.r ∧
    0 ≤ (walkList g e (natBitLenF e) (List.range n) ({ m := g.ONE, r := 0 }, ax)).2.r := by
  have hOne : (0 : Int) < g.ONE := by rw [hRig]; exact twoPow_pos g.S
  have hOneN : (0 : Int) ≤ g.ONE := le_of_lt hOne
  induction n with
  | zero =>
    simp only [List.range_zero, walkList, walk]
    exact ⟨hOneN, ham, le_refl 0, har⟩
  | succ n ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih
    rw [walkList_range_succ]
    exact r278_step_pair_nonneg g e (natBitLenF e) n _ hRig i1 i2 i3 i4

/-- The deployed `Rig.powPos` midpoint is nonnegative: the composite def
is `powPosF` by B3's rfl `Rig_powPos_eq_powPosF`, `powPosF` is the ladder
walk by B5's `powPosF_eq_walkList`, and the walk's first face is the
accumulated result. -/
theorem r278_powPos_mid_nonneg (g : Rig) (ax : Ball) (e : Nat)
    (hRig : g.ONE = twoPow g.S) (ham : 0 ≤ ax.m) (har : 0 ≤ ax.r) :
    0 ≤ (Rig.powPos g ax e).m := by
  obtain ⟨h1, h2, h3, h4⟩ :=
    r278_powWalk_pair_nonneg g ax e hRig ham har (natBitLenF e)
  rw [Rig_powPos_eq_powPosF, powPosF_eq_walkList]
  exact h1

/-- The deployed `Rig.powPos` radius is nonnegative: same ride, third
face of the pair. -/
theorem r278_powPos_r_nonneg (g : Rig) (ax : Ball) (e : Nat)
    (hRig : g.ONE = twoPow g.S) (ham : 0 ≤ ax.m) (har : 0 ≤ ax.r) :
    0 ≤ (Rig.powPos g ax e).r := by
  obtain ⟨h1, h2, h3, h4⟩ :=
    r278_powWalk_pair_nonneg g ax e hRig ham har (natBitLenF e)
  rw [Rig_powPos_eq_powPosF, powPosF_eq_walkList]
  exact h3

/-! ## Section C: the env ball -/

/-- The exp environment `1 + ax + ax²` has nonnegative midpoint:
R277's `r277_add_m` / `r277_ofInt_m` rows and `r277_mul_mid_nonneg`,
with omega closing the `1 * g.ONE` literal. -/
theorem r278_env_mid_nonneg (g : Rig) (ax : Ball)
    (hRig : g.ONE = twoPow g.S) (ham : 0 ≤ ax.m) :
    0 ≤ (Rig.add g (Rig.add g (Rig.ofInt g 1) ax) (Rig.mul g ax ax)).m := by
  have hOne : (0 : Int) < g.ONE := by rw [hRig]; exact twoPow_pos g.S
  have ha : 0 ≤ (Rig.add g (Rig.ofInt g 1) ax).m := by
    rw [r277_add_m, r277_ofInt_m]
    omega
  have hb : 0 ≤ (Rig.mul g ax ax).m := r277_mul_mid_nonneg g ax ax hRig ham ham
  rw [r277_add_m]
  omega

/-- The exp environment `1 + ax + ax²` has nonnegative radius: R277's
`r277_add_r` / `r277_ofInt_r` rows and `r277_mul_r_pos` (strict `2 ≤`
bridged by omega). -/
theorem r278_env_r_nonneg (g : Rig) (ax : Ball)
    (hRig : g.ONE = twoPow g.S) (har : 0 ≤ ax.r) :
    0 ≤ (Rig.add g (Rig.add g (Rig.ofInt g 1) ax) (Rig.mul g ax ax)).r := by
  have ha : 0 ≤ (Rig.add g (Rig.ofInt g 1) ax).r := by
    rw [r277_add_r, r277_ofInt_r]
    omega
  have hb : 2 ≤ (Rig.mul g ax ax).r := r277_mul_r_pos g ax ax hRig har har
  rw [r277_add_r]
  omega

/-! ## Section D: THE EXP MACHINE ROW -/

/-- THE EXP MACHINE ROW: the deployed `expRemB` (B6, verbatim body)
has nonnegative midpoint, on the deployed machinery alone. The numerator
is `powPos(shrB-lifted ball, 25) * (1 + ax + ax²)`; every factor's sign
is Sections A–C; the outer mul is R277's rows; the denominator is
`ofInt (factI 25)`, whose guard `m > r` is `natFact_pos` (B6) through
`mul_pos`; the division is R277's `r277_div_mid_nonneg`. This is the
hremm row the composite exp door used to demand — now derived. -/
theorem r278_expRemB_mid_nonneg (g : Rig) (a : Ball) (k : Nat)
    (hRig : g.ONE = twoPow g.S) (har : 0 ≤ a.r) :
    0 ≤ (expRemB g a k).m := by
  have hOne : (0 : Int) < g.ONE := by rw [hRig]; exact twoPow_pos g.S
  have hsm : 0 < (Rig.shrB g a k).r := r278_shrB_r_pos g a k har
  have hsm' : (0 : Int) ≤ (Rig.shrB g a k).r := le_of_lt hsm
  have ham : (0 : Int) ≤ iabs (Rig.shrB g a k).m := r278_abs_nonneg _
  have hpm : 0 ≤ (Rig.powPos g
      { m := iabs (Rig.shrB g a k).m, r := (Rig.shrB g a k).r } 25).m :=
    r278_powPos_mid_nonneg g
      { m := iabs (Rig.shrB g a k).m, r := (Rig.shrB g a k).r } 25 hRig ham hsm'
  have hpr : 0 ≤ (Rig.powPos g
      { m := iabs (Rig.shrB g a k).m, r := (Rig.shrB g a k).r } 25).r :=
    r278_powPos_r_nonneg g
      { m := iabs (Rig.shrB g a k).m, r := (Rig.shrB g a k).r } 25 hRig ham hsm'
  have hem : 0 ≤ (Rig.add g (Rig.add g (Rig.ofInt g 1)
      { m := iabs (Rig.shrB g a k).m, r := (Rig.shrB g a k).r })
      (Rig.mul g { m := iabs (Rig.shrB g a k).m, r := (Rig.shrB g a k).r }
        { m := iabs (Rig.shrB g a k).m, r := (Rig.shrB g a k).r })).m :=
    r278_env_mid_nonneg g
      { m := iabs (Rig.shrB g a k).m, r := (Rig.shrB g a k).r } hRig ham
  have her : 0 ≤ (Rig.add g (Rig.add g (Rig.ofInt g 1)
      { m := iabs (Rig.shrB g a k).m, r := (Rig.shrB g a k).r })
      (Rig.mul g { m := iabs (Rig.shrB g a k).m, r := (Rig.shrB g a k).r }
        { m := iabs (Rig.shrB g a k).m, r := (Rig.shrB g a k).r })).r :=
    r278_env_r_nonneg g
      { m := iabs (Rig.shrB g a k).m, r := (Rig.shrB g a k).r } hRig hsm'
  have hnm : 0 ≤ (Rig.mul g (Rig.powPos g
      { m := iabs (Rig.shrB g a k).m, r := (Rig.shrB g a k).r } 25)
      (Rig.add g (Rig.add g (Rig.ofInt g 1)
        { m := iabs (Rig.shrB g a k).m, r := (Rig.shrB g a k).r })
        (Rig.mul g { m := iabs (Rig.shrB g a k).m, r := (Rig.shrB g a k).r }
          { m := iabs (Rig.shrB g a k).m, r := (Rig.shrB g a k).r }))).m :=
    r277_mul_mid_nonneg g (Rig.powPos g
      { m := iabs (Rig.shrB g a k).m, r := (Rig.shrB g a k).r } 25)
      (Rig.add g (Rig.add g (Rig.ofInt g 1)
        { m := iabs (Rig.shrB g a k).m, r := (Rig.shrB g a k).r })
        (Rig.mul g { m := iabs (Rig.shrB g a k).m, r := (Rig.shrB g a k).r }
          { m := iabs (Rig.shrB g a k).m, r := (Rig.shrB g a k).r }))
      hRig hpm hem
  have hnr : 0 ≤ (Rig.mul g (Rig.powPos g
      { m := iabs (Rig.shrB g a k).m, r := (Rig.shrB g a k).r } 25)
      (Rig.add g (Rig.add g (Rig.ofInt g 1)
        { m := iabs (Rig.shrB g a k).m, r := (Rig.shrB g a k).r })
        (Rig.mul g { m := iabs (Rig.shrB g a k).m, r := (Rig.shrB g a k).r }
          { m := iabs (Rig.shrB g a k).m, r := (Rig.shrB g a k).r }))).r := by
    have h := r277_mul_r_pos g (Rig.powPos g
      { m := iabs (Rig.shrB g a k).m, r := (Rig.shrB g a k).r } 25)
      (Rig.add g (Rig.add g (Rig.ofInt g 1)
        { m := iabs (Rig.shrB g a k).m, r := (Rig.shrB g a k).r })
        (Rig.mul g { m := iabs (Rig.shrB g a k).m, r := (Rig.shrB g a k).r }
          { m := iabs (Rig.shrB g a k).m, r := (Rig.shrB g a k).r }))
      hRig hpr her
    omega
  have hd0 : 0 ≤ (Rig.ofInt g (factI 25)).r := by
    rw [r277_ofInt_r]
  have hf25 : (0 : Int) < factI 25 := by
    unfold factI
    exact_mod_cast natFact_pos 25
  have hguard : (Rig.ofInt g (factI 25)).m > (Rig.ofInt g (factI 25)).r := by
    rw [r277_ofInt_m, r277_ofInt_r]
    exact mul_pos hf25 hOne
  unfold expRemB
  exact r277_div_mid_nonneg g _ _ hRig hnm hnr hd0 hguard

/-! ## Section E: what hdom costs (bonus stone) -/

/-- Any ball in the fuel class with `S ≥ 55` discharges the domain guard
for free: `mag = iabs a.m + a.r` is nonnegative (Section A), so
`natAbs = toNat` and the `2 ^ 63` fuel bound crosses to the Int side;
`g.ONE * 256 = twoPow (S + 8)` by B2's `twoPow_add`, and
`2 ^ 63 ≤ 2 ^ (S + 8)` since `55 ≤ S`. -/
theorem r278_dom_of_fuel (g : Rig) (a : Ball)
    (hRig : g.ONE = twoPow g.S) (har : 0 ≤ a.r)
    (hfuel : (Rig.mag g a).natAbs < 2 ^ 63) (hS : 55 ≤ g.S) :
    ¬ (Rig.mag g a > g.ONE * 256) := by
  have him0 : (0 : Int) ≤ iabs a.m := r278_abs_nonneg a.m
  have ham0 : (0 : Int) ≤ Rig.mag g a := by
    unfold Rig.mag
    omega
  have hmag : (Rig.mag g a) < ((2 : Nat) ^ 63 : Int) := by
    have h1 : (((Rig.mag g a).natAbs : Int)) = Rig.mag g a :=
      Int.natAbs_of_nonneg ham0
    have h3 : (((Rig.mag g a).natAbs : Int)) < ((2 : Nat) ^ 63 : Int) := by
      exact_mod_cast hfuel
    omega
  have h8 : twoPow 8 = 256 := by
    unfold twoPow
    rfl
  have hO : g.ONE * 256 = twoPow (g.S + 8) := by
    rw [hRig, ← h8, ← twoPow_add]
  have hge : ((2 : Nat) ^ 63 : Int) ≤ g.ONE * 256 := by
    rw [hO]
    unfold twoPow
    exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < 2)
      (by omega : 63 ≤ g.S + 8)
  omega

/-! ## Section F: the capstone — the exp front door without hremm -/

/-- THE CAPSTONE: the exp front door in its irreducible form. The last
machine row (hremm, the exp remainder-ball midpoint sign) is derived on
the spot: `har` comes from `ht` through the deployed real-ball trap
(`Int.cast_nonneg.mp` on the radius), `hremm` is Section D instantiated
at the deployed address `imax 0 (bitLenI mag + 8 - S)` with the cast to
ℝ, and the composite door (B17, green at 5a73728) closes. The prime's
face carries hRig, ht, hdom, hfuel — hremm is gone. -/
theorem Rig_exp_front_prime (g : Rig) (a : Ball) (t : ℝ)
    (hRig : g.ONE = twoPow g.S)
    (ht : Rig.holdsReal g a t)
    (hdom : ¬ (Rig.mag g a > g.ONE * 256))
    (hfuel : (Rig.mag g a).natAbs < 2 ^ 63) :
    Rig.holdsReal g (Rig.exp g a) (Real.exp t) := by
  have hx' := ht
  unfold Rig.holdsReal at hx'
  have hr0 : (0 : ℝ) ≤ ((a.r : Int) : ℝ) := le_trans (abs_nonneg _) hx'
  have har : (0 : Int) ≤ a.r := by exact_mod_cast hr0
  have hremm : (0 : ℝ) ≤ (((expRemB g a
      ((imax 0 (((bitLenI (Rig.mag g a) : Int) + 8 - (g.S : Int)))).toNat)).m : Int) : ℝ) := by
    have hint : (0 : Int) ≤ (expRemB g a
        ((imax 0 (((bitLenI (Rig.mag g a) : Int) + 8 - (g.S : Int)))).toNat)).m :=
      r278_expRemB_mid_nonneg g a _ hRig har
    exact_mod_cast hint
  exact Rig_exp_composite_real g a t hRig ht hdom hremm hfuel

/-! ## Section G: the notary -/

#print axioms r278_abs_nonneg
#print axioms r278_shrB_r_pos
#print axioms r278_step_pair_nonneg
#print axioms r278_powWalk_pair_nonneg
#print axioms r278_powPos_mid_nonneg
#print axioms r278_powPos_r_nonneg
#print axioms r278_env_mid_nonneg
#print axioms r278_env_r_nonneg
#print axioms r278_expRemB_mid_nonneg
#print axioms r278_dom_of_fuel
#print axioms Rig_exp_front_prime

end BallAlg2
