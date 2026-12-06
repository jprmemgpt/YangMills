/-
  YangMills / DualBook / R279 — THE SIN/COS FRONT PRIME (irreducible form)
  Target path: YangMills/DualBook/BallAlgebra21.lean

  Provenance (Gen, the 240th ask, Sun 2026-12-06, CT):
  - Baseline: C99 snapshot pin 24d05e80ad0353e01fbb5fe7c06d3bc1.
  - Egress fence standing this window (codeload/elan both refused,
    ONE-PROBE EXIT taken): no local compile available; compile is owed to
    Monty, per the standing author-and-bank pattern. NOTHING is pushed to
    GitHub until Papa's word.
  - Green layer underneath: R278 at b6328c0 (BallAlgebra20, FullComposite
    18,480 jobs, 0 errors, 0 unsolved, notary 11/11 clean). This module
    imports that layer and adds exactly one rung.

  THE RUNG (irreducible):
  With exp primed (R278) and log primed (R277), the LAST machine rows
  anywhere in the four front doors are the sin/cos doors': the deployed
  doors Rig_sinWith_real' / Rig_cosWith_real' (B15, green at f4baedf's
  chain) take seven premises — hRig, hpi, hx, hred, hsinm, hcosm, ht.
  R279 derives THE LAST THREE — hsinm/hcosm (the sinRemB/cosRemB midpoint
  signs, B6) and ht (the residual scale row |x − n·π/2| ≤ 1) — on the
  deployed machinery alone, and closes the capstones Rig_sin_front_prime
  and Rig_cos_front_prime: the sin and cos front doors now take hRig,
  hpi, hx, hred ONLY. hred (the reduction-domain guard on the residual
  ball's mag) stays by design: it is the guard against angles past the
  reduction rim, exactly as exp's hdom stays by design (R278).

  The sign chain (every link deployed-green, no new definitions, nothing assumed):
    0 ≤ a.r                    (F: from hx through the deployed real trap,
                                Int.cast_nonneg.mp after le_trans
                                (abs_nonneg _) — R278's capstone pattern)
    → 0 ≤ (redR g piB a).r     (B: r279_redR_r_nonneg: redR = sub a (mul
                                (ofInt redN) redHp) by B12's own def;
                                r277_sub_r gives a.r + mul.r + 1; the mul
                                radius is ≥ 2 by R277's r277_mul_r_pos on
                                ofInt (r = 0) and redHp (r ≥ 0 by R277's
                                r277_div_r_nonneg, guard 2·ONE > 0))
    → 0 ≤ (sinRemB/cosRemB g (redR g piB a)).m
                               (C: the seed {m := iabs r.m, r := r.r} is
                                nonnegative on both faces (r278_abs_nonneg
                                + the redR radius row), so R278's
                                r278_powPos_mid_nonneg / r_nonneg carry
                                the powPos 323/322 numerator; the
                                denominator ofInt (factI 323/322) guard is
                                natFact_pos (B6) through mul_pos; the
                                division is R277's r277_div_mid_nonneg)
    → ht: |x − n·π/2| ≤ 1      (A, D, E: the residual ball holds
                                x − n·π/2 by B12's redR_real; its mag is
                                ≤ the guard bound by hred itself; the
                                guard bound ≤ ONE by r279_guard_le (the
                                Int.tdiv stone); so |tres|·ONE ≤ mag ≤ ONE
                                and |tres| ≤ 1 by r279_abs_le_one_of_mag_le)
  and the capstones (F) feed B15's doors with all three machine rows
  derived. THE SIN/COS HULL DEBT OF THE FRONT DOORS IS PAID: nothing
  assumed beyond the four honest premises.

  Notary (G): 7 theorems, expected [propext, Classical.choice, Quot.sound]
  on every one, nothing else.
-/

import Mathlib
import YangMills.DualBook.BallAlgebra20

set_option maxHeartbeats 1000000

namespace BallAlg2

/-! ## Section A: the guard bound — the Int.tdiv stone -/

/-- THE GUARD BOUND: the deployed reduction rim
`tdiv (ONE·4) 5 + shrI ONE 10` never reaches ONE. The tdiv rides the
same deployed pair R277 used for tdiv2 (Int.tdiv_add_tmod +
Int.tmod_lt, atoms under omega), the shift unfolds to the core floor
division `ONE / 1024` (shrI → floorDiv → if_pos, the twoPow 10 = 1024
literal by rfl, R278's twoPow 8 pattern), and omega closes both the
small rim (ONE ≤ 4) and the wide rim (ONE ≥ 5) against the div/mod
facts it owns natively. This is the R1 stone: the guard's arithmetic,
named and proved, not hidden. -/

theorem r279_guard_le (g : Rig) (hOne : (0 : Int) < g.ONE) :
    Int.tdiv (g.ONE * 4) 5 + shrI g.ONE 10 ≤ g.ONE := by
  rw [Int.tdiv_eq_ediv_of_nonneg (by omega : (0 : Int) ≤ g.ONE * 4)]
  have h1024 : twoPow 10 = 1024 := by
    unfold twoPow
    rfl
  have hs : shrI g.ONE 10 = g.ONE / 1024 := by
    rw [shrI, h1024]
    unfold floorDiv
    rw [if_pos (by norm_num : (0 : Int) < 1024)]
  rw [hs]
  omega

/-! ## Section B: the residual ball's radius -/

/-- The deployed residual ball redR = a − n·(π/2) has nonnegative
radius on any nonnegative input radius: r277_sub_r (rfl) makes it
a.r + mul.r + 1, the mul radius is ≥ 2 by R277's r277_mul_r_pos on
ofInt (r = 0) and redHp (r ≥ 0 by R277's r277_div_r_nonneg, its
ofInt-2 guard 2·ONE > 0 by mul_pos). -/

theorem r279_redR_r_nonneg (g : Rig) (piB a : Ball)
    (hRig : g.ONE = twoPow g.S) (har : 0 ≤ a.r) :
    0 ≤ (redR g piB a).r := by
  have hOne : (0 : Int) < g.ONE := by rw [hRig]; exact twoPow_pos g.S
  have hguard2 : (Rig.ofInt g 2).m > (Rig.ofInt g 2).r := by
    rw [r277_ofInt_m, r277_ofInt_r]
    exact mul_pos (by omega : (0 : Int) < 2) hOne
  have hpr : 0 ≤ (redHp g piB).r := by
    unfold redHp
    exact r277_div_r_nonneg g piB (Rig.ofInt g 2) hRig (by rw [r277_ofInt_r]) hguard2
  have hm0 : 0 ≤ (Rig.ofInt g (redN g piB a)).r := by
    rw [r277_ofInt_r]
  have hmulr := r277_mul_r_pos g (Rig.ofInt g (redN g piB a)) (redHp g piB)
    hRig hm0 hpr
  unfold redR
  rw [r277_sub_r]
  omega

/-! ## Section C: THE SIN/COS MACHINE ROWS -/

/-- THE SIN MACHINE ROW: the deployed sinRemB (B6, verbatim body) has
nonnegative midpoint on any ball with nonnegative radius. The numerator
powPos {m := iabs r.m, r := r.r} 323 rides R278's
r278_powPos_mid_nonneg / r278_powPos_r_nonneg on the nonnegative seed
(r278_abs_nonneg for the midpoint), the denominator ofInt (factI 323)
guard is natFact_pos (B6) through mul_pos, the division is R277's
r277_div_mid_nonneg. -/

theorem r279_sinRemB_mid_nonneg (g : Rig) (r : Ball)
    (hRig : g.ONE = twoPow g.S) (har : 0 ≤ r.r) :
    0 ≤ (sinRemB g r).m := by
  have hOne : (0 : Int) < g.ONE := by rw [hRig]; exact twoPow_pos g.S
  have ham : (0 : Int) ≤ iabs r.m := r278_abs_nonneg r.m
  have hpm : 0 ≤ (Rig.powPos g { m := iabs r.m, r := r.r } 323).m :=
    r278_powPos_mid_nonneg g { m := iabs r.m, r := r.r } 323 hRig ham har
  have hpr : 0 ≤ (Rig.powPos g { m := iabs r.m, r := r.r } 323).r :=
    r278_powPos_r_nonneg g { m := iabs r.m, r := r.r } 323 hRig ham har
  have hd0 : 0 ≤ (Rig.ofInt g (factI 323)).r := by
    rw [r277_ofInt_r]
  have hf : (0 : Int) < factI 323 := by
    unfold factI
    exact_mod_cast natFact_pos 323
  have hguard : (Rig.ofInt g (factI 323)).m > (Rig.ofInt g (factI 323)).r := by
    rw [r277_ofInt_m, r277_ofInt_r]
    exact mul_pos hf hOne
  unfold sinRemB
  exact r277_div_mid_nonneg g
    (Rig.powPos g { m := iabs r.m, r := r.r } 323)
    (Rig.ofInt g (factI 323)) hRig hpm hpr hd0 hguard

/-- THE COS MACHINE ROW: the same stone one exponent down (B6's
verbatim cosRemB body, powPos at 322, factI 322). -/

theorem r279_cosRemB_mid_nonneg (g : Rig) (r : Ball)
    (hRig : g.ONE = twoPow g.S) (har : 0 ≤ r.r) :
    0 ≤ (cosRemB g r).m := by
  have hOne : (0 : Int) < g.ONE := by rw [hRig]; exact twoPow_pos g.S
  have ham : (0 : Int) ≤ iabs r.m := r278_abs_nonneg r.m
  have hpm : 0 ≤ (Rig.powPos g { m := iabs r.m, r := r.r } 322).m :=
    r278_powPos_mid_nonneg g { m := iabs r.m, r := r.r } 322 hRig ham har
  have hpr : 0 ≤ (Rig.powPos g { m := iabs r.m, r := r.r } 322).r :=
    r278_powPos_r_nonneg g { m := iabs r.m, r := r.r } 322 hRig ham har
  have hd0 : 0 ≤ (Rig.ofInt g (factI 322)).r := by
    rw [r277_ofInt_r]
  have hf : (0 : Int) < factI 322 := by
    unfold factI
    exact_mod_cast natFact_pos 322
  have hguard : (Rig.ofInt g (factI 322)).m > (Rig.ofInt g (factI 322)).r := by
    rw [r277_ofInt_m, r277_ofInt_r]
    exact mul_pos hf hOne
  unfold cosRemB
  exact r277_div_mid_nonneg g
    (Rig.powPos g { m := iabs r.m, r := r.r } 322)
    (Rig.ofInt g (factI 322)) hRig hpm hpr hd0 hguard

/-! ## Sections D and E: the residual scale row -/

/-- THE TRAP STONE: a ball whose mag never reaches ONE traps any real
it holds within |t| ≤ 1. The triangle gives |t|·ONE ≤ r + |m|, the
iabs row makes r + |m| the mag (r277-era iabs_eq_abs + Int.cast_abs,
push_cast + ring on the mag unfold), and ONE > 0 carries the division;
the last step is by_contra + mul_lt_mul_of_pos_right. -/

theorem r279_abs_le_one_of_mag_le (g : Rig) (b : Ball) (t : ℝ)
    (hRig : g.ONE = twoPow g.S)
    (hb : Rig.holdsReal g b t)
    (hbound : Rig.mag g b ≤ g.ONE) :
    |t| ≤ 1 := by
  have hOne : (0 : Int) < g.ONE := by rw [hRig]; exact twoPow_pos g.S
  have h1R : (0 : ℝ) < (g.ONE : ℝ) := by exact_mod_cast hOne
  have hb' := hb
  unfold Rig.holdsReal at hb'
  have htri : |t * (g.ONE : ℝ)| ≤ |t * (g.ONE : ℝ) - ((b.m : Int) : ℝ)|
      + |((b.m : Int) : ℝ)| := by
    have heq : (t * (g.ONE : ℝ) - ((b.m : Int) : ℝ)) + ((b.m : Int) : ℝ)
        = t * (g.ONE : ℝ) := by ring
    have h := abs_add_le (t * (g.ONE : ℝ) - ((b.m : Int) : ℝ)) ((b.m : Int) : ℝ)
    rw [heq] at h
    exact h
  have hmi : |((b.m : Int) : ℝ)| = ((iabs b.m : Int) : ℝ) := by
    rw [iabs_eq_abs, Int.cast_abs]
  have hsum : ((b.r : Int) : ℝ) + ((iabs b.m : Int) : ℝ)
      = ((Rig.mag g b : Int) : ℝ) := by
    unfold Rig.mag
    push_cast
    ring
  have hmagR : ((Rig.mag g b : Int) : ℝ) ≤ (g.ONE : ℝ) := by exact_mod_cast hbound
  have hle : |t| * (g.ONE : ℝ) ≤ (g.ONE : ℝ) := by
    have e1 : |t| * (g.ONE : ℝ) = |t * (g.ONE : ℝ)| := by
      rw [abs_mul, abs_of_pos h1R]
    rw [e1]
    linarith [htri, hb', hmi, hsum, hmagR]
  by_contra hC
  push_neg at hC
  have hgt : (1 : ℝ) * (g.ONE : ℝ) < |t| * (g.ONE : ℝ) :=
    mul_lt_mul_of_pos_right hC h1R
  linarith

/-! ## Section F: the capstones — the sin/cos front doors primed -/

/-- THE CAPSTONE, SIN FACE: the sin front door in its irreducible form.
The three machine rows are derived on the spot: a.r from the deployed
real trap on hx, the redR radius from Section B, hsinm/hcosm from
Section C at the residual address redR g piB a, and ht from Sections
A/D/E (the residual holds x − n·(π/2) by B12's redR_real, its mag is
under the guard by hred itself, the guard is under ONE by Section A).
The prime's face carries hRig, hpi, hx, hred — hsinm, hcosm, ht gone. -/

theorem Rig_sin_front_prime (g : Rig) (piB a : Ball) (x : ℝ)
    (hRig : g.ONE = twoPow g.S)
    (hpi : Rig.holdsReal g piB Real.pi)
    (hx : Rig.holdsReal g a x)
    (hred : ¬ (Rig.mag g (redR g piB a)
      > Int.tdiv (g.ONE * 4) 5 + shrI g.ONE 10)) :
    Rig.holdsReal g (Rig.sinWith g piB a) (Real.sin x) := by
  have hOne : (0 : Int) < g.ONE := by rw [hRig]; exact twoPow_pos g.S
  have hx' := hx
  unfold Rig.holdsReal at hx'
  have hr0 : (0 : ℝ) ≤ ((a.r : Int) : ℝ) := le_trans (abs_nonneg _) hx'
  have har : (0 : Int) ≤ a.r := by exact_mod_cast hr0
  have hrr := r279_redR_r_nonneg g piB a hRig har
  have hsinm : (0 : ℝ) ≤ (((sinRemB g (redR g piB a)).m : Int) : ℝ) := by
    have hint : (0 : Int) ≤ (sinRemB g (redR g piB a)).m :=
      r279_sinRemB_mid_nonneg g (redR g piB a) hRig hrr
    exact_mod_cast hint
  have hcosm : (0 : ℝ) ≤ (((cosRemB g (redR g piB a)).m : Int) : ℝ) := by
    have hint : (0 : Int) ≤ (cosRemB g (redR g piB a)).m :=
      r279_cosRemB_mid_nonneg g (redR g piB a) hRig hrr
    exact_mod_cast hint
  have ht : |x - ((redN g piB a : Int) : ℝ) * (Real.pi / 2)| ≤ 1 := by
    have hr := redR_real g piB a x hRig hpi hx
    have hle : Rig.mag g (redR g piB a)
        ≤ Int.tdiv (g.ONE * 4) 5 + shrI g.ONE 10 := by omega
    have hB := r279_guard_le g hOne
    exact r279_abs_le_one_of_mag_le g (redR g piB a)
      (x - ((redN g piB a : Int) : ℝ) * (Real.pi / 2)) hRig hr (le_trans hle hB)
  exact Rig_sinWith_real' g piB a x hRig hpi hx hred hsinm hcosm ht

/-- THE CAPSTONE, COS FACE: the same three machine rows, the cos door
one application down. -/

theorem Rig_cos_front_prime (g : Rig) (piB a : Ball) (x : ℝ)
    (hRig : g.ONE = twoPow g.S)
    (hpi : Rig.holdsReal g piB Real.pi)
    (hx : Rig.holdsReal g a x)
    (hred : ¬ (Rig.mag g (redR g piB a)
      > Int.tdiv (g.ONE * 4) 5 + shrI g.ONE 10)) :
    Rig.holdsReal g (Rig.cosWith g piB a) (Real.cos x) := by
  have hOne : (0 : Int) < g.ONE := by rw [hRig]; exact twoPow_pos g.S
  have hx' := hx
  unfold Rig.holdsReal at hx'
  have hr0 : (0 : ℝ) ≤ ((a.r : Int) : ℝ) := le_trans (abs_nonneg _) hx'
  have har : (0 : Int) ≤ a.r := by exact_mod_cast hr0
  have hrr := r279_redR_r_nonneg g piB a hRig har
  have hsinm : (0 : ℝ) ≤ (((sinRemB g (redR g piB a)).m : Int) : ℝ) := by
    have hint : (0 : Int) ≤ (sinRemB g (redR g piB a)).m :=
      r279_sinRemB_mid_nonneg g (redR g piB a) hRig hrr
    exact_mod_cast hint
  have hcosm : (0 : ℝ) ≤ (((cosRemB g (redR g piB a)).m : Int) : ℝ) := by
    have hint : (0 : Int) ≤ (cosRemB g (redR g piB a)).m :=
      r279_cosRemB_mid_nonneg g (redR g piB a) hRig hrr
    exact_mod_cast hint
  have ht : |x - ((redN g piB a : Int) : ℝ) * (Real.pi / 2)| ≤ 1 := by
    have hr := redR_real g piB a x hRig hpi hx
    have hle : Rig.mag g (redR g piB a)
        ≤ Int.tdiv (g.ONE * 4) 5 + shrI g.ONE 10 := by omega
    have hB := r279_guard_le g hOne
    exact r279_abs_le_one_of_mag_le g (redR g piB a)
      (x - ((redN g piB a : Int) : ℝ) * (Real.pi / 2)) hRig hr (le_trans hle hB)
  exact Rig_cosWith_real' g piB a x hRig hpi hx hred hsinm hcosm ht

/-! ## Section G: the notary -/

#print axioms r279_guard_le
#print axioms r279_redR_r_nonneg
#print axioms r279_sinRemB_mid_nonneg
#print axioms r279_cosRemB_mid_nonneg
#print axioms r279_abs_le_one_of_mag_le
#print axioms Rig_sin_front_prime
#print axioms Rig_cos_front_prime

end BallAlg2
