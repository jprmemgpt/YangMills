import Mathlib
/-
R281 — THE LAST MACHINE ROWS (BallAlgebra23_R281.lean)
Target on Monty: YangMills/DualBook/BallAlgebra23.lean
Author: Gen, the 242nd ask, Sun 2026-12-06 (CT).
Baseline pin: 24d05e80ad0353e01fbb5fe7c06d3bc1 (the C99 snapshot baseline).
Green layer underneath: R280 at 4c0de92 (BallAlgebra22, FullComposite 18,484
jobs, 0 errors, 0 unsolved, notary 9/9 clean).

THE RUNG. With all five front doors primed at R277/R278/R279/R280, the
remaining reducible rows anywhere in the chain are exactly two kinds:

(1) THE GUARD ROWS ON THE PI/SIN/COS FRONTS. R280 deployed
    r280_guards_of_fuel: both mag guards (1/5 and 1/239 against
    shrI ONE 1 + shrI ONE 10) hold from S >= 1 alone. Section A
    discharges them on the pi door; Section B discharges them on the
    sin/cos composition twins (which already killed hpi at R280).
    The faces that remain are the honest fuel: the rig, the scale
    row 1 <= g.S (measured EXACTLY necessary: at S = 0 the preflight
    shows mag(1/5) = 1 > threshold 0, both guards violated), the
    caller's trap hx, and the reduction promise hred (fuel-class by
    the R278/R279 precedent, a promise about the caller's input).

(2) THE LOG FRONT'S SCALE ROW, TIGHTENED TO ITS CERTIFICATE FLOOR.
    R277 deployed Rig_log_front_prime with the scale row 8 <= g.S.
    The deployed certificate chain underneath bottoms at ONE >= 64
    (r277_zz_guard_of_bounds needs 6 <= g.S); the rows above it need
    only 1 <= S (guard) and 2 <= S (z_bounds, ofRat_third). Sections
    C and D restate the four zz/rem rows at the certificate floor
    6 <= g.S, riding the deployed stones unchanged; Section E sets
    the capstone Rig_log_front on top: Rig_log_front_real's exact
    shape with the eight machine rows GONE and the scale row at its
    floor. The numeric preflight (r281_preflight.js, 379 checks,
    0 failures) measures the STATEMENT floors honestly: hguard 1,
    hzzguard 4, hremm 0, hzz2 3, hrem2 0 - so a sharper zz-guard
    certificate could someday buy the 4-row; that analysis is named
    debt here, not attempted.

With this rung the front inventory is: log (hRig, 6 <= S, hpos, hx,
two fuel rows), exp (hRig, ht, hdom, hfuel - fuel by design), sin/cos
(hRig, 1 <= S, hx, hred - fuel by design), pi (hRig, 1 <= S). Every
other row in the five-door chain is derived on deployed-green links.

Notary (I): 8 theorems, expected [propext, Classical.choice, Quot.sound].
-/

import YangMills.DualBook.BallAlgebra22

set_option maxHeartbeats 1000000

namespace BallAlg2

/-! ## Section A — THE PI FRONT FROM FUEL: both mag guards discharged
from the scale row alone. The pi door asks only the rig and 1 <= g.S. -/

/-- THE PI FRONT: the pi door at its irreducible face. The mag guards
are fuel theorems (R280), so the caller never owes them: r280_guards_of_fuel
discharges both from S >= 1 alone, and the S = 0 preflight arm proves the
scale row exactly necessary. -/

theorem Rig_pi_front (g : Rig)
    (hRig : g.ONE = twoPow g.S)
    (hS : (1 : Nat) ≤ g.S) :
    Rig.holdsReal g (Rig.pi g) Real.pi := by
  obtain ⟨hgA, hgB⟩ := r280_guards_of_fuel g hRig hS
  exact Rig_pi_front_prime g hRig hgA hgB

/-! ## Section B — THE SIN/COS FRONTS FROM FUEL: the R280 composition
twins (hpi already killed at piB := Rig.pi g) with both mag guards
discharged. Each door asks the rig, 1 <= g.S, the caller's trap, and
the reduction promise (fuel-class by design, the R278/R279 precedent). -/

/-- THE SIN FRONT: sin at the certified pi, guards from fuel. -/

theorem Rig_sin_front (g : Rig) (a : Ball) (x : ℝ)
    (hRig : g.ONE = twoPow g.S)
    (hS : (1 : Nat) ≤ g.S)
    (hx : Rig.holdsReal g a x)
    (hred : ¬ (Rig.mag g (redR g (Rig.pi g) a)
      > Int.tdiv (g.ONE * 4) 5 + shrI g.ONE 10)) :
    Rig.holdsReal g (Rig.sinWith g (Rig.pi g) a) (Real.sin x) := by
  obtain ⟨hgA, hgB⟩ := r280_guards_of_fuel g hRig hS
  exact Rig_sin_front_prime' g a x hRig hgA hgB hx hred

/-- THE COS FRONT: the same composition one door down. -/

theorem Rig_cos_front (g : Rig) (a : Ball) (x : ℝ)
    (hRig : g.ONE = twoPow g.S)
    (hS : (1 : Nat) ≤ g.S)
    (hx : Rig.holdsReal g a x)
    (hred : ¬ (Rig.mag g (redR g (Rig.pi g) a)
      > Int.tdiv (g.ONE * 4) 5 + shrI g.ONE 10)) :
    Rig.holdsReal g (Rig.cosWith g (Rig.pi g) a) (Real.cos x) := by
  obtain ⟨hgA, hgB⟩ := r280_guards_of_fuel g hRig hS
  exact Rig_cos_front_prime' g a x hRig hgA hgB hx hred

/-! ## Section C — THE LN2 ROWS AT THE CERTIFICATE FLOOR: the two
constant rows restated at 6 <= g.S (the deployed zz_guard_of_bounds
certificate bottoms at ONE >= 64), riding the deployed stones
r277_ofRat_third (2 <= S) and r277_zz_guard_of_bounds (6 <= S)
unchanged. -/

/-- Row 4 at the floor: the ln2 constant guard, 1 - (1/3)^2. -/

theorem r281_zz2_row (g : Rig) (hRig : g.ONE = twoPow g.S)
    (hS : (6 : Nat) ≤ g.S) :
    (Rig.sub g (Rig.ofInt g 1)
        (Rig.mul g (Rig.ofRat g 1 3) (Rig.ofRat g 1 3))).m
      > (Rig.sub g (Rig.ofInt g 1)
        (Rig.mul g (Rig.ofRat g 1 3) (Rig.ofRat g 1 3))).r := by
  obtain ⟨hm1, hm3, hr1⟩ := r277_ofRat_third g hRig (by omega)
  have hOne : (0 : Int) < g.ONE := by rw [hRig]; exact twoPow_pos g.S
  have hz0 : 0 ≤ (Rig.ofRat g 1 3).m := by omega
  have hzr0 : 0 ≤ (Rig.ofRat g 1 3).r := by rw [hr1]; omega
  have hzm : 3 * (Rig.ofRat g 1 3).m ≤ g.ONE + 9 := by omega
  have hzr : 6 * (Rig.ofRat g 1 3).r ≤ g.ONE + 36 := by rw [hr1]; omega
  exact r277_zz_guard_of_bounds g (Rig.ofRat g 1 3) hRig (by omega)
    hz0 hzr0 hzm hzr

/-- Row 5 at the floor: the ln2 constant remainder row, the same chain
on z = 1/3 (the walk law, the two div laws, and the zz2 guard above). -/

theorem r281_rem2_row (g : Rig) (hRig : g.ONE = twoPow g.S)
    (hS : (6 : Nat) ≤ g.S) :
    (0 : ℝ) ≤ (((ln2RemB g).m : Int) : ℝ) := by
  have hOne : (0 : Int) < g.ONE := by rw [hRig]; exact twoPow_pos g.S
  obtain ⟨hm1, hm3, hr1⟩ := r277_ofRat_third g hRig (by omega)
  have hzz2 := r281_zz2_row g hRig hS
  have hz0 : 0 ≤ (Rig.ofRat g 1 3).m := by omega
  have hzr0 : 0 ≤ (Rig.ofRat g 1 3).r := by rw [hr1]; omega
  have hz2m : 0 ≤ (Rig.mul g (Rig.ofRat g 1 3) (Rig.ofRat g 1 3)).m :=
    r277_mul_mid_nonneg g (Rig.ofRat g 1 3) (Rig.ofRat g 1 3) hRig hz0 hz0
  have hz2r : 2 ≤ (Rig.mul g (Rig.ofRat g 1 3) (Rig.ofRat g 1 3)).r :=
    r277_mul_r_pos g (Rig.ofRat g 1 3) (Rig.ofRat g 1 3) hRig hzr0 hzr0
  have hwt : 0 ≤ (ln2Walk g).1.m :=
    r277_walk_term_mid_nonneg g (Rig.mul g (Rig.ofRat g 1 3) (Rig.ofRat g 1 3))
      (fun k => 2 * (k + 1) + 1) (fun _ => false)
      (Rig.ofRat g 1 3, Rig.ofRat g 1 3) hRig hz2m hz0 80
  have hwm : 0 ≤ (Rig.mul g (ln2Walk g).1
      (Rig.mul g (Rig.ofRat g 1 3) (Rig.ofRat g 1 3))).m :=
    r277_mul_mid_nonneg g (ln2Walk g).1
      (Rig.mul g (Rig.ofRat g 1 3) (Rig.ofRat g 1 3)) hRig hwt hz2m
  have hwr0 : 0 ≤ (ln2Walk g).1.r :=
    r277_walk_term_r_nonneg g (Rig.mul g (Rig.ofRat g 1 3) (Rig.ofRat g 1 3))
      (fun k => 2 * (k + 1) + 1) (fun _ => false)
      (Rig.ofRat g 1 3, Rig.ofRat g 1 3) hRig (by omega) hzr0 80
  have hwr : 2 ≤ (Rig.mul g (ln2Walk g).1
      (Rig.mul g (Rig.ofRat g 1 3) (Rig.ofRat g 1 3))).r :=
    r277_mul_r_pos g (ln2Walk g).1
      (Rig.mul g (Rig.ofRat g 1 3) (Rig.ofRat g 1 3)) hRig hwr0 (by omega)
  have hd1 : 0 ≤ (Rig.div g (Rig.mul g (ln2Walk g).1
      (Rig.mul g (Rig.ofRat g 1 3) (Rig.ofRat g 1 3))) (Rig.ofInt g 163)).m :=
    r277_div_mid_nonneg g _ _ hRig hwm (by omega)
      (by rw [r277_ofInt_r g 163])
      (by rw [r277_ofInt_m g 163, r277_ofInt_r g 163]; omega)
  have hd1r : 0 ≤ (Rig.div g (Rig.mul g (ln2Walk g).1
      (Rig.mul g (Rig.ofRat g 1 3) (Rig.ofRat g 1 3))) (Rig.ofInt g 163)).r :=
    r277_div_r_nonneg g _ _ hRig
      (by rw [r277_ofInt_r g 163])
      (by rw [r277_ofInt_m g 163, r277_ofInt_r g 163]; omega)
  have hsubr : 0 ≤ (Rig.sub g (Rig.ofInt g 1)
      (Rig.mul g (Rig.ofRat g 1 3) (Rig.ofRat g 1 3))).r := by
    rw [r277_sub_r, r277_ofInt_r g 1]
    omega
  have hd2 : 0 ≤ (Rig.div g (Rig.div g (Rig.mul g (ln2Walk g).1
      (Rig.mul g (Rig.ofRat g 1 3) (Rig.ofRat g 1 3))) (Rig.ofInt g 163))
      (Rig.sub g (Rig.ofInt g 1)
        (Rig.mul g (Rig.ofRat g 1 3) (Rig.ofRat g 1 3)))).m :=
    r277_div_mid_nonneg g _ _ hRig hd1 hd1r hsubr hzz2
  have hshape : (ln2RemB g).m
      = (Rig.div g (Rig.div g (Rig.mul g (ln2Walk g).1
          (Rig.mul g (Rig.ofRat g 1 3) (Rig.ofRat g 1 3))) (Rig.ofInt g 163))
        (Rig.sub g (Rig.ofInt g 1)
          (Rig.mul g (Rig.ofRat g 1 3) (Rig.ofRat g 1 3)))).m
      + (Rig.div g (Rig.div g (Rig.mul g (ln2Walk g).1
          (Rig.mul g (Rig.ofRat g 1 3) (Rig.ofRat g 1 3))) (Rig.ofInt g 163))
        (Rig.sub g (Rig.ofInt g 1)
          (Rig.mul g (Rig.ofRat g 1 3) (Rig.ofRat g 1 3)))).m := by
    unfold ln2RemB
    rw [r277_add_m]
  have hint : (0 : Int) ≤ (ln2RemB g).m := by
    rw [hshape]
    omega
  exact_mod_cast hint

/-! ## Section D — THE LNPOS ROWS AT THE CERTIFICATE FLOOR: the two
per-endpoint rows restated at 6 <= g.S, riding the deployed stones
r277_z_bounds (2 <= S), r277_zz_guard_of_bounds (6 <= S), and the
S-free walk/mul/div laws unchanged. -/

/-- Row 2 at the floor: the lnPos 1 - z^2 guard at every endpoint. -/

theorem r281_zzguard_row (g : Rig) (v : Int)
    (hRig : g.ONE = twoPow g.S) (hv : (0 : Int) < v)
    (hfuel : v.natAbs < 2 ^ 63) (hS : (6 : Nat) ≤ g.S) :
    (Rig.sub g (Rig.ofInt g 1)
        (Rig.mul g (lnPosZ g v) (lnPosZ g v))).m
      > (Rig.sub g (Rig.ofInt g 1)
        (Rig.mul g (lnPosZ g v) (lnPosZ g v))).r := by
  obtain ⟨hz0, hzm, hzr0, hzr⟩ := r277_z_bounds g v hRig hv hfuel (by omega)
  exact r277_zz_guard_of_bounds g (lnPosZ g v) hRig (by omega) hz0 hzr0 hzm hzr

/-- Row 3 at the floor: the lnPos remainder ball's midpoint is nonneg at
every endpoint - the walk law, the two div laws, and Row 2's guard,
chained on the deployed stones. -/

theorem r281_remm_row (g : Rig) (v : Int)
    (hRig : g.ONE = twoPow g.S) (hv : (0 : Int) < v)
    (hfuel : v.natAbs < 2 ^ 63) (hS : (6 : Nat) ≤ g.S) :
    (0 : ℝ) ≤ (((lnPosRemB g v).m : Int) : ℝ) := by
  have hOne : (0 : Int) < g.ONE := by rw [hRig]; exact twoPow_pos g.S
  obtain ⟨hz0, hzm, hzr0, hzr⟩ := r277_z_bounds g v hRig hv hfuel (by omega)
  have hzzg := r281_zzguard_row g v hRig hv hfuel hS
  have hz2m : 0 ≤ (Rig.mul g (lnPosZ g v) (lnPosZ g v)).m :=
    r277_mul_mid_nonneg g (lnPosZ g v) (lnPosZ g v) hRig hz0 hz0
  have hz2r : 2 ≤ (Rig.mul g (lnPosZ g v) (lnPosZ g v)).r :=
    r277_mul_r_pos g (lnPosZ g v) (lnPosZ g v) hRig hzr0 hzr0
  have hwt : 0 ≤ (lnPosWalk g v).1.m :=
    r277_walk_term_mid_nonneg g (Rig.mul g (lnPosZ g v) (lnPosZ g v))
      (fun k => 2 * (k + 1) + 1) (fun _ => false) (lnPosZ g v, lnPosZ g v)
      hRig hz2m hz0 80
  have hwm : 0 ≤ (Rig.mul g (lnPosWalk g v).1
      (Rig.mul g (lnPosZ g v) (lnPosZ g v))).m :=
    r277_mul_mid_nonneg g (lnPosWalk g v).1
      (Rig.mul g (lnPosZ g v) (lnPosZ g v)) hRig hwt hz2m
  have hwr0 : 0 ≤ (lnPosWalk g v).1.r :=
    r277_walk_term_r_nonneg g (Rig.mul g (lnPosZ g v) (lnPosZ g v))
      (fun k => 2 * (k + 1) + 1) (fun _ => false) (lnPosZ g v, lnPosZ g v)
      hRig (by omega) hzr0 80
  have hwr : 2 ≤ (Rig.mul g (lnPosWalk g v).1
      (Rig.mul g (lnPosZ g v) (lnPosZ g v))).r :=
    r277_mul_r_pos g (lnPosWalk g v).1
      (Rig.mul g (lnPosZ g v) (lnPosZ g v)) hRig hwr0 (by omega)
  have hd1 : 0 ≤ (Rig.div g (Rig.mul g (lnPosWalk g v).1
      (Rig.mul g (lnPosZ g v) (lnPosZ g v))) (Rig.ofInt g 163)).m :=
    r277_div_mid_nonneg g _ _ hRig hwm (by omega)
      (by rw [r277_ofInt_r g 163])
      (by rw [r277_ofInt_m g 163, r277_ofInt_r g 163]; omega)
  have hd1r : 0 ≤ (Rig.div g (Rig.mul g (lnPosWalk g v).1
      (Rig.mul g (lnPosZ g v) (lnPosZ g v))) (Rig.ofInt g 163)).r :=
    r277_div_r_nonneg g _ _ hRig
      (by rw [r277_ofInt_r g 163])
      (by rw [r277_ofInt_m g 163, r277_ofInt_r g 163]; omega)
  have hsubr : 0 ≤ (Rig.sub g (Rig.ofInt g 1)
      (Rig.mul g (lnPosZ g v) (lnPosZ g v))).r := by
    rw [r277_sub_r, r277_ofInt_r]
    omega
  have hd2 : 0 ≤ (Rig.div g (Rig.div g (Rig.mul g (lnPosWalk g v).1
      (Rig.mul g (lnPosZ g v) (lnPosZ g v))) (Rig.ofInt g 163))
      (Rig.sub g (Rig.ofInt g 1)
        (Rig.mul g (lnPosZ g v) (lnPosZ g v)))).m :=
    r277_div_mid_nonneg g _ _ hRig hd1 hd1r hsubr hzzg
  have hshape : (lnPosRemB g v).m
      = (Rig.div g (Rig.div g (Rig.mul g (lnPosWalk g v).1
          (Rig.mul g (lnPosZ g v) (lnPosZ g v))) (Rig.ofInt g 163))
        (Rig.sub g (Rig.ofInt g 1)
          (Rig.mul g (lnPosZ g v) (lnPosZ g v)))).m
      + (Rig.div g (Rig.div g (Rig.mul g (lnPosWalk g v).1
          (Rig.mul g (lnPosZ g v) (lnPosZ g v))) (Rig.ofInt g 163))
        (Rig.sub g (Rig.ofInt g 1)
          (Rig.mul g (lnPosZ g v) (lnPosZ g v)))).m := by
    unfold lnPosRemB
    rw [r277_add_m]
  have hint : (0 : Int) ≤ (lnPosRemB g v).m := by
    rw [hshape]
    omega
  exact_mod_cast hint

/-! ## Section E — THE LOG FRONT AT THE HONEST FLOOR: Rig_log_front_real's
exact shape with the eight machine rows derived on the spot (the guard
row deployed at 1 <= g.S, the four zz/rem rows at the certificate floor
above), the scale row stated at its floor 6 <= g.S. The honest inventory:
the rig, the scale row, the positivity promise (a promise about the
caller's input, fuel-class), the trap, and the two fuel rows. -/

/-- THE LOG FRONT: the log door at its irreducible face, the scale row at
the certificate floor. -/

theorem Rig_log_front (g : Rig) (a : Ball) (x : ℝ)
    (hRig : g.ONE = twoPow g.S) (hS : (6 : Nat) ≤ g.S)
    (hpos : a.r < a.m) (hx : Rig.holdsReal g a x)
    (hfuel_lo : (a.m - a.r).natAbs < 2 ^ 63)
    (hfuel_hi : (a.m + a.r).natAbs < 2 ^ 63) :
    Rig.holdsReal g (Rig.log g a) (Real.log x) := by
  have hvlo : (0 : Int) < a.m - a.r := by omega
  have hr0 : (0 : ℝ) ≤ ((a.r : Int) : ℝ) := le_trans (abs_nonneg _) hx
  have har : (0 : Int) ≤ a.r := by exact_mod_cast hr0
  have hvhi : (0 : Int) < a.m + a.r := by omega
  exact Rig_log_front_real g a x hRig hpos hx hfuel_lo hfuel_hi
    (r277_guard_row g (a.m - a.r) hRig hvlo hfuel_lo (by omega))
    (r281_zzguard_row g (a.m - a.r) hRig hvlo hfuel_lo hS)
    (r281_remm_row g (a.m - a.r) hRig hvlo hfuel_lo hS)
    (r277_guard_row g (a.m + a.r) hRig hvhi hfuel_hi (by omega))
    (r281_zzguard_row g (a.m + a.r) hRig hvhi hfuel_hi hS)
    (r281_remm_row g (a.m + a.r) hRig hvhi hfuel_hi hS)
    (r281_zz2_row g hRig hS)
    (r281_rem2_row g hRig hS)

/-! ## Section F — THE NOTARY: every theorem this rung sets down carries
only the three standard axioms. -/

#print axioms Rig_pi_front
#print axioms Rig_sin_front
#print axioms Rig_cos_front
#print axioms r281_zz2_row
#print axioms r281_rem2_row
#print axioms r281_zzguard_row
#print axioms r281_remm_row
#print axioms Rig_log_front

end BallAlg2
