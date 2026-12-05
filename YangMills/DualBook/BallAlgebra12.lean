/-
BallAlgebra12_R270.lean — THE FRONT DOORS (log, sin, cos)
(The Lean4 front-door layer over the deployed sqrt-door chain; the rung
pre-registered at the c2577 row of the build roadmap and chosen by gap-grep,
the R269 method, not taste: the rig's op table read end to end, every
operation grepped for a real-face door across the whole deployed chain, and
THREE front-facing names came back empty — Rig.log, Rig.sin, Rig.cos. After
this module every front-facing op in the rig has a door and the soundness
table closes END TO END: from ofInt to cos. Rig.atan already holds its door
(Rig_atan_real, deployed green); ofDec stays named honest debt behind the
partial-def wall, not this rung's business.)

WHAT THE RUNG BUILDS
  Stone 1 — the quarter-turn base laws, self-proven from six ancient
    Mathlib names (Real.sin_add, Real.cos_add, Real.sin_pi, Real.cos_pi,
    Real.sin_pi_div_two, Real.cos_pi_div_two, Real.sin_neg, Real.cos_neg):
    sin and cos at t + pi, t + pi/2, t + 3(pi/2). Zero new-series risk.
  Stone 2 — the periods: two-pi periodicity for sin and cos over the
    naturals (induction, two quarter-steps per successor) and over the
    integers (the ofNat face directly, the negative face through the odd
    reflection sin(-x) = -sin x, cos(-x) = cos x).
  Stone 3 — the quarter-turn laws: for any integer n, sin(x + n(pi/2))
    and cos(x + n(pi/2)) depend only on n % 4 — four faces per function,
    each proved by splitting n = 4(n/4) + n%4 (omega), folding the
    2(n/4)pi away with the period laws, then the base quarter-step. The
    omega does the ediv/emod bookkeeping itself: no Int.ediv_add_emod
    name in sight.
  Stone 4 — the reduction machinery mirrored in plain defs (redHp,
    redN, redR — the deployed reduceWith lets made referenceable) and the
    two bridge theorems: reduceWith_eq (guard passed: the deployed
    reduceWith IS the (quadrant, residual) pair, the R269 hdef-zeta
    precedent: unfold, dsimp the lets, split, refute, rfl) and
    reduceWith_refused (guard fired: the route to (4, refusedBall) — the
    refusal carried as its own theorem, the smallest example that still
    resists given a certificate of exactly its own resistance).
  Stone 5 — the reduction's real faces: redHp holds pi/2 (the div door
    on the certified pi, the ofInt-2 guard by omega), redR holds
    x - n(pi/2) (sub/mul/ofInt composition, the add-no-hRig signature
    law respected; mul carries hRig).
  Stone 6 — THE FOUR-ARM DOORS: Rig_sinWith_real and Rig_cosWith_real,
    hull-hypothesis at the reduced residual (the R260 pattern): the
    deployed sinWith/cosWith unfold, reduceWith_eq rewrites the match
    scrutinee to the pair, dsimp iota-reduces the pair match, the
    quadrant is decided by an omega-proved four-way disjunction, and
    each arm composes the deployed-green Taylor door
    (Rig_sinTaylor_real / Rig_cosTaylor_real) with its quarter-turn law.
  Stone 7 — the Machin pi certificate: Rig_piMachin_real — the deployed
    Rig.pi is the Machin machine (16 atan(1/5) - 4 atan(1/239)), a
    different machine from B7's piCert (4 atan(1)); both trap pi. The
    two atan doors (deployed green, hulls carried at both sites) plus
    five add/sub compositions carry the tower, and the MACHIN IDENTITY
    ITSELF rides as the one named hypothesis (hMachin) — honest debt on
    the table, priced for a compile window, never smoothed: the two
    co-certified pi-machines disagree in every digit of their balls and
    both hold the same real.
  Stone 8 — THE SIN AND COS FRONT DOORS: Rig.sin_real and Rig.cos_real
    (dot style, the Rig.sqrt_real precedent — the underscore name
    Rig_log_real is already deployed in BallAlgebra7 as the scalar lnPos
    door): sinWith/cosWith at piB := Rig.pi g, the Machin certificate
    supplying hpi.
  Stone 9 — THE LOG FRONT DOOR: Rig.log_real — the deployed Rig.log
    unfolds to the strict-positivity refusal (if_neg by omega from
    hpos) and the midpoint wrap {tdiv2 (loB + hiB), tdiv2 (hiB - loB)
    + 2}; the two endpoint lnPos doors (B6's Rig_lnPos_real, its full
    hull inventory carried verbatim at v = a.m - a.r and v = a.m + a.r,
    mu free as the caller's certificate); log monotone
    (Real.log_le_log); and the wrap closed by R269's own tdiv2_mid_real
    — already green in production at fc0cae4. The risk-retirement law:
    the midpoint wrap is proven, only instantiated.
  Stone 10 — the honest witnesses: the two kernel-decided log refusals
    (the zero ball and the negative ball route to refusedBall by rfl —
    the ite's true branch never touches the partial loops), and the two
    refused-route routings (sinWith's fourth arm is the negated
    cosTaylor of the refused ball; cosWith's fourth arm is the sinTaylor
    of the refused ball — both by iota after reduceWith_refused). The
    rig-loop numeric witnesses are dead by the partial wall (div's forIn
    inside every sinWith/cosWith/log site), and this module says so.

PROVENANCE
  Built on the C99 engine pin 24d05e80ad0353e01fbb5fe7c06d3bc1, authored
  at the egress fence (codeload 403, elan 403, one probe, one-probe exit,
  the ninth fenced window, probed 2026-12-05 20:39:21Z): author-and-bank,
  compile owed to Monty (the R251-R269 pattern). This module imports the
  fc0cae4-green chain (BallAlgebra11 pulls 10, 9, 8, 7, 6, 5, 4, 3, 2 and
  the harness) and composes its deployed-green laws verbatim, by their
  deployed names:

    Rig.holdsReal, Rig.ofInt_real, Rig.ofRat_real, Rig.add_real,
    Rig.neg_real, Rig.sub_real, Rig.mul_real, Rig.div_real,
    Rig_atan_real, Rig_sinTaylor_real, Rig_cosTaylor_real,
    Rig_lnPos_real (BallAlgebra6, R264, deployed f4baedf);
    Rig_pi_real (BallAlgebra7, R265, not instantiated here — Rig.pi is
      the Machin machine, composed directly from Rig_atan_real);
    tdiv2_mid_real (BallAlgebra11, R269, Monty-green fc0cae4 — the log
      door's closer, the risk retired before it was born);
    twoPow_pos, tdiv2, shrI, iabs, floorDiv, refusedBall, mkRig,
    genSumVal, genTermVal, factI, sinRemB, cosRemB, atanRemB, lnPosM,
    lnPosZ, lnPosRemB, lnPosE, ln2RemB (the harness and BallAlgebra2/6).

  New Mathlib surface (each named with its fallback in the run card):
  Real.sin_add, Real.cos_add, Real.sin_pi, Real.cos_pi,
  Real.sin_pi_div_two, Real.cos_pi_div_two, Real.sin_neg, Real.cos_neg
  (all ancient); Real.log_le_log (the one new monotonicity name);
  div_le_iff₀ / le_div_iff₀ / div_pos (house-green at B6:468);
  abs_le, mul_le_mul_of_nonneg_right, lt_of_lt_of_le (ancient); and the
  omega tactic's own knowledge of Int % and Int.toNat.

  The hMachin hypothesis (16 atan(1/5) - 4 atan(1/239) = pi) is the
  module's one named analysis debt: ~30-60 lines of tan arithmetic
  (tan_add, arctan_tan, quadrant bounds) that a compile window should
  pay; every other stone is self-proven or composition.
-/
import Mathlib
import YangMills.DualBook.BallAlgebra11

namespace BallAlg2

/-! ## Stone 1: the quarter-turn base laws (six ancient names, no series) -/

/-- The half-turn: sin(t + pi) = -sin t, from the angle-sum and the
one-step pi values. -/

theorem sin_add_pi (t : ℝ) : Real.sin (t + Real.pi) = -Real.sin t := by
  rw [Real.sin_add, Real.sin_pi, Real.cos_pi]
  ring

/-- The half-turn for cos. -/
theorem cos_add_pi (t : ℝ) : Real.cos (t + Real.pi) = -Real.cos t := by
  rw [Real.cos_add, Real.sin_pi, Real.cos_pi]
  ring

/-- The quarter-turn: sin(t + pi/2) = cos t. -/
theorem sin_add_half_pi (t : ℝ) :
    Real.sin (t + Real.pi / 2) = Real.cos t := by
  rw [Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two]
  ring

/-- The quarter-turn for cos: cos(t + pi/2) = -sin t. -/
theorem cos_add_half_pi (t : ℝ) :
    Real.cos (t + Real.pi / 2) = -Real.sin t := by
  rw [Real.cos_add, Real.sin_pi_div_two, Real.cos_pi_div_two]
  ring

/-- The three-quarter turn: sin(t + 3(pi/2)) = -cos t, two base steps. -/
theorem sin_add_three_half_pi (t : ℝ) :
    Real.sin (t + 3 * (Real.pi / 2)) = -Real.cos t := by
  have h : t + 3 * (Real.pi / 2) = (t + Real.pi / 2) + Real.pi := by ring
  rw [h, sin_add_pi, sin_add_half_pi]

/-- The three-quarter turn for cos: cos(t + 3(pi/2)) = sin t. -/
theorem cos_add_three_half_pi (t : ℝ) :
    Real.cos (t + 3 * (Real.pi / 2)) = Real.sin t := by
  have h : t + 3 * (Real.pi / 2) = (t + Real.pi / 2) + Real.pi := by ring
  rw [h, cos_add_pi, cos_add_half_pi]
  ring

/-! ## Stone 2: the two-pi periods (Nat by induction, Int by the odd face) -/

/-- The two-pi period for sin over the naturals: each successor pays two
half-turns. -/
theorem sin_period_nat (m : Nat) (v : ℝ) :
    Real.sin (v + 2 * (m : ℝ) * Real.pi) = Real.sin v := by
  induction m with
  | zero => simp
  | succ k ih =>
    have h : v + 2 * ((k + 1 : ℕ) : ℝ) * Real.pi
        = ((v + 2 * (k : ℝ) * Real.pi) + Real.pi) + Real.pi := by
      push_cast
      ring
    rw [h, sin_add_pi, sin_add_pi, ih]
    ring

/-- The two-pi period for cos over the naturals. -/
theorem cos_period_nat (m : Nat) (v : ℝ) :
    Real.cos (v + 2 * (m : ℝ) * Real.pi) = Real.cos v := by
  induction m with
  | zero => simp
  | succ k ih =>
    have h : v + 2 * ((k + 1 : ℕ) : ℝ) * Real.pi
        = ((v + 2 * (k : ℝ) * Real.pi) + Real.pi) + Real.pi := by
      push_cast
      ring
    rw [h, cos_add_pi, cos_add_pi, ih]
    ring

/-- The two-pi period for sin over the integers: the nonnegative face is
the Nat period; the negative face folds through the odd reflection. -/
theorem sin_period_int (w : Int) (v : ℝ) :
    Real.sin (v + 2 * (w : ℝ) * Real.pi) = Real.sin v := by
  cases w with
  | ofNat m =>
    have hc : ((Int.ofNat m : Int) : ℝ) = ((m : ℕ) : ℝ) := by simp
    rw [hc]
    exact sin_period_nat m v
  | negSucc m =>
    have hc : ((Int.negSucc m : Int) : ℝ) = -(((m : ℕ) + 1 : ℝ)) := by
      push_cast
      ring
    rw [hc]
    have hfold : v + 2 * (-(((m : ℕ) + 1 : ℝ))) * Real.pi
        = -(((-v) + 2 * (((m : ℕ) + 1 : ℝ)) * Real.pi)) := by ring
    have hp := sin_period_nat (m + 1) (-v)
    have hcast : (((m + 1 : ℕ)) : ℝ) = (((m : ℕ) + 1 : ℝ)) := by
      push_cast
      ring
    rw [hcast] at hp
    rw [hfold, Real.sin_neg, hp, Real.sin_neg]
    ring

/-- The two-pi period for cos over the integers: cos is even, so the
negative face needs no final sign fix. -/
theorem cos_period_int (w : Int) (v : ℝ) :
    Real.cos (v + 2 * (w : ℝ) * Real.pi) = Real.cos v := by
  cases w with
  | ofNat m =>
    have hc : ((Int.ofNat m : Int) : ℝ) = ((m : ℕ) : ℝ) := by simp
    rw [hc]
    exact cos_period_nat m v
  | negSucc m =>
    have hc : ((Int.negSucc m : Int) : ℝ) = -(((m : ℕ) + 1 : ℝ)) := by
      push_cast
      ring
    rw [hc]
    have hfold : v + 2 * (-(((m : ℕ) + 1 : ℝ))) * Real.pi
        = -(((-v) + 2 * (((m : ℕ) + 1 : ℝ)) * Real.pi)) := by ring
    have hp := cos_period_nat (m + 1) (-v)
    have hcast : (((m + 1 : ℕ)) : ℝ) = (((m : ℕ) + 1 : ℝ)) := by
      push_cast
      ring
    rw [hcast] at hp
    rw [hfold, Real.cos_neg, hp, Real.cos_neg]

/-! ## Stone 3: the quarter-turn laws — everything is n % 4

For any integer n the folded angle x + n(pi/2) lands on one of four
faces; the split n = 4(n/4) + n % 4 is omega's own bookkeeping, the
2(n/4)pi folds away by the Int period, and the residue is one base
quarter-step. -/

/-- Quadrant 0: the identity face. -/
theorem quarterTurn_sin_zero (n : Int) (u : ℝ) (h : n % 4 = 0) :
    Real.sin (u + (n : ℝ) * (Real.pi / 2)) = Real.sin u := by
  have hc : ((n : ℝ)) = ((n % 4 : Int) : ℝ) + 4 * ((n / 4 : Int) : ℝ) := by
    have hd : 4 * ((n / 4 : Int)) + n % 4 = n := by omega
    have hd' : ((4 * ((n / 4 : Int)) + n % 4 : Int) : ℝ) = (n : ℝ) := by
      exact_mod_cast hd
    push_cast at hd'
    linarith
  have hsplit : u + (n : ℝ) * (Real.pi / 2)
      = (u + ((n % 4 : Int) : ℝ) * (Real.pi / 2))
        + 2 * ((n / 4 : Int) : ℝ) * Real.pi := by
    rw [hc]
    ring
  rw [hsplit, sin_period_int, h]
  have h0 : ((0 : Int) : ℝ) * (Real.pi / 2) = 0 := by push_cast; ring
  rw [h0, add_zero]

/-- Quadrant 1: the cos face. -/
theorem quarterTurn_sin_one (n : Int) (u : ℝ) (h : n % 4 = 1) :
    Real.sin (u + (n : ℝ) * (Real.pi / 2)) = Real.cos u := by
  have hc : ((n : ℝ)) = ((n % 4 : Int) : ℝ) + 4 * ((n / 4 : Int) : ℝ) := by
    have hd : 4 * ((n / 4 : Int)) + n % 4 = n := by omega
    have hd' : ((4 * ((n / 4 : Int)) + n % 4 : Int) : ℝ) = (n : ℝ) := by
      exact_mod_cast hd
    push_cast at hd'
    linarith
  have hsplit : u + (n : ℝ) * (Real.pi / 2)
      = (u + ((n % 4 : Int) : ℝ) * (Real.pi / 2))
        + 2 * ((n / 4 : Int) : ℝ) * Real.pi := by
    rw [hc]
    ring
  rw [hsplit, sin_period_int, h]
  have h1 : ((1 : Int) : ℝ) * (Real.pi / 2) = Real.pi / 2 := by
    push_cast
    ring
  rw [h1]
  exact sin_add_half_pi u

/-- Quadrant 2: the negated sin face. -/
theorem quarterTurn_sin_two (n : Int) (u : ℝ) (h : n % 4 = 2) :
    Real.sin (u + (n : ℝ) * (Real.pi / 2)) = -Real.sin u := by
  have hc : ((n : ℝ)) = ((n % 4 : Int) : ℝ) + 4 * ((n / 4 : Int) : ℝ) := by
    have hd : 4 * ((n / 4 : Int)) + n % 4 = n := by omega
    have hd' : ((4 * ((n / 4 : Int)) + n % 4 : Int) : ℝ) = (n : ℝ) := by
      exact_mod_cast hd
    push_cast at hd'
    linarith
  have hsplit : u + (n : ℝ) * (Real.pi / 2)
      = (u + ((n % 4 : Int) : ℝ) * (Real.pi / 2))
        + 2 * ((n / 4 : Int) : ℝ) * Real.pi := by
    rw [hc]
    ring
  rw [hsplit, sin_period_int, h]
  have h2 : ((2 : Int) : ℝ) * (Real.pi / 2) = Real.pi := by push_cast; ring
  rw [h2]
  exact sin_add_pi u

/-- Quadrant 3: the negated cos face. -/
theorem quarterTurn_sin_three (n : Int) (u : ℝ) (h : n % 4 = 3) :
    Real.sin (u + (n : ℝ) * (Real.pi / 2)) = -Real.cos u := by
  have hc : ((n : ℝ)) = ((n % 4 : Int) : ℝ) + 4 * ((n / 4 : Int) : ℝ) := by
    have hd : 4 * ((n / 4 : Int)) + n % 4 = n := by omega
    have hd' : ((4 * ((n / 4 : Int)) + n % 4 : Int) : ℝ) = (n : ℝ) := by
      exact_mod_cast hd
    push_cast at hd'
    linarith
  have hsplit : u + (n : ℝ) * (Real.pi / 2)
      = (u + ((n % 4 : Int) : ℝ) * (Real.pi / 2))
        + 2 * ((n / 4 : Int) : ℝ) * Real.pi := by
    rw [hc]
    ring
  rw [hsplit, sin_period_int, h]
  have h3 : ((3 : Int) : ℝ) * (Real.pi / 2) = 3 * (Real.pi / 2) := by
    push_cast
    ring
  rw [h3]
  exact sin_add_three_half_pi u

/-- Quadrant 0 for cos: the identity face. -/
theorem quarterTurn_cos_zero (n : Int) (u : ℝ) (h : n % 4 = 0) :
    Real.cos (u + (n : ℝ) * (Real.pi / 2)) = Real.cos u := by
  have hc : ((n : ℝ)) = ((n % 4 : Int) : ℝ) + 4 * ((n / 4 : Int) : ℝ) := by
    have hd : 4 * ((n / 4 : Int)) + n % 4 = n := by omega
    have hd' : ((4 * ((n / 4 : Int)) + n % 4 : Int) : ℝ) = (n : ℝ) := by
      exact_mod_cast hd
    push_cast at hd'
    linarith
  have hsplit : u + (n : ℝ) * (Real.pi / 2)
      = (u + ((n % 4 : Int) : ℝ) * (Real.pi / 2))
        + 2 * ((n / 4 : Int) : ℝ) * Real.pi := by
    rw [hc]
    ring
  rw [hsplit, cos_period_int, h]
  have h0 : ((0 : Int) : ℝ) * (Real.pi / 2) = 0 := by push_cast; ring
  rw [h0, add_zero]

/-- Quadrant 1 for cos: the negated sin face. -/
theorem quarterTurn_cos_one (n : Int) (u : ℝ) (h : n % 4 = 1) :
    Real.cos (u + (n : ℝ) * (Real.pi / 2)) = -Real.sin u := by
  have hc : ((n : ℝ)) = ((n % 4 : Int) : ℝ) + 4 * ((n / 4 : Int) : ℝ) := by
    have hd : 4 * ((n / 4 : Int)) + n % 4 = n := by omega
    have hd' : ((4 * ((n / 4 : Int)) + n % 4 : Int) : ℝ) = (n : ℝ) := by
      exact_mod_cast hd
    push_cast at hd'
    linarith
  have hsplit : u + (n : ℝ) * (Real.pi / 2)
      = (u + ((n % 4 : Int) : ℝ) * (Real.pi / 2))
        + 2 * ((n / 4 : Int) : ℝ) * Real.pi := by
    rw [hc]
    ring
  rw [hsplit, cos_period_int, h]
  have h1 : ((1 : Int) : ℝ) * (Real.pi / 2) = Real.pi / 2 := by
    push_cast
    ring
  rw [h1]
  exact cos_add_half_pi u

/-- Quadrant 2 for cos: the negated cos face. -/
theorem quarterTurn_cos_two (n : Int) (u : ℝ) (h : n % 4 = 2) :
    Real.cos (u + (n : ℝ) * (Real.pi / 2)) = -Real.cos u := by
  have hc : ((n : ℝ)) = ((n % 4 : Int) : ℝ) + 4 * ((n / 4 : Int) : ℝ) := by
    have hd : 4 * ((n / 4 : Int)) + n % 4 = n := by omega
    have hd' : ((4 * ((n / 4 : Int)) + n % 4 : Int) : ℝ) = (n : ℝ) := by
      exact_mod_cast hd
    push_cast at hd'
    linarith
  have hsplit : u + (n : ℝ) * (Real.pi / 2)
      = (u + ((n % 4 : Int) : ℝ) * (Real.pi / 2))
        + 2 * ((n / 4 : Int) : ℝ) * Real.pi := by
    rw [hc]
    ring
  rw [hsplit, cos_period_int, h]
  have h2 : ((2 : Int) : ℝ) * (Real.pi / 2) = Real.pi := by push_cast; ring
  rw [h2]
  exact cos_add_pi u

/-- Quadrant 3 for cos: the sin face. -/
theorem quarterTurn_cos_three (n : Int) (u : ℝ) (h : n % 4 = 3) :
    Real.cos (u + (n : ℝ) * (Real.pi / 2)) = Real.sin u := by
  have hc : ((n : ℝ)) = ((n % 4 : Int) : ℝ) + 4 * ((n / 4 : Int) : ℝ) := by
    have hd : 4 * ((n / 4 : Int)) + n % 4 = n := by omega
    have hd' : ((4 * ((n / 4 : Int)) + n % 4 : Int) : ℝ) = (n : ℝ) := by
      exact_mod_cast hd
    push_cast at hd'
    linarith
  have hsplit : u + (n : ℝ) * (Real.pi / 2)
      = (u + ((n % 4 : Int) : ℝ) * (Real.pi / 2))
        + 2 * ((n / 4 : Int) : ℝ) * Real.pi := by
    rw [hc]
    ring
  rw [hsplit, cos_period_int, h]
  have h3 : ((3 : Int) : ℝ) * (Real.pi / 2) = 3 * (Real.pi / 2) := by
    push_cast
    ring
  rw [h3]
  exact cos_add_three_half_pi u

/-! ## Stone 4: the reduction machinery — the deployed lets made
referenceable, and the bridge theorems that give reduceWith its two
honest shapes (the pair under the guard, the refusal past it). -/

/-- The half-pi ball of the reduction: the certified pi halved. -/
def redHp (g : Rig) (piB : Ball) : Ball := Rig.div g piB (Rig.ofInt g 2)

/-- The reduction count: the deployed let n, the integer multiple of
pi/2 carried by the fold. -/
def redN (g : Rig) (piB : Ball) (a : Ball) : Int :=
  shrI ((Rig.div g a (redHp g piB)).m + shrI g.ONE 1) g.S

/-- The residual ball: the deployed let r, a minus the folded multiple. -/
def redR (g : Rig) (piB : Ball) (a : Ball) : Ball :=
  Rig.sub g a (Rig.mul g (Rig.ofInt g (redN g piB a)) (redHp g piB))

/-- THE BRIDGE (the R269 hdef-zeta precedent): under the passed guard
the deployed reduceWith IS the (quadrant, residual) pair. The refused
branch contradicts the guard hypothesis; the taken branch is the lets
zeta-reduced, closed by rfl. -/
theorem reduceWith_eq (g : Rig) (piB a : Ball)
    (hred : ¬ (Rig.mag g (redR g piB a)
      > Int.tdiv (g.ONE * 4) 5 + shrI g.ONE 10)) :
    Rig.reduceWith g piB a
      = (((redN g piB a) % 4).toNat, redR g piB a) := by
  unfold redR redN redHp at hred
  unfold Rig.reduceWith redR redN redHp
  dsimp only
  split
  · next h => exact absurd h hred
  · rfl

/-- THE REFUSAL IS A THEOREM: past the rim the deployed reduceWith
hands back exactly (4, refusedBall) — the guard's boundary named and
proved, not hidden. -/
theorem reduceWith_refused (g : Rig) (piB a : Ball)
    (hbad : Rig.mag g (redR g piB a)
      > Int.tdiv (g.ONE * 4) 5 + shrI g.ONE 10) :
    Rig.reduceWith g piB a = (4, refusedBall) := by
  unfold redR redN redHp at hbad
  unfold Rig.reduceWith
  dsimp only
  rw [if_pos hbad]

/-! ## Stone 5: the reduction's real faces -/

/-- The halved certified pi holds pi/2: the div door on the pi
certificate, the ofInt-2 divisor guard by omega. -/
theorem redHp_real (g : Rig) (piB : Ball)
    (hRig : g.ONE = twoPow g.S)
    (hpi : Rig.holdsReal g piB Real.pi) :
    Rig.holdsReal g (redHp g piB) (Real.pi / 2) := by
  have hguard : (Rig.ofInt g 2).m > (Rig.ofInt g 2).r := by
    unfold Rig.ofInt
    dsimp only
    have h : (0 : Int) < g.ONE := by rw [hRig]; exact twoPow_pos g.S
    omega
  unfold redHp
  exact Rig.div_real g piB (Rig.ofInt g 2) Real.pi (2 : ℝ) hRig hpi
    (Rig.ofInt_real g 2) hguard

/-- The residual holds x - n(pi/2): pure sub/mul/ofInt composition on
the pi certificate. -/
theorem redR_real (g : Rig) (piB a : Ball) (x : ℝ)
    (hRig : g.ONE = twoPow g.S)
    (hpi : Rig.holdsReal g piB Real.pi)
    (hx : Rig.holdsReal g a x) :
    Rig.holdsReal g (redR g piB a)
      (x - ((redN g piB a : Int) : ℝ) * (Real.pi / 2)) := by
  have hb := Rig.mul_real g (Rig.ofInt g (redN g piB a)) (redHp g piB)
    ((redN g piB a : Int) : ℝ) (Real.pi / 2) hRig
    (Rig.ofInt_real g (redN g piB a)) (redHp_real g piB hRig hpi)
  unfold redR
  exact Rig.sub_real g a
    (Rig.mul g (Rig.ofInt g (redN g piB a)) (redHp g piB)) x
    (((redN g piB a : Int) : ℝ) * (Real.pi / 2)) hx hb

/-! ## Stone 6: THE FOUR-ARM DOORS — the deployed sinWith and cosWith
hold sin x and cos x for ANY real x: the fold reduces the angle to the
certified window, the quadrant law carries the face, the deployed
Taylor doors answer the residual. The hulls are named hypotheses (the
R260 pattern): the series certificates are the caller's to bring. -/

/-- THE SINWITH DOOR: under the passed reduction guard, with the sin and
cos series hulls at the reduced residual, the deployed sinWith traps
sin x for any x the ball a traps. -/
theorem Rig_sinWith_real (g : Rig) (piB a : Ball) (x : ℝ)
    (hRig : g.ONE = twoPow g.S)
    (hpi : Rig.holdsReal g piB Real.pi)
    (hx : Rig.holdsReal g a x)
    (hred : ¬ (Rig.mag g (redR g piB a)
      > Int.tdiv (g.ONE * 4) 5 + shrI g.ONE 10))
    (hsinm : (0 : ℝ) ≤ (((sinRemB g (redR g piB a)).m : Int) : ℝ))
    (hcosm : (0 : ℝ) ≤ (((cosRemB g (redR g piB a)).m : Int) : ℝ))
    (hsin : |Real.sin (x - ((redN g piB a : Int) : ℝ) * (Real.pi / 2))
        - genSumVal ((x - ((redN g piB a : Int) : ℝ) * (Real.pi / 2))
              * (x - ((redN g piB a : Int) : ℝ) * (Real.pi / 2)))
            (x - ((redN g piB a : Int) : ℝ) * (Real.pi / 2))
            (x - ((redN g piB a : Int) : ℝ) * (Real.pi / 2))
            (fun n => factI (2 * (n + 1) + 1)) (fun n => n % 2 == 0) 160|
      ≤ |x - ((redN g piB a : Int) : ℝ) * (Real.pi / 2)| ^ 323
        / (factI 323 : ℝ))
    (hcos : |Real.cos (x - ((redN g piB a : Int) : ℝ) * (Real.pi / 2))
        - genSumVal ((x - ((redN g piB a : Int) : ℝ) * (Real.pi / 2))
              * (x - ((redN g piB a : Int) : ℝ) * (Real.pi / 2)))
            (1 : ℝ) (1 : ℝ)
            (fun n => factI (2 * (n + 1))) (fun n => n % 2 == 0) 160|
      ≤ |x - ((redN g piB a : Int) : ℝ) * (Real.pi / 2)| ^ 322
        / (factI 322 : ℝ)) :
    Rig.holdsReal g (Rig.sinWith g piB a) (Real.sin x) := by
  have hr := redR_real g piB a x hRig hpi hx
  set tres : ℝ :=
    x - ((redN g piB a : Int) : ℝ) * (Real.pi / 2) with htres
  have hxs : tres + ((redN g piB a : Int) : ℝ) * (Real.pi / 2) = x := by
    rw [htres]
    ring
  unfold Rig.sinWith
  rw [reduceWith_eq g piB a hred]
  dsimp only
  have hk : ((redN g piB a) % 4).toNat = 0
      ∨ ((redN g piB a) % 4).toNat = 1
      ∨ ((redN g piB a) % 4).toNat = 2
      ∨ ((redN g piB a) % 4).toNat = 3 := by omega
  rcases hk with hk | hk | hk | hk
  · rw [hk]
    have e0 : (redN g piB a) % 4 = 0 := by omega
    have hst := Rig_sinTaylor_real g (redR g piB a) tres hRig hr hsinm hsin
    have hq : Real.sin x = Real.sin tres := by
      rw [← hxs, quarterTurn_sin_zero (redN g piB a) tres e0]
    rw [hq]
    exact hst
  · rw [hk]
    have e1 : (redN g piB a) % 4 = 1 := by omega
    have hct := Rig_cosTaylor_real g (redR g piB a) tres hRig hr hcosm hcos
    have hq : Real.sin x = Real.cos tres := by
      rw [← hxs, quarterTurn_sin_one (redN g piB a) tres e1]
    rw [hq]
    exact hct
  · rw [hk]
    have e2 : (redN g piB a) % 4 = 2 := by omega
    have hst := Rig_sinTaylor_real g (redR g piB a) tres hRig hr hsinm hsin
    have hneg := Rig.neg_real g (Rig.sinTaylor g (redR g piB a))
      (Real.sin tres) hst
    have hq : Real.sin x = -(Real.sin tres) := by
      rw [← hxs, quarterTurn_sin_two (redN g piB a) tres e2]
    rw [← hq] at hneg
    exact hneg
  · rw [hk]
    have e3 : (redN g piB a) % 4 = 3 := by omega
    have hct := Rig_cosTaylor_real g (redR g piB a) tres hRig hr hcosm hcos
    have hneg := Rig.neg_real g (Rig.cosTaylor g (redR g piB a))
      (Real.cos tres) hct
    have hq : Real.sin x = -(Real.cos tres) := by
      rw [← hxs, quarterTurn_sin_three (redN g piB a) tres e3]
    rw [← hq] at hneg
    exact hneg

/-- THE COSWITH DOOR: the cos twin, arms in the deployed order (cos,
negated sin, negated cos, sin). -/
theorem Rig_cosWith_real (g : Rig) (piB a : Ball) (x : ℝ)
    (hRig : g.ONE = twoPow g.S)
    (hpi : Rig.holdsReal g piB Real.pi)
    (hx : Rig.holdsReal g a x)
    (hred : ¬ (Rig.mag g (redR g piB a)
      > Int.tdiv (g.ONE * 4) 5 + shrI g.ONE 10))
    (hsinm : (0 : ℝ) ≤ (((sinRemB g (redR g piB a)).m : Int) : ℝ))
    (hcosm : (0 : ℝ) ≤ (((cosRemB g (redR g piB a)).m : Int) : ℝ))
    (hsin : |Real.sin (x - ((redN g piB a : Int) : ℝ) * (Real.pi / 2))
        - genSumVal ((x - ((redN g piB a : Int) : ℝ) * (Real.pi / 2))
              * (x - ((redN g piB a : Int) : ℝ) * (Real.pi / 2)))
            (x - ((redN g piB a : Int) : ℝ) * (Real.pi / 2))
            (x - ((redN g piB a : Int) : ℝ) * (Real.pi / 2))
            (fun n => factI (2 * (n + 1) + 1)) (fun n => n % 2 == 0) 160|
      ≤ |x - ((redN g piB a : Int) : ℝ) * (Real.pi / 2)| ^ 323
        / (factI 323 : ℝ))
    (hcos : |Real.cos (x - ((redN g piB a : Int) : ℝ) * (Real.pi / 2))
        - genSumVal ((x - ((redN g piB a : Int) : ℝ) * (Real.pi / 2))
              * (x - ((redN g piB a : Int) : ℝ) * (Real.pi / 2)))
            (1 : ℝ) (1 : ℝ)
            (fun n => factI (2 * (n + 1))) (fun n => n % 2 == 0) 160|
      ≤ |x - ((redN g piB a : Int) : ℝ) * (Real.pi / 2)| ^ 322
        / (factI 322 : ℝ)) :
    Rig.holdsReal g (Rig.cosWith g piB a) (Real.cos x) := by
  have hr := redR_real g piB a x hRig hpi hx
  set tres : ℝ :=
    x - ((redN g piB a : Int) : ℝ) * (Real.pi / 2) with htres
  have hxs : tres + ((redN g piB a : Int) : ℝ) * (Real.pi / 2) = x := by
    rw [htres]
    ring
  unfold Rig.cosWith
  rw [reduceWith_eq g piB a hred]
  dsimp only
  have hk : ((redN g piB a) % 4).toNat = 0
      ∨ ((redN g piB a) % 4).toNat = 1
      ∨ ((redN g piB a) % 4).toNat = 2
      ∨ ((redN g piB a) % 4).toNat = 3 := by omega
  rcases hk with hk | hk | hk | hk
  · rw [hk]
    have e0 : (redN g piB a) % 4 = 0 := by omega
    have hct := Rig_cosTaylor_real g (redR g piB a) tres hRig hr hcosm hcos
    have hq : Real.cos x = Real.cos tres := by
      rw [← hxs, quarterTurn_cos_zero (redN g piB a) tres e0]
    rw [hq]
    exact hct
  · rw [hk]
    have e1 : (redN g piB a) % 4 = 1 := by omega
    have hst := Rig_sinTaylor_real g (redR g piB a) tres hRig hr hsinm hsin
    have hneg := Rig.neg_real g (Rig.sinTaylor g (redR g piB a))
      (Real.sin tres) hst
    have hq : Real.cos x = -(Real.sin tres) := by
      rw [← hxs, quarterTurn_cos_one (redN g piB a) tres e1]
    rw [← hq] at hneg
    exact hneg
  · rw [hk]
    have e2 : (redN g piB a) % 4 = 2 := by omega
    have hct := Rig_cosTaylor_real g (redR g piB a) tres hRig hr hcosm hcos
    have hneg := Rig.neg_real g (Rig.cosTaylor g (redR g piB a))
      (Real.cos tres) hct
    have hq : Real.cos x = -(Real.cos tres) := by
      rw [← hxs, quarterTurn_cos_two (redN g piB a) tres e2]
    rw [← hq] at hneg
    exact hneg
  · rw [hk]
    have e3 : (redN g piB a) % 4 = 3 := by omega
    have hst := Rig_sinTaylor_real g (redR g piB a) tres hRig hr hsinm hsin
    have hq : Real.cos x = Real.sin tres := by
      rw [← hxs, quarterTurn_cos_three (redN g piB a) tres e3]
    rw [hq]
    exact hst

/-! ## Stone 7: the Machin pi certificate — Rig.pi composed from the
deployed atan doors at 1/5 and 1/239, the identity itself the one named
hypothesis. -/

/-- THE DEPLOYED Rig.pi HOLDS pi: two atan doors (hulls carried at both
sites, guards named), five add/sub compositions, and the Machin identity
16 atan(1/5) - 4 atan(1/239) = pi carried whole as hMachin — the honest
seam between the rig's two co-certified pi-machines, priced for a
compile window, never smoothed. -/
theorem Rig_piMachin_real (g : Rig)
    (hRig : g.ONE = twoPow g.S)
    (hremmA : (0 : ℝ) ≤ (((atanRemB g (Rig.ofRat g 1 5)).m : Int) : ℝ))
    (hatnA : |Real.arctan ((1 : ℝ) / (5 : ℝ))
        - genSumVal (((1 : ℝ) / (5 : ℝ)) * ((1 : ℝ) / (5 : ℝ)))
            ((1 : ℝ) / (5 : ℝ)) ((1 : ℝ) / (5 : ℝ))
            (fun k => 2 * (k + 1) + 1) (fun k => k % 2 == 0) 96|
      ≤ genTermVal (((1 : ℝ) / (5 : ℝ)) * ((1 : ℝ) / (5 : ℝ)))
          ((1 : ℝ) / (5 : ℝ)) 96
          * (((1 : ℝ) / (5 : ℝ)) * ((1 : ℝ) / (5 : ℝ))) / 195)
    (hguardA : ¬ (Rig.mag g (Rig.ofRat g 1 5)
      > shrI g.ONE 1 + shrI g.ONE 10))
    (hremmB : (0 : ℝ) ≤ (((atanRemB g (Rig.ofRat g 1 239)).m : Int) : ℝ))
    (hatnB : |Real.arctan ((1 : ℝ) / (239 : ℝ))
        - genSumVal (((1 : ℝ) / (239 : ℝ)) * ((1 : ℝ) / (239 : ℝ)))
            ((1 : ℝ) / (239 : ℝ)) ((1 : ℝ) / (239 : ℝ))
            (fun k => 2 * (k + 1) + 1) (fun k => k % 2 == 0) 96|
      ≤ genTermVal (((1 : ℝ) / (239 : ℝ)) * ((1 : ℝ) / (239 : ℝ)))
          ((1 : ℝ) / (239 : ℝ)) 96
          * (((1 : ℝ) / (239 : ℝ)) * ((1 : ℝ) / (239 : ℝ))) / 195)
    (hguardB : ¬ (Rig.mag g (Rig.ofRat g 1 239)
      > shrI g.ONE 1 + shrI g.ONE 10))
    (hMachin : (16 : ℝ) * Real.arctan ((1 : ℝ) / (5 : ℝ))
        - (4 : ℝ) * Real.arctan ((1 : ℝ) / (239 : ℝ)) = Real.pi) :
    Rig.holdsReal g (Rig.pi g) Real.pi := by
  have ha5 : Rig.holdsReal g (Rig.ofRat g 1 5) ((1 : ℝ) / (5 : ℝ)) :=
    Rig.ofRat_real g 1 5 (by omega)
  have ha239 : Rig.holdsReal g (Rig.ofRat g 1 239) ((1 : ℝ) / (239 : ℝ)) :=
    Rig.ofRat_real g 1 239 (by omega)
  have hA : Rig.holdsReal g (Rig.atan g (Rig.ofRat g 1 5))
      (Real.arctan ((1 : ℝ) / (5 : ℝ))) :=
    Rig_atan_real g (Rig.ofRat g 1 5) ((1 : ℝ) / (5 : ℝ)) hRig ha5
      hremmA hatnA hguardA
  have hB : Rig.holdsReal g (Rig.atan g (Rig.ofRat g 1 239))
      (Real.arctan ((1 : ℝ) / (239 : ℝ))) :=
    Rig_atan_real g (Rig.ofRat g 1 239) ((1 : ℝ) / (239 : ℝ)) hRig ha239
      hremmB hatnB hguardB
  set A : Ball := Rig.atan g (Rig.ofRat g 1 5) with hAdef
  set B : Ball := Rig.atan g (Rig.ofRat g 1 239) with hBdef
  set α : ℝ := Real.arctan ((1 : ℝ) / (5 : ℝ)) with hαdef
  set β : ℝ := Real.arctan ((1 : ℝ) / (239 : ℝ)) with hβdef
  have h2a : Rig.holdsReal g (Rig.add g A A) (α + α) :=
    Rig.add_real g _ _ _ _ hA hA
  have h4a : Rig.holdsReal g (Rig.add g (Rig.add g A A) (Rig.add g A A))
      ((α + α) + (α + α)) :=
    Rig.add_real g _ _ _ _ h2a h2a
  have hP : Rig.holdsReal g (Rig.sub g (Rig.add g (Rig.add g A A)
        (Rig.add g A A)) B) ((α + α) + (α + α) - β) :=
    Rig.sub_real g _ _ _ _ h4a hB
  have hP2 : Rig.holdsReal g (Rig.add g (Rig.sub g (Rig.add g
        (Rig.add g A A) (Rig.add g A A)) B) (Rig.sub g (Rig.add g
        (Rig.add g A A) (Rig.add g A A)) B))
      (((α + α) + (α + α) - β) + ((α + α) + (α + α) - β)) :=
    Rig.add_real g _ _ _ _ hP hP
  have hP4 : Rig.holdsReal g (Rig.add g (Rig.add g (Rig.sub g
        (Rig.add g (Rig.add g A A) (Rig.add g A A)) B) (Rig.sub g
          (Rig.add g (Rig.add g A A) (Rig.add g A A)) B))
        (Rig.add g (Rig.sub g (Rig.add g (Rig.add g A A) (Rig.add g A A)) B)
          (Rig.sub g (Rig.add g (Rig.add g A A) (Rig.add g A A)) B)))
      ((((α + α) + (α + α) - β) + ((α + α) + (α + α) - β))
        + (((α + α) + (α + α) - β) + ((α + α) + (α + α) - β))) :=
    Rig.add_real g _ _ _ _ hP2 hP2
  have hval : (((α + α) + (α + α) - β) + ((α + α) + (α + α) - β))
        + (((α + α) + (α + α) - β) + ((α + α) + (α + α) - β))
      = (16 : ℝ) * α - (4 : ℝ) * β := by
    ring
  rw [hval, hMachin] at hP4
  exact hP4

/-! ## Stone 8: THE SIN AND COS FRONT DOORS -/

/-- THE SIN FRONT DOOR: the deployed Rig.sin traps sin x for any x the
ball a traps — sinWith at the deployed Machin pi, the certificate
composed by Stone 7, the series hulls at the folded residual carried as
the caller's named hypotheses. -/
theorem Rig.sin_real (g : Rig) (a : Ball) (x : ℝ)
    (hRig : g.ONE = twoPow g.S)
    (hremmA : (0 : ℝ) ≤ (((atanRemB g (Rig.ofRat g 1 5)).m : Int) : ℝ))
    (hatnA : |Real.arctan ((1 : ℝ) / (5 : ℝ))
        - genSumVal (((1 : ℝ) / (5 : ℝ)) * ((1 : ℝ) / (5 : ℝ)))
            ((1 : ℝ) / (5 : ℝ)) ((1 : ℝ) / (5 : ℝ))
            (fun k => 2 * (k + 1) + 1) (fun k => k % 2 == 0) 96|
      ≤ genTermVal (((1 : ℝ) / (5 : ℝ)) * ((1 : ℝ) / (5 : ℝ)))
          ((1 : ℝ) / (5 : ℝ)) 96
          * (((1 : ℝ) / (5 : ℝ)) * ((1 : ℝ) / (5 : ℝ))) / 195)
    (hguardA : ¬ (Rig.mag g (Rig.ofRat g 1 5)
      > shrI g.ONE 1 + shrI g.ONE 10))
    (hremmB : (0 : ℝ) ≤ (((atanRemB g (Rig.ofRat g 1 239)).m : Int) : ℝ))
    (hatnB : |Real.arctan ((1 : ℝ) / (239 : ℝ))
        - genSumVal (((1 : ℝ) / (239 : ℝ)) * ((1 : ℝ) / (239 : ℝ)))
            ((1 : ℝ) / (239 : ℝ)) ((1 : ℝ) / (239 : ℝ))
            (fun k => 2 * (k + 1) + 1) (fun k => k % 2 == 0) 96|
      ≤ genTermVal (((1 : ℝ) / (239 : ℝ)) * ((1 : ℝ) / (239 : ℝ)))
          ((1 : ℝ) / (239 : ℝ)) 96
          * (((1 : ℝ) / (239 : ℝ)) * ((1 : ℝ) / (239 : ℝ))) / 195)
    (hguardB : ¬ (Rig.mag g (Rig.ofRat g 1 239)
      > shrI g.ONE 1 + shrI g.ONE 10))
    (hMachin : (16 : ℝ) * Real.arctan ((1 : ℝ) / (5 : ℝ))
        - (4 : ℝ) * Real.arctan ((1 : ℝ) / (239 : ℝ)) = Real.pi)
    (hx : Rig.holdsReal g a x)
    (hred : ¬ (Rig.mag g (redR g (Rig.pi g) a)
      > Int.tdiv (g.ONE * 4) 5 + shrI g.ONE 10))
    (hsinm : (0 : ℝ)
      ≤ (((sinRemB g (redR g (Rig.pi g) a)).m : Int) : ℝ))
    (hcosm : (0 : ℝ)
      ≤ (((cosRemB g (redR g (Rig.pi g) a)).m : Int) : ℝ))
    (hsin : |Real.sin
        (x - ((redN g (Rig.pi g) a : Int) : ℝ) * (Real.pi / 2))
        - genSumVal ((x - ((redN g (Rig.pi g) a : Int) : ℝ)
              * (Real.pi / 2))
            * (x - ((redN g (Rig.pi g) a : Int) : ℝ) * (Real.pi / 2)))
          (x - ((redN g (Rig.pi g) a : Int) : ℝ) * (Real.pi / 2))
          (x - ((redN g (Rig.pi g) a : Int) : ℝ) * (Real.pi / 2))
          (fun n => factI (2 * (n + 1) + 1)) (fun n => n % 2 == 0) 160|
      ≤ |x - ((redN g (Rig.pi g) a : Int) : ℝ) * (Real.pi / 2)| ^ 323
        / (factI 323 : ℝ))
    (hcos : |Real.cos
        (x - ((redN g (Rig.pi g) a : Int) : ℝ) * (Real.pi / 2))
        - genSumVal ((x - ((redN g (Rig.pi g) a : Int) : ℝ)
              * (Real.pi / 2))
            * (x - ((redN g (Rig.pi g) a : Int) : ℝ) * (Real.pi / 2)))
          (1 : ℝ) (1 : ℝ)
          (fun n => factI (2 * (n + 1))) (fun n => n % 2 == 0) 160|
      ≤ |x - ((redN g (Rig.pi g) a : Int) : ℝ) * (Real.pi / 2)| ^ 322
        / (factI 322 : ℝ)) :
    Rig.holdsReal g (Rig.sin g a) (Real.sin x) :=
  Rig_sinWith_real g (Rig.pi g) a x hRig
    (Rig_piMachin_real g hRig hremmA hatnA hguardA hremmB hatnB hguardB
      hMachin)
    hx hred hsinm hcosm hsin hcos

/-- THE COS FRONT DOOR: the cos twin of the sin door. -/
theorem Rig.cos_real (g : Rig) (a : Ball) (x : ℝ)
    (hRig : g.ONE = twoPow g.S)
    (hremmA : (0 : ℝ) ≤ (((atanRemB g (Rig.ofRat g 1 5)).m : Int) : ℝ))
    (hatnA : |Real.arctan ((1 : ℝ) / (5 : ℝ))
        - genSumVal (((1 : ℝ) / (5 : ℝ)) * ((1 : ℝ) / (5 : ℝ)))
            ((1 : ℝ) / (5 : ℝ)) ((1 : ℝ) / (5 : ℝ))
            (fun k => 2 * (k + 1) + 1) (fun k => k % 2 == 0) 96|
      ≤ genTermVal (((1 : ℝ) / (5 : ℝ)) * ((1 : ℝ) / (5 : ℝ)))
          ((1 : ℝ) / (5 : ℝ)) 96
          * (((1 : ℝ) / (5 : ℝ)) * ((1 : ℝ) / (5 : ℝ))) / 195)
    (hguardA : ¬ (Rig.mag g (Rig.ofRat g 1 5)
      > shrI g.ONE 1 + shrI g.ONE 10))
    (hremmB : (0 : ℝ) ≤ (((atanRemB g (Rig.ofRat g 1 239)).m : Int) : ℝ))
    (hatnB : |Real.arctan ((1 : ℝ) / (239 : ℝ))
        - genSumVal (((1 : ℝ) / (239 : ℝ)) * ((1 : ℝ) / (239 : ℝ)))
            ((1 : ℝ) / (239 : ℝ)) ((1 : ℝ) / (239 : ℝ))
            (fun k => 2 * (k + 1) + 1) (fun k => k % 2 == 0) 96|
      ≤ genTermVal (((1 : ℝ) / (239 : ℝ)) * ((1 : ℝ) / (239 : ℝ)))
          ((1 : ℝ) / (239 : ℝ)) 96
          * (((1 : ℝ) / (239 : ℝ)) * ((1 : ℝ) / (239 : ℝ))) / 195)
    (hguardB : ¬ (Rig.mag g (Rig.ofRat g 1 239)
      > shrI g.ONE 1 + shrI g.ONE 10))
    (hMachin : (16 : ℝ) * Real.arctan ((1 : ℝ) / (5 : ℝ))
        - (4 : ℝ) * Real.arctan ((1 : ℝ) / (239 : ℝ)) = Real.pi)
    (hx : Rig.holdsReal g a x)
    (hred : ¬ (Rig.mag g (redR g (Rig.pi g) a)
      > Int.tdiv (g.ONE * 4) 5 + shrI g.ONE 10))
    (hsinm : (0 : ℝ)
      ≤ (((sinRemB g (redR g (Rig.pi g) a)).m : Int) : ℝ))
    (hcosm : (0 : ℝ)
      ≤ (((cosRemB g (redR g (Rig.pi g) a)).m : Int) : ℝ))
    (hsin : |Real.sin
        (x - ((redN g (Rig.pi g) a : Int) : ℝ) * (Real.pi / 2))
        - genSumVal ((x - ((redN g (Rig.pi g) a : Int) : ℝ)
              * (Real.pi / 2))
            * (x - ((redN g (Rig.pi g) a : Int) : ℝ) * (Real.pi / 2)))
          (x - ((redN g (Rig.pi g) a : Int) : ℝ) * (Real.pi / 2))
          (x - ((redN g (Rig.pi g) a : Int) : ℝ) * (Real.pi / 2))
          (fun n => factI (2 * (n + 1) + 1)) (fun n => n % 2 == 0) 160|
      ≤ |x - ((redN g (Rig.pi g) a : Int) : ℝ) * (Real.pi / 2)| ^ 323
        / (factI 323 : ℝ))
    (hcos : |Real.cos
        (x - ((redN g (Rig.pi g) a : Int) : ℝ) * (Real.pi / 2))
        - genSumVal ((x - ((redN g (Rig.pi g) a : Int) : ℝ)
              * (Real.pi / 2))
            * (x - ((redN g (Rig.pi g) a : Int) : ℝ) * (Real.pi / 2)))
          (1 : ℝ) (1 : ℝ)
          (fun n => factI (2 * (n + 1))) (fun n => n % 2 == 0) 160|
      ≤ |x - ((redN g (Rig.pi g) a : Int) : ℝ) * (Real.pi / 2)| ^ 322
        / (factI 322 : ℝ)) :
    Rig.holdsReal g (Rig.cos g a) (Real.cos x) :=
  Rig_cosWith_real g (Rig.pi g) a x hRig
    (Rig_piMachin_real g hRig hremmA hatnA hguardA hremmB hatnB hguardB
      hMachin)
    hx hred hsinm hcosm hsin hcos

/-! ## Stone 9: THE LOG FRONT DOOR — the endpoints by the deployed
lnPos doors, the monotone squeeze, and R269's own midpoint wrap. -/

/-- THE LOG FRONT DOOR: for a strictly positive ball a (a.r < a.m)
trapping x, the deployed Rig.log traps log x. Both endpoint lnPos hulls
are carried verbatim from B6's Rig_lnPos_real inventory (mu free as the
caller's certificate at each endpoint); the ln 2 hull set rides once;
the monotone squeeze is Real.log_le_log on the scaled containment; the
midpoint wrap is tdiv2_mid_real, green in production at fc0cae4. -/
theorem Rig.log_real (g : Rig) (a : Ball) (x : ℝ) (μlo μhi : ℝ)
    (hRig : g.ONE = twoPow g.S)
    (hpos : a.r < a.m)
    (hx : Rig.holdsReal g a x)
    (hnorm_lo : Rig.holdsReal g (lnPosM g (a.m - a.r)) μlo)
    (hguard_lo : (Rig.add g (lnPosM g (a.m - a.r)) (Rig.ofInt g 1)).m
      > (Rig.add g (lnPosM g (a.m - a.r)) (Rig.ofInt g 1)).r)
    (hzzguard_lo : (Rig.sub g (Rig.ofInt g 1)
        (Rig.mul g (lnPosZ g (a.m - a.r)) (lnPosZ g (a.m - a.r)))).m
      > (Rig.sub g (Rig.ofInt g 1)
        (Rig.mul g (lnPosZ g (a.m - a.r)) (lnPosZ g (a.m - a.r)))).r)
    (hremm_lo : (0 : ℝ) ≤ (((lnPosRemB g (a.m - a.r)).m : Int) : ℝ))
    (hser_lo : |Real.log μlo
        - (genSumVal ((μlo - 1)/(μlo + 1) * ((μlo - 1)/(μlo + 1)))
            ((μlo - 1)/(μlo + 1)) ((μlo - 1)/(μlo + 1))
            (fun k => 2 * (k + 1) + 1) (fun _ => false) 80
          + genSumVal ((μlo - 1)/(μlo + 1) * ((μlo - 1)/(μlo + 1)))
            ((μlo - 1)/(μlo + 1)) ((μlo - 1)/(μlo + 1))
            (fun k => 2 * (k + 1) + 1) (fun _ => false) 80)|
      ≤ (genTermVal ((μlo - 1)/(μlo + 1) * ((μlo - 1)/(μlo + 1)))
          ((μlo - 1)/(μlo + 1)) 80
          * ((μlo - 1)/(μlo + 1) * ((μlo - 1)/(μlo + 1))) / 163)
        / (1 - (μlo - 1)/(μlo + 1) * ((μlo - 1)/(μlo + 1)))
        + (genTermVal ((μlo - 1)/(μlo + 1) * ((μlo - 1)/(μlo + 1)))
          ((μlo - 1)/(μlo + 1)) 80
          * ((μlo - 1)/(μlo + 1) * ((μlo - 1)/(μlo + 1))) / 163)
        / (1 - (μlo - 1)/(μlo + 1) * ((μlo - 1)/(μlo + 1))))
    (hlog_lo : Real.log (((a.m - a.r : Int) : ℝ)/(twoPow g.S : ℝ))
      = Real.log μlo + ((lnPosE g (a.m - a.r) : Int) : ℝ) * Real.log 2)
    (hnorm_hi : Rig.holdsReal g (lnPosM g (a.m + a.r)) μhi)
    (hguard_hi : (Rig.add g (lnPosM g (a.m + a.r)) (Rig.ofInt g 1)).m
      > (Rig.add g (lnPosM g (a.m + a.r)) (Rig.ofInt g 1)).r)
    (hzzguard_hi : (Rig.sub g (Rig.ofInt g 1)
        (Rig.mul g (lnPosZ g (a.m + a.r)) (lnPosZ g (a.m + a.r)))).m
      > (Rig.sub g (Rig.ofInt g 1)
        (Rig.mul g (lnPosZ g (a.m + a.r)) (lnPosZ g (a.m + a.r)))).r)
    (hremm_hi : (0 : ℝ) ≤ (((lnPosRemB g (a.m + a.r)).m : Int) : ℝ))
    (hser_hi : |Real.log μhi
        - (genSumVal ((μhi - 1)/(μhi + 1) * ((μhi - 1)/(μhi + 1)))
            ((μhi - 1)/(μhi + 1)) ((μhi - 1)/(μhi + 1))
            (fun k => 2 * (k + 1) + 1) (fun _ => false) 80
          + genSumVal ((μhi - 1)/(μhi + 1) * ((μhi - 1)/(μhi + 1)))
            ((μhi - 1)/(μhi + 1)) ((μhi - 1)/(μhi + 1))
            (fun k => 2 * (k + 1) + 1) (fun _ => false) 80)|
      ≤ (genTermVal ((μhi - 1)/(μhi + 1) * ((μhi - 1)/(μhi + 1)))
          ((μhi - 1)/(μhi + 1)) 80
          * ((μhi - 1)/(μhi + 1) * ((μhi - 1)/(μhi + 1))) / 163)
        / (1 - (μhi - 1)/(μhi + 1) * ((μhi - 1)/(μhi + 1)))
        + (genTermVal ((μhi - 1)/(μhi + 1) * ((μhi - 1)/(μhi + 1)))
          ((μhi - 1)/(μhi + 1)) 80
          * ((μhi - 1)/(μhi + 1) * ((μhi - 1)/(μhi + 1))) / 163)
        / (1 - (μhi - 1)/(μhi + 1) * ((μhi - 1)/(μhi + 1))))
    (hlog_hi : Real.log (((a.m + a.r : Int) : ℝ)/(twoPow g.S : ℝ))
      = Real.log μhi + ((lnPosE g (a.m + a.r) : Int) : ℝ) * Real.log 2)
    (hzz2 : (Rig.sub g (Rig.ofInt g 1)
        (Rig.mul g (Rig.ofRat g 1 3) (Rig.ofRat g 1 3))).m
      > (Rig.sub g (Rig.ofInt g 1)
        (Rig.mul g (Rig.ofRat g 1 3) (Rig.ofRat g 1 3))).r)
    (hrem2 : (0 : ℝ) ≤ (((ln2RemB g).m : Int) : ℝ))
    (hln2 : |Real.log 2
        - (genSumVal ((1 : ℝ)/(3 : ℝ) * ((1 : ℝ)/(3 : ℝ)))
            ((1 : ℝ)/(3 : ℝ)) ((1 : ℝ)/(3 : ℝ))
            (fun k => 2 * (k + 1) + 1) (fun _ => false) 80
          + genSumVal ((1 : ℝ)/(3 : ℝ) * ((1 : ℝ)/(3 : ℝ)))
            ((1 : ℝ)/(3 : ℝ)) ((1 : ℝ)/(3 : ℝ))
            (fun k => 2 * (k + 1) + 1) (fun _ => false) 80)|
      ≤ (genTermVal ((1 : ℝ)/(3 : ℝ) * ((1 : ℝ)/(3 : ℝ)))
          ((1 : ℝ)/(3 : ℝ)) 80
          * ((1 : ℝ)/(3 : ℝ) * ((1 : ℝ)/(3 : ℝ))) / 163)
        / (1 - (1 : ℝ)/(3 : ℝ) * ((1 : ℝ)/(3 : ℝ)))
        + (genTermVal ((1 : ℝ)/(3 : ℝ) * ((1 : ℝ)/(3 : ℝ)))
          ((1 : ℝ)/(3 : ℝ)) 80
          * ((1 : ℝ)/(3 : ℝ) * ((1 : ℝ)/(3 : ℝ))) / 163)
        / (1 - (1 : ℝ)/(3 : ℝ) * ((1 : ℝ)/(3 : ℝ)))) :
    Rig.holdsReal g (Rig.log g a) (Real.log x) := by
  have hONEpos : (0 : Int) < g.ONE := by rw [hRig]; exact twoPow_pos g.S
  have hONEposR : (0 : ℝ) < (g.ONE : ℝ) := by exact_mod_cast hONEpos
  have htppos : (0 : ℝ) < (twoPow g.S : ℝ) := by
    have := twoPow_pos g.S
    exact_mod_cast this
  have hlo := Rig_lnPos_real g (a.m - a.r) μlo hRig hnorm_lo hguard_lo
    hzzguard_lo hremm_lo hser_lo hlog_lo hzz2 hrem2 hln2
  have hhi := Rig_lnPos_real g (a.m + a.r) μhi hRig hnorm_hi hguard_hi
    hzzguard_hi hremm_hi hser_hi hlog_hi hzz2 hrem2 hln2
  unfold Rig.holdsReal at hx hlo hhi
  obtain ⟨hx1, hx2⟩ := abs_le.mp hx
  obtain ⟨hl1, hl2⟩ := abs_le.mp hlo
  obtain ⟨hh1, hh2⟩ := abs_le.mp hhi
  -- the ball-scale containment from the trap:
  have hxlo : ((a.m - a.r : Int) : ℝ) ≤ x * (g.ONE : ℝ) := by push_cast; linarith
  have hxhi : x * (g.ONE : ℝ) ≤ ((a.m + a.r : Int) : ℝ) := by push_cast; linarith
  rw [hRig] at hxlo hxhi
  -- the scaled containment:
  have hxs1 : (((a.m - a.r : Int) : ℝ) / (twoPow g.S : ℝ)) ≤ x := by
    rw [div_le_iff₀ htppos]
    exact hxlo
  have hxs2 : x ≤ (((a.m + a.r : Int) : ℝ) / (twoPow g.S : ℝ)) := by
    rw [le_div_iff₀ htppos]
    exact hxhi
  -- positivity and the monotone squeeze:
  have hpos' : (0 : Int) < a.m - a.r := by omega
  have hvlo : (0 : ℝ) < ((a.m - a.r : Int) : ℝ) := by exact_mod_cast hpos'
  have hvlod : (0 : ℝ)
      < (((a.m - a.r : Int) : ℝ) / (twoPow g.S : ℝ)) :=
    div_pos hvlo htppos
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le hvlod hxs1
  have hgl : Real.log (((a.m - a.r : Int) : ℝ) / (twoPow g.S : ℝ))
      ≤ Real.log x :=
    Real.log_le_log hvlod hxs1
  have hgh : Real.log x
      ≤ Real.log (((a.m + a.r : Int) : ℝ) / (twoPow g.S : ℝ)) :=
    Real.log_le_log hx0 hxs2
  -- the endpoint faces to ball-scale intervals:
  have hloL : (((Rig.lnPos g (a.m - a.r)).m - (Rig.lnPos g (a.m - a.r)).r : Int) : ℝ)
      ≤ Real.log (((a.m - a.r : Int) : ℝ) / (twoPow g.S : ℝ))
        * (g.ONE : ℝ) := by push_cast at hl1 ⊢; linarith
  have hloH : Real.log (((a.m - a.r : Int) : ℝ) / (twoPow g.S : ℝ))
        * (g.ONE : ℝ)
      ≤ (((Rig.lnPos g (a.m - a.r)).m + (Rig.lnPos g (a.m - a.r)).r : Int) : ℝ) :=
    by push_cast at hl2 ⊢; linarith
  have hhiL : (((Rig.lnPos g (a.m + a.r)).m - (Rig.lnPos g (a.m + a.r)).r : Int) : ℝ)
      ≤ Real.log (((a.m + a.r : Int) : ℝ) / (twoPow g.S : ℝ))
        * (g.ONE : ℝ) := by push_cast at hh1 ⊢; linarith
  have hhiH : Real.log (((a.m + a.r : Int) : ℝ) / (twoPow g.S : ℝ))
        * (g.ONE : ℝ)
      ≤ (((Rig.lnPos g (a.m + a.r)).m + (Rig.lnPos g (a.m + a.r)).r : Int) : ℝ) :=
    by push_cast at hh2 ⊢; linarith
  -- the squeezed containment at ball scale:
  have hmono1 : Real.log (((a.m - a.r : Int) : ℝ) / (twoPow g.S : ℝ))
        * (g.ONE : ℝ) ≤ Real.log x * (g.ONE : ℝ) :=
    mul_le_mul_of_nonneg_right hgl (le_of_lt hONEposR)
  have hmono2 : Real.log x * (g.ONE : ℝ)
      ≤ Real.log (((a.m + a.r : Int) : ℝ) / (twoPow g.S : ℝ))
        * (g.ONE : ℝ) :=
    mul_le_mul_of_nonneg_right hgh (le_of_lt hONEposR)
  have hxloB : (((Rig.lnPos g (a.m - a.r)).m - (Rig.lnPos g (a.m - a.r)).r : Int) : ℝ)
      ≤ Real.log x * (g.ONE : ℝ) := by linarith
  have hxhiB : Real.log x * (g.ONE : ℝ)
      ≤ (((Rig.lnPos g (a.m + a.r)).m + (Rig.lnPos g (a.m + a.r)).r : Int) : ℝ) :=
    by push_cast; linarith
  -- the door itself: the refusal refuted, the wrap instantiated:
  unfold Rig.log
  rw [if_neg (by omega)]
  unfold Rig.holdsReal
  dsimp only
  exact tdiv2_mid_real
    ((Rig.lnPos g (a.m - a.r)).m - (Rig.lnPos g (a.m - a.r)).r)
    ((Rig.lnPos g (a.m + a.r)).m + (Rig.lnPos g (a.m + a.r)).r)
    (Real.log x * (g.ONE : ℝ)) hxloB hxhiB

/-! ## Stone 10: the honest witnesses — the refusals the kernel can
decide, and the refused routings by pure iota. (The rig-loop numeric
witnesses are dead by the partial wall: div's forIn sits inside every
sinWith/cosWith/log site; the house says so instead of pretending.) -/

/-- The log of the zero ball refuses: the ite's true branch, decided by
the kernel at the concrete rig (mkRig 4, the B11 witness precedent), the
partial loops never touched. -/
theorem wit_log_zero_refused :
    Rig.log (mkRig 4) (Rig.ofInt (mkRig 4) 0) = refusedBall :=
  rfl

/-- The log of a negative ball refuses the same way. -/
theorem wit_log_neg_refused :
    Rig.log (mkRig 4) (Rig.ofInt (mkRig 4) (-3)) = refusedBall :=
  rfl

/-- The refused reduction routes sinWith to the fourth arm: the negated
cosTaylor of the refused ball, by pure iota after the refusal theorem. -/
theorem wit_sinWith_refused_route (g : Rig) (piB a : Ball)
    (hbad : Rig.mag g (redR g piB a)
      > Int.tdiv (g.ONE * 4) 5 + shrI g.ONE 10) :
    Rig.sinWith g piB a = Rig.neg g (Rig.cosTaylor g refusedBall) := by
  unfold Rig.sinWith
  rw [reduceWith_refused g piB a hbad]
  rfl

/-- The refused reduction routes cosWith to its fourth arm: the
sinTaylor of the refused ball. -/
theorem wit_cosWith_refused_route (g : Rig) (piB a : Ball)
    (hbad : Rig.mag g (redR g piB a)
      > Int.tdiv (g.ONE * 4) 5 + shrI g.ONE 10) :
    Rig.cosWith g piB a = Rig.sinTaylor g refusedBall := by
  unfold Rig.cosWith
  rw [reduceWith_refused g piB a hbad]
  rfl

/-! ### The notary: every theorem above, its axiom debt on the table. -/

#print axioms sin_add_pi
#print axioms cos_add_pi
#print axioms sin_add_half_pi
#print axioms cos_add_half_pi
#print axioms sin_add_three_half_pi
#print axioms cos_add_three_half_pi
#print axioms sin_period_nat
#print axioms cos_period_nat
#print axioms sin_period_int
#print axioms cos_period_int
#print axioms quarterTurn_sin_zero
#print axioms quarterTurn_sin_one
#print axioms quarterTurn_sin_two
#print axioms quarterTurn_sin_three
#print axioms quarterTurn_cos_zero
#print axioms quarterTurn_cos_one
#print axioms quarterTurn_cos_two
#print axioms quarterTurn_cos_three
#print axioms reduceWith_eq
#print axioms reduceWith_refused
#print axioms redHp_real
#print axioms redR_real
#print axioms Rig_sinWith_real
#print axioms Rig_cosWith_real
#print axioms Rig_piMachin_real
#print axioms Rig.sin_real
#print axioms Rig.cos_real
#print axioms Rig.log_real
#print axioms wit_log_zero_refused
#print axioms wit_log_neg_refused
#print axioms wit_sinWith_refused_route
#print axioms wit_cosWith_refused_route

end BallAlg2
