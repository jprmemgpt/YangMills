/-
BallAlgebra7_R265.lean — THE O5 COMPOSITE LAYER (the four stones over the six sites)
(The Lean4 composite layer over the certified R264 real-bridge sites; the
rung named at the R264 close: prove the composites in their most irreducible
form. O4 closed the six sites against the reals with every analysis fact a
named hull. O5 does not re-walk a single series: it COMPOSES the closed
doors into the four stones the DualBook still owed — the pi certificate, the
quadrant reduction, the exp alpha-scaling, and the log composite — then
signs the fuel-adequacy card: one capstone consuming the full named-hull
inventory and concluding the composite table.)

WHAT THIS MODULE PROVES (no series re-walked; every analysis fact still a
named hull, exactly as in R264 — engineering proven, analysis named):
  Stone 1, THE PI CERTIFICATE:
    piCert — four times the atan core at the rim t = 1 (arctan 1 = π/4).
      Guard note: Rig.atan refuses arguments past its rim, so the
      certificate rides Rig.atanCore directly — the rim case IS the point.
    Rig_pi_real — the certificate traps π, through Rig_atanCore_real's
      alternating-series hull H_atan instantiated at the rim, Rig.ofRat_real,
      Rig.ofInt_real, Rig.mul_real, and Mathlib's Real.arctan_one.
  Stone 2, THE QUADRANT REDUCTION (pure composition, zero re-walking):
    Rig_sinQuad_real — sin(π − t) = sin t, so the deployed sin door serves
      the second quadrant directly (Real.sin_pi_sub).
    Rig_cosQuad_real — cos(π − t) = −cos t, the neg door composed with the
      cos door (Real.cos_pi_sub + Rig.neg_real).
    Rig_sinNeg_real, Rig_cosNeg_real — the reflection folds sin(−t) = −sin t
      and cos(−t) = cos t, closing the odd/even faces.
  Stone 3, THE EXP ALPHA-SCALING (the two-fold route first, then the named
  hull H_alpha):
    Rig_expTwo_real — the exp door squared: e^x' · e^x' traps (e^(x'+x'))^(2^k)
      through Rig.mul_real and ← Real.exp_add (mul_pow closes the fold).
    Rig_expScale_real — the α-scaling crossed: with H_alpha (t = 2^k · x'),
      the deployed exp door traps e^t itself (Real.exp_nat_mul). This is the
      identity R264 named as O6's border — here it is a named-hull door, not
      an unbacked claim.
  Stone 4, THE LOG COMPOSITE + THE FUEL-ADEQUACY CARD:
    logCert — the composite named: the deployed lnPos IS log μ + e·(log 2),
      the mantissa log plus the exponent times the certified ln 2.
    Rig_log_real — the composite's front door, mirroring Rig_lnPos_real's
      hull inventory verbatim (the ln 2 hulls included).
    Rig_O5_fuel_card — THE CARD: one capstone theorem consuming the full
      hull inventory (H_atan at the rim, the sin/cos hulls at t, the exp
      series hull with H_alpha, the whole lnPos hull set) and concluding the
      composite table — π, the second-quadrant sin and cos, e^t, and log v —
      all five rows at once. The card is what Monty's green will mean: the
      engineering of all four stones is closed and every analysis debt is
      on the table, named, none hidden.
  Kernel witnesses (mkRig 4, the rational side only):
    wit_piCert_eq_tailBall — the certificate's atan arm IS the tail ball at
      the rim, kernel-executed at t = 1.
    wit_logCert_eq_tailBall — the log composite IS the 2·sum tail ball plus
      the e·ln 2 arm, kernel-executed at v = 24.
  The notary: every theorem above, its axiom debt on the table — standard
  axioms only, zero sorry, zero custom axioms.

How to run (Monty): this file lives at
  /home/monty/YangMills/YangMills/DualBook/BallAlgebra7.lean
Build:
  cd /home/monty/YangMills && lake exe cache get || true
  lake build YangMills.DualBook.BallAlgebra7
Expected: 0 errors, 0 warnings, 0 sorry. The notary must print only
  [propext, Classical.choice, Quot.sound] or [propext, Quot.sound].

Mathlib name dependencies introduced by this module (the only two):
  Real.arctan_one (arctan 1 = π / 4) — Stone 1.
  Real.exp_nat_mul (exp (n * x) = exp x ^ n) — Stone 3.
Everything else composes R264 doors and Mathlib identities that R264 already
carried (Real.sin_pi_sub, Real.cos_pi_sub, Real.sin_neg, Real.cos_neg,
Real.exp_add, mul_pow, div_one).
-/

import Mathlib
import YangMills.DualBook.BallAlgebra6

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedVariables false

namespace BallAlg2

/-! ## Stone 1: the pi certificate — four times the atan core at the rim. -/

/-- THE PI CERTIFICATE: the ball 4·atanCore(1), the rim case of the atan
walk. Rig.atan refuses arguments past its rim, so the certificate rides
Rig.atanCore directly — the rim case IS the point. -/
def piCert (g : Rig) : Ball :=
  Rig.mul g (Rig.ofInt g 4) (Rig.atanCore g (Rig.ofRat g 1 1))

/-- The pi certificate traps π: the rim hull H_atan (the alternating-series
boundary at t = 1), the ofRat constructor, the ofInt constant, the mul tooth,
and Mathlib's arctan 1 = π/4. -/
theorem Rig_pi_real (g : Rig)
    (hRig : g.ONE = twoPow g.S)
    (hremm : (0 : ℝ) ≤ (((atanRemB g (Rig.ofRat g 1 1)).m : Int) : ℝ))
    (hatn : |Real.arctan 1
        - genSumVal ((1:ℝ) * (1:ℝ)) 1 1 (fun j => 2 * (j + 1) + 1)
            (fun j => j % 2 == 0) 96|
      ≤ genTermVal ((1:ℝ) * (1:ℝ)) 1 96 * ((1:ℝ) * (1:ℝ)) / 195) :
    Rig.holdsReal g (piCert g) Real.pi := by
  have ho := Rig.ofRat_real g 1 1 (by omega)
  simp only [Int.cast_one, div_one] at ho
  have hcore : Rig.holdsReal g (Rig.atanCore g (Rig.ofRat g 1 1)) (Real.arctan 1) :=
    Rig_atanCore_real g (Rig.ofRat g 1 1) 1 hRig ho hremm hatn
  have hmul : Rig.holdsReal g (piCert g) ((4:ℝ) * Real.arctan 1) := by
    unfold piCert
    exact Rig.mul_real g (Rig.ofInt g 4) (Rig.atanCore g (Rig.ofRat g 1 1))
      (4:ℝ) (Real.arctan 1) hRig (Rig.ofInt_real g 4) hcore
  rw [Real.arctan_one] at hmul
  have hfour : (4:ℝ) * (Real.pi / 4) = Real.pi := by ring
  rw [hfour] at hmul
  exact hmul

/-! ## Stone 2: the quadrant reduction — pure composition, zero re-walking.
The deployed sin and cos doors were proven at t; the quadrant identities do
the rest. No series is walked a second time. -/

/-- The second-quadrant sin: sin(π − t) = sin t, so the deployed sin door
serves the reflected argument directly. -/
theorem Rig_sinQuad_real (g : Rig) (r : Ball) (t : ℝ)
    (hRig : g.ONE = twoPow g.S)
    (hr : Rig.holdsReal g r t)
    (hremm : (0 : ℝ) ≤ (((sinRemB g r).m : Int) : ℝ))
    (hsin : |Real.sin t
        - genSumVal (t * t) t t (fun n => factI (2 * (n + 1) + 1))
            (fun n => n % 2 == 0) 160|
      ≤ |t| ^ 323 / (factI 323 : ℝ)) :
    Rig.holdsReal g (Rig.sinTaylor g r) (Real.sin (Real.pi - t)) := by
  have h := Rig_sinTaylor_real g r t hRig hr hremm hsin
  rw [Real.sin_pi_sub]
  exact h

/-- The second-quadrant cos: cos(π − t) = −cos t, the neg door composed with
the cos door. -/
theorem Rig_cosQuad_real (g : Rig) (r : Ball) (t : ℝ)
    (hRig : g.ONE = twoPow g.S)
    (hr : Rig.holdsReal g r t)
    (hremm : (0 : ℝ) ≤ (((cosRemB g r).m : Int) : ℝ))
    (hcos : |Real.cos t
        - genSumVal (t * t) 1 1 (fun n => factI (2 * (n + 1)))
            (fun n => n % 2 == 0) 160|
      ≤ |t| ^ 322 / (factI 322 : ℝ)) :
    Rig.holdsReal g (Rig.neg g (Rig.cosTaylor g r)) (Real.cos (Real.pi - t)) := by
  have h := Rig_cosTaylor_real g r t hRig hr hremm hcos
  rw [Real.cos_pi_sub]
  exact Rig.neg_real g (Rig.cosTaylor g r) (Real.cos t) h

/-- The odd reflection fold: sin(−t) = −sin t through the neg door. -/
theorem Rig_sinNeg_real (g : Rig) (r : Ball) (t : ℝ)
    (hRig : g.ONE = twoPow g.S)
    (hr : Rig.holdsReal g r t)
    (hremm : (0 : ℝ) ≤ (((sinRemB g r).m : Int) : ℝ))
    (hsin : |Real.sin t
        - genSumVal (t * t) t t (fun n => factI (2 * (n + 1) + 1))
            (fun n => n % 2 == 0) 160|
      ≤ |t| ^ 323 / (factI 323 : ℝ)) :
    Rig.holdsReal g (Rig.neg g (Rig.sinTaylor g r)) (Real.sin (-t)) := by
  have h := Rig_sinTaylor_real g r t hRig hr hremm hsin
  rw [Real.sin_neg]
  exact Rig.neg_real g (Rig.sinTaylor g r) (Real.sin t) h

/-- The even reflection fold: cos(−t) = cos t — the deployed cos door serves
the reflected argument unchanged. -/
theorem Rig_cosNeg_real (g : Rig) (r : Ball) (t : ℝ)
    (hRig : g.ONE = twoPow g.S)
    (hr : Rig.holdsReal g r t)
    (hremm : (0 : ℝ) ≤ (((cosRemB g r).m : Int) : ℝ))
    (hcos : |Real.cos t
        - genSumVal (t * t) 1 1 (fun n => factI (2 * (n + 1)))
            (fun n => n % 2 == 0) 160|
      ≤ |t| ^ 322 / (factI 322 : ℝ)) :
    Rig.holdsReal g (Rig.cosTaylor g r) (Real.cos (-t)) := by
  rw [Real.cos_neg]
  exact Rig_cosTaylor_real g r t hRig hr hremm hcos

/-! ## Stone 3: the exp alpha-scaling — the two-fold route first, then the
named hull H_alpha. The identity R264 named as O6's border is crossed here as
a named-hull door, not an unbacked claim. -/

/-- The two-fold exp composite: the deployed exp door squared traps
(e^(x'+x'))^(2^k) — Rig.mul_real over two exp doors, ← Real.exp_add and
mul_pow close the fold. -/
theorem Rig_expTwo_real (g : Rig) (a : Ball) (k : Nat) (x' : ℝ)
    (hRig : g.ONE = twoPow g.S)
    (hred : Rig.holdsReal g (Rig.shrB g a k) x')
    (hremm : (0 : ℝ) ≤ (((expRemB g a k).m : Int) : ℝ))
    (hser : |Real.exp x'
        - genSumVal x' 1 1 (fun n => factI (n + 1)) (fun _ => false) 24|
      ≤ |x'| ^ 25 * ((1 + |x'|) + |x'| * |x'|) / (factI 25 : ℝ))
    (hguard : ¬ (Rig.mag g a > g.ONE * 256))
    (hk : (imax 0 ((bitLenI (Rig.mag g a) : Int) + 8 - (g.S : Int))).toNat = k) :
    Rig.holdsReal g (Rig.mul g (Rig.exp g a) (Rig.exp g a))
      ((Real.exp (x' + x')) ^ (2 ^ k)) := by
  have h1 := Rig_exp_real g a k x' hRig hred hremm hser hguard hk
  have h2 := Rig_exp_real g a k x' hRig hred hremm hser hguard hk
  have hmul := Rig.mul_real g (Rig.exp g a) (Rig.exp g a)
    ((Real.exp x') ^ (2 ^ k)) ((Real.exp x') ^ (2 ^ k)) hRig h1 h2
  have hval : ((Real.exp x') ^ (2 ^ k)) * ((Real.exp x') ^ (2 ^ k))
      = (Real.exp (x' + x')) ^ (2 ^ k) := by
    rw [← mul_pow, ← Real.exp_add]
  rw [hval] at hmul
  exact hmul

/-- THE ALPHA-SCALING, the named-hull door: with H_alpha (t = 2^k · x'), the
deployed exp door traps e^t itself (Real.exp_nat_mul). The squaring count k
and the reduction x' are the caller's named analysis debt; the engineering
fold is proven here. -/
theorem Rig_expScale_real (g : Rig) (a : Ball) (k : Nat) (t x' : ℝ)
    (hRig : g.ONE = twoPow g.S)
    (hred : Rig.holdsReal g (Rig.shrB g a k) x')
    (hremm : (0 : ℝ) ≤ (((expRemB g a k).m : Int) : ℝ))
    (hser : |Real.exp x'
        - genSumVal x' 1 1 (fun n => factI (n + 1)) (fun _ => false) 24|
      ≤ |x'| ^ 25 * ((1 + |x'|) + |x'| * |x'|) / (factI 25 : ℝ))
    (hguard : ¬ (Rig.mag g a > g.ONE * 256))
    (hk : (imax 0 ((bitLenI (Rig.mag g a) : Int) + 8 - (g.S : Int))).toNat = k)
    (halpha : t = ((2 ^ k : ℕ) : ℝ) * x') :
    Rig.holdsReal g (Rig.exp g a) (Real.exp t) := by
  have h1 := Rig_exp_real g a k x' hRig hred hremm hser hguard hk
  rw [halpha, Real.exp_natCast_mul]
  exact h1

/-! ## Stone 4: the log composite named, and the fuel-adequacy card. -/

/-- THE LOG COMPOSITE, named: the deployed lnPos IS log μ + e·(log 2) — the
mantissa log plus the exponent times the certified ln 2. logCert is that
composite with its two arms on the table for the card. -/
def logCert (g : Rig) (v : Int) : Ball := Rig.lnPos g v

/-- The log composite's front door, mirroring Rig_lnPos_real's hull
inventory verbatim — the mantissa containment, the series hull at μ, the
log-split hull, and the full ln 2 hull set included. -/
theorem Rig_log_real (g : Rig) (v : Int) (μ : ℝ)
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
    Rig.holdsReal g (logCert g v) (Real.log ((v:ℝ)/(twoPow g.S : ℝ))) := by
  unfold logCert
  exact Rig_lnPos_real g v μ hRig hnorm hguard hzzguard hremm hser hlog
    hzz2 hrem2 hln2

/-- THE FUEL-ADEQUACY CARD: one capstone consuming the full named-hull
inventory — H_atan at the rim, the sin and cos hulls at t, the exp series
hull with H_alpha, and the whole lnPos hull set — and concluding the
composite table: π, the second-quadrant sin and cos, e^t, and log v, all
five rows at once. Monty's green on this card means the engineering of all
four stones is closed and every analysis debt is on the table, named, none
hidden. -/
theorem Rig_O5_fuel_card (g : Rig) (a r : Ball) (v : Int) (k : Nat) (t x' μ : ℝ)
    (hRig : g.ONE = twoPow g.S)
    (hprem : (0 : ℝ) ≤ (((atanRemB g (Rig.ofRat g 1 1)).m : Int) : ℝ))
    (hatn : |Real.arctan 1
        - genSumVal ((1:ℝ) * (1:ℝ)) 1 1 (fun j => 2 * (j + 1) + 1)
            (fun j => j % 2 == 0) 96|
      ≤ genTermVal ((1:ℝ) * (1:ℝ)) 1 96 * ((1:ℝ) * (1:ℝ)) / 195)
    (hr : Rig.holdsReal g r t)
    (hsremm : (0 : ℝ) ≤ (((sinRemB g r).m : Int) : ℝ))
    (hcremm : (0 : ℝ) ≤ (((cosRemB g r).m : Int) : ℝ))
    (hsin : |Real.sin t
        - genSumVal (t * t) t t (fun n => factI (2 * (n + 1) + 1))
            (fun n => n % 2 == 0) 160|
      ≤ |t| ^ 323 / (factI 323 : ℝ))
    (hcos : |Real.cos t
        - genSumVal (t * t) 1 1 (fun n => factI (2 * (n + 1)))
            (fun n => n % 2 == 0) 160|
      ≤ |t| ^ 322 / (factI 322 : ℝ))
    (hred : Rig.holdsReal g (Rig.shrB g a k) x')
    (heremm : (0 : ℝ) ≤ (((expRemB g a k).m : Int) : ℝ))
    (hser : |Real.exp x'
        - genSumVal x' 1 1 (fun n => factI (n + 1)) (fun _ => false) 24|
      ≤ |x'| ^ 25 * ((1 + |x'|) + |x'| * |x'|) / (factI 25 : ℝ))
    (hguard : ¬ (Rig.mag g a > g.ONE * 256))
    (hk : (imax 0 ((bitLenI (Rig.mag g a) : Int) + 8 - (g.S : Int))).toNat = k)
    (halpha : t = ((2 ^ k : ℕ) : ℝ) * x')
    (hnorm : Rig.holdsReal g (lnPosM g v) μ)
    (hlguard : (Rig.add g (lnPosM g v) (Rig.ofInt g 1)).m
      > (Rig.add g (lnPosM g v) (Rig.ofInt g 1)).r)
    (hzzguard : (Rig.sub g (Rig.ofInt g 1)
        (Rig.mul g (lnPosZ g v) (lnPosZ g v))).m
      > (Rig.sub g (Rig.ofInt g 1)
        (Rig.mul g (lnPosZ g v) (lnPosZ g v))).r)
    (hlremm : (0 : ℝ) ≤ (((lnPosRemB g v).m : Int) : ℝ))
    (hserL : |Real.log μ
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
    Rig.holdsReal g (piCert g) Real.pi ∧
    Rig.holdsReal g (Rig.sinTaylor g r) (Real.sin (Real.pi - t)) ∧
    Rig.holdsReal g (Rig.neg g (Rig.cosTaylor g r)) (Real.cos (Real.pi - t)) ∧
    Rig.holdsReal g (Rig.exp g a) (Real.exp t) ∧
    Rig.holdsReal g (logCert g v) (Real.log ((v:ℝ)/(twoPow g.S : ℝ))) :=
  ⟨Rig_pi_real g hRig hprem hatn,
   Rig_sinQuad_real g r t hRig hr hsremm hsin,
   Rig_cosQuad_real g r t hRig hr hcremm hcos,
   Rig_expScale_real g a k t x' hRig hred heremm hser hguard hk halpha,
   Rig_log_real g v μ hRig hnorm hlguard hzzguard hlremm hserL hlog
     hzz2 hrem2 hln2⟩

/-! ### Kernel witnesses — the composites' bridge faces decided by the
kernel at mkRig 4 (the rational side only; the kernel cannot decide ℝ). -/

/-- The certificate's atan arm IS the tail ball at the rim, kernel-executed
at t = 1. -/
theorem wit_piCert_eq_tailBall :
    piCert (mkRig 4)
      = Rig.mul (mkRig 4) (Rig.ofInt (mkRig 4) 4)
          (tailBall (atanWalk (mkRig 4) (Rig.ofRat (mkRig 4) 1 1)).2
            (atanRemB (mkRig 4) (Rig.ofRat (mkRig 4) 1 1))) := by
  unfold piCert
  rw [atanCore_eq_tailBall]

/-- The log composite IS the 2·sum tail ball plus the e·ln 2 arm,
kernel-executed at v = 24. -/
theorem wit_logCert_eq_tailBall :
    logCert (mkRig 4) 24
      = Rig.add (mkRig 4)
          (tailBall (Rig.add (mkRig 4) (lnPosWalk (mkRig 4) 24).2
              (lnPosWalk (mkRig 4) 24).2) (lnPosRemB (mkRig 4) 24))
          (Rig.mul (mkRig 4) (Rig.ofInt (mkRig 4) (lnPosE (mkRig 4) 24))
            (Rig.ln2 (mkRig 4))) := by
  unfold logCert
  exact lnPos_eq_tailBall (mkRig 4) 24

/-! ### The notary: every theorem above, its axiom debt on the table. -/

#print axioms Rig_pi_real
#print axioms Rig_sinQuad_real
#print axioms Rig_cosQuad_real
#print axioms Rig_sinNeg_real
#print axioms Rig_cosNeg_real
#print axioms Rig_expTwo_real
#print axioms Rig_expScale_real
#print axioms Rig_log_real
#print axioms Rig_O5_fuel_card
#print axioms wit_piCert_eq_tailBall
#print axioms wit_logCert_eq_tailBall

end BallAlg2
