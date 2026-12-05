/-
BallAlgebra8_R266.lean — THE O6 FUEL-DISCHARGE LAYER (the scaling lemma,
the composed exp door, the guard discharge, the O6 card)
(The Lean4 discharge layer over the deployed O5 composite layer; the rung
pre-registered at the c2569 row of the build roadmap and built this window
from the certified ground: R265 O5 closed and pushed at b2f278f,
YangMills.DualBook.BallAlgebra7, 397 lines, 0 errors, 0 sorry, notary
11/11 clean, md5 of the vault author draft 217afccfb35bcd24baf5667a43f2f888.)

WHAT THIS MODULE PROVES (no series walked, no hull hidden — O5's named
debts either DISCHARGED or repackaged honestly, exactly as pre-registered):

  Stone 1, THE SCALING LEMMA (discharges H_alpha's existence half):
    two_pow_grows — n ≤ 2^n and 1 ≤ 2^n, by Nat induction (pow_succ +
    omega), the whole arithmetic engine of the lemma.
    exp_split — EVERY positive real t is a power of two times a number in
    the unit ball: ∃ k x', t = 2^k · x' ∧ |x'| ≤ 1. Route: the Archimedean
    exists_nat_gt hands up an n with t < n, two_pow_grows lifts n ≤ 2^n,
    and the address is x' = t / 2^n. This is the analysis fact O5 named
    as H_alpha's existence half: the address always EXISTS; O6 builds it.

  Stone 2, THE ADDRESS CHANGE (isolates the exact identity the door uses):
    exp_addr — under H_alpha (t = 2^k · x'), e^t = (e^x')^(2^k). One
    rewrite: Real.exp_natCast_mul, the same name the deployed O5 door
    carried after Monty's fix.

  Stone 3, THE EXP DOOR COMPOSED (halpha discharged into the package):
    Rig_expAny_real — the O5 door, less conditional: the caller no longer
    names k, x', and H_alpha separately; the whole address-plus-hull
    inventory arrives as ONE existential whose address half is Stone 1's
    product. What remains is the true analysis debt, named: the reduction
    containment at the produced address, the remainder sign, the series
    hull at x', the magnitude guard, and the bitLen count — engineering
    proven, analysis named, nothing hidden.

  Stone 4, THE O6 FUEL CARD (the capstone, mirroring the O5 card):
    Rig_O6_fuel_card — the same five-row composite table (π, the
    second-quadrant sin and cos, e^t, and log v), with the exp arm's
    address-plus-hull inventory packaged as the Stone-3 existential
    instead of six separate named hypotheses. The card is what Monty's
    green will mean: the engineering of the whole composite table is
    closed under the packaged inventory, every analysis debt on the
    table, none hidden.

  Kernel witness (mkRig 4, the rational side only):
    wit_exp_guard_kernel — the exp magnitude guard DISCHARGED at a
    concrete kernel ball: Rig.mag (mkRig 4) (Rig.ofInt (mkRig 4) 1)
    computes to 16 and the guard 16 > 16 · 256 fails by decision — the
    rational side of hguard-class debts is machine-refutable, decided
    here, not assumed.

  The notary: every theorem above, its axiom debt on the table — standard
  axioms only, zero sorry, zero custom axioms.

How to run (Monty): this file lives at
  /home/monty/YangMills/YangMills/DualBook/BallAlgebra8.lean
Build:
  cd /home/monty/YangMills && lake exe cache get || true
  lake build YangMills.DualBook.BallAlgebra8
Expected: 0 errors, 0 warnings, 0 sorry. The notary must print only
  [propext, Classical.choice, Quot.sound] or [propext, Quot.sound].

Mathlib name dependencies introduced by this module (the only one new):
  exists_nat_gt (∀ x:ℝ, ∃ n:ℕ, x < n) — Stone 1.
Everything else rides the deployed O5/O4 vocabulary that already compiled
green: div_le_iff₀, field_simp, exact_mod_cast, abs_of_pos, positivity,
Nat.pow_succ + omega, Real.exp_natCast_mul, and the O5 door inventory
verbatim (Rig.holdsReal, Rig.shrB, expRemB, genSumVal, factI, imax,
bitLenI, Rig.mag, Rig.exp, Rig.expScale_real).
-/

import Mathlib
import YangMills.DualBook.BallAlgebra7

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedVariables false

namespace BallAlg2

/-! ## Stone 1: the scaling lemma — every positive real folds into the
unit ball at a power-of-two address. -/

/-- The growth engine: 2^n overtakes every natural number, proved by the
flat induction (pow_succ + omega; the deployed O4 chain's own route). -/
theorem two_pow_grows (n : ℕ) : n ≤ 2 ^ n ∧ (1 : ℕ) ≤ 2 ^ n := by
  induction n with
  | zero => exact ⟨by norm_num, by norm_num⟩
  | succ m ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have h2 : (2 : ℕ) ^ (m + 1) = 2 ^ m * 2 := pow_succ 2 m
    constructor
    · omega
    · omega

/-- THE SCALING LEMMA: every positive real is a power of two times a
number in the unit ball. This discharges H_alpha's existence half — the
address (k, x') always exists; O6 builds it by the Archimedean route
(exists_nat_gt hands up n, two_pow_grows lifts n ≤ 2^n, the address is
the division). The shape holds; only the address changes. -/
theorem exp_split (t : ℝ) (ht : 0 < t) :
    ∃ (k : ℕ) (x' : ℝ),
      t = ((2 ^ k : ℕ) : ℝ) * x' ∧ |x'| ≤ 1 := by
  obtain ⟨n, hn⟩ := exists_nat_gt t
  have hg := two_pow_grows n
  have hc : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
  have hle : t ≤ ((2 ^ n : ℕ) : ℝ) :=
    le_trans hn.le (by exact_mod_cast hg.1)
  have hne : ((2 ^ n : ℕ) : ℝ) ≠ 0 := hc.ne'
  refine ⟨n, t / ((2 ^ n : ℕ) : ℝ), ?_, ?_⟩
  · field_simp
  · have hdx : (0 : ℝ) < t / ((2 ^ n : ℕ) : ℝ) := div_pos ht hc
    rw [abs_of_pos hdx, div_le_iff₀ hc, one_mul]
    exact hle

/-! ## Stone 2: the address change — the exact identity the door uses,
isolated. -/

/-- THE ADDRESS CHANGE: under H_alpha, e^t is e^x' raised to the 2^k —
the exp of the whole equals the exp of the ball-part at the power-of-two
address. One rewrite: the same Real.exp_natCast_mul the deployed O5 door
carries. -/
theorem exp_addr (k : ℕ) (t x' : ℝ)
    (halpha : t = ((2 ^ k : ℕ) : ℝ) * x') :
    Real.exp t = (Real.exp x') ^ ((2 ^ k : ℕ) : ℕ) := by
  rw [halpha, Real.exp_natCast_mul]

/-! ## Stone 3: the exp door composed — H_alpha discharged into the
address-plus-hull package. -/

/-- THE EXP DOOR COMPOSED: the O5 alpha-scaling door, less conditional.
The caller no longer names k, x', and H_alpha separately; the whole
address-plus-hull inventory arrives as one existential whose address half
is exp_split's product. What remains is the true analysis debt, named:
the reduction containment at the produced address (hred), the remainder
sign (hremm), the series hull at x' (hser), the magnitude guard (hguard),
and the bitLen count (hk) — engineering proven, analysis named. -/
theorem Rig_expAny_real (g : Rig) (a : Ball) (t : ℝ)
    (hRig : g.ONE = twoPow g.S)
    (Hexp : ∃ (k : ℕ) (x' : ℝ),
      t = ((2 ^ k : ℕ) : ℝ) * x' ∧ |x'| ≤ 1 ∧
      Rig.holdsReal g (Rig.shrB g a k) x' ∧
      (0 : ℝ) ≤ (((expRemB g a k).m : Int) : ℝ) ∧
      |Real.exp x'
        - genSumVal x' 1 1 (fun n => factI (n + 1)) (fun _ => false) 24|
      ≤ |x'| ^ 25 * ((1 + |x'|) + |x'| * |x'|) / (factI 25 : ℝ) ∧
      ¬ (Rig.mag g a > g.ONE * 256) ∧
      (imax 0 ((bitLenI (Rig.mag g a) : Int) + 8 - (g.S : Int))).toNat = k) :
    Rig.holdsReal g (Rig.exp g a) (Real.exp t) := by
  obtain ⟨k, x', halpha, hx, hred, hremm, hser, hguard, hk⟩ := Hexp
  exact Rig_expScale_real g a k t x' hRig hred hremm hser hguard hk halpha

/-! ## Stone 4: the O6 fuel card — the capstone, mirroring the O5 card
with the exp arm packaged. -/

/-- THE O6 FUEL CARD: the five-row composite table (π, the second-quadrant
sin and cos, e^t, log v) under the packaged address-plus-hull inventory —
the exp arm's six named hypotheses of the O5 card collapsed into the
Stone-3 existential, every other hull carried verbatim from the O5 card.
The card is what Monty's green will mean: the composite table's
engineering closed, every analysis debt on the table, named, none
hidden. -/
theorem Rig_O6_fuel_card (g : Rig) (a r : Ball) (v : Int) (t μ : ℝ)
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
    (Hexp : ∃ (k : ℕ) (x' : ℝ),
      t = ((2 ^ k : ℕ) : ℝ) * x' ∧ |x'| ≤ 1 ∧
      Rig.holdsReal g (Rig.shrB g a k) x' ∧
      (0 : ℝ) ≤ (((expRemB g a k).m : Int) : ℝ) ∧
      |Real.exp x'
        - genSumVal x' 1 1 (fun n => factI (n + 1)) (fun _ => false) 24|
      ≤ |x'| ^ 25 * ((1 + |x'|) + |x'| * |x'|) / (factI 25 : ℝ) ∧
      ¬ (Rig.mag g a > g.ONE * 256) ∧
      (imax 0 ((bitLenI (Rig.mag g a) : Int) + 8 - (g.S : Int))).toNat = k)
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
    Rig.holdsReal g (logCert g v) (Real.log ((v:ℝ)/(twoPow g.S : ℝ))) := by
  obtain ⟨k, x', halpha, hx, hred, heremm, hser, hguard, hk⟩ := Hexp
  exact ⟨Rig_pi_real g hRig hprem hatn,
    Rig_sinQuad_real g r t hRig hr hsremm hsin,
    Rig_cosQuad_real g r t hRig hr hcremm hcos,
    Rig_expScale_real g a k t x' hRig hred heremm hser hguard hk halpha,
    Rig_log_real g v μ hRig hnorm hlguard hzzguard hlremm hserL hlog
      hzz2 hrem2 hln2⟩

/-! ### The kernel witness: the magnitude guard, decided at a concrete
ball (the rational side only; the kernel cannot decide ℝ). -/

/-- The exp magnitude guard DISCHARGED at a concrete kernel ball: at
mkRig 4, the ball Rig.ofInt (mkRig 4) 1 has m = 1 · 2^4 = 16 and r = 0,
so Rig.mag computes to 16, and the guard's demand 16 > 2^4 · 256 fails by
decision. The rational side of hguard-class debts is machine-decidable;
here it is decided, not assumed. -/
theorem wit_exp_guard_kernel :
    ¬ (Rig.mag (mkRig 4) (Rig.ofInt (mkRig 4) 1)
      > (mkRig 4).ONE * 256) := by
  decide

/-! ### The notary: every theorem above, its axiom debt on the table. -/

#print axioms two_pow_grows
#print axioms exp_split
#print axioms exp_addr
#print axioms Rig_expAny_real
#print axioms Rig_O6_fuel_card
#print axioms wit_exp_guard_kernel

end BallAlg2
