/-
BallAlgebra13_R271.lean — THE MACHIN IDENTITY (the priced debt paid)
(The rung pre-registered at the R271 row of the build roadmap and chosen
from the DEBT LEDGER, not taste: R270 closed the front doors — log, sin,
cos — and priced exactly one named hypothesis for a compile window:
hMachin, the sworn seam between the rig's two co-certified pi machines
(Rig.pi the Machin form, piCert the four-arctans-of-one form). This
module PAYS that debt. After this window the front-door chain carries
no named Machin debt; what still resists is the analysis debt itself
(hser/hred, the Taylor remainder hulls), named, never smoothed.)

WHAT THE RUNG BUILDS
  Stone 1 — the branch instruments: positivity and the quarter-pi
    comparison for arctan, both from the monotone law and two values
    (arctan 0 = 0, arctan 1 = pi/4, both ancient). No iff-forms.
  Stone 2 — THE TAN LADDER, the most irreducible form of the identity:
    tan(2a) = 5/12 and tan(4a) = 120/119 from the addition formula on
    tan(arctan x) = x alone — every rung pure rational arithmetic,
    norm_num closes each; no double-angle name needed, one identity
    (Real.tan_add) does the whole ladder.
  Stone 3 — the branch pinned: 2a = arctan(5/12) by arctan_tan inside
    the open half (a < pi/4 by monotonicity), hence 4a < pi/2 by the
    same comparison one rung up — the arctan comparisons do ALL branch
    work; tan is never trusted to pick a quadrant.
  Stone 4 — the difference: tan(4a - b) = 1 by tan_add and tan_neg on
    the ladder values (120/119 - 1/239 over 1 + 120/(119*239) —
    numerator 28561, denominator 28561, THE LADDER ENDS ON ONE), the
    branch pinned again inside the strip, so 4a - b = arctan(tan) =
    arctan(1) = pi/4.
  Stone 5 — THE HEAD: 16a - 4b = 4(4a - b) = pi. THE PROOF NEVER
    COMPUTES PI — it proves the two ladders agree.
  Stone 6 — the doors composed unconditional: Rig_piMachin_real',
    Rig.sin_real', Rig.cos_real' — the deployed-green hull inventories
    carried VERBATIM from BallAlgebra12 (statements machine-trusted at
    f2afe48), hMachin GONE, discharged by machin_pi.

MATHLIB NAME RISKS (the run card's one-name lookups):
  Real.arctan_strictMono (the monotone law — fallback
  Real.strictMono_arctan / monotone arctan lemmas), Real.tan_add,
  Real.tan_neg (fallback: express 4a - b as 4a + -b and unfold neg
  through sin/cos), Real.tan_arctan, Real.arctan_tan, Real.arctan_one
  (deployed-green in BallAlgebra7 at b2f278f — zero risk),
  Real.arctan_zero, Real.pi_pos (all ancient). The head's closing step
  is norm_num on 4 * (pi / 4) = pi (fallback field_simp).
-/
import Mathlib
import YangMills.DualBook.BallAlgebra12

set_option maxHeartbeats 1000000

namespace BallAlg2

/-! ## Stone 1: the branch instruments (monotone arctan, two values) -/

/-- Positivity of arctan on positives: arctan 0 = 0 and the monotone
law — the only two facts needed. -/
theorem arctan_pos_of_pos {x : ℝ} (h : 0 < x) : 0 < Real.arctan x := by
  have h1 : Real.arctan 0 < Real.arctan x := Real.arctan_strictMono h
  rwa [Real.arctan_zero] at h1

/-- The quarter-pi comparison: anything under 1 has arctan under
pi/4 — the branch instrument for every bound in this module. -/
theorem arctan_lt_pi_div_four_of_lt_one {x : ℝ} (h1 : x < 1) :
    Real.arctan x < Real.pi / 4 := by
  have h : Real.arctan x < Real.arctan 1 := Real.arctan_strictMono h1
  rwa [Real.arctan_one] at h

private lemma ne_odd_pi_div_two {x : ℝ}
    (hlo : -(Real.pi / 2) < x) (hhi : x < Real.pi / 2) :
    ∀ k : ℤ, x ≠ (2 * (k : ℝ) + 1) * Real.pi / 2 := by
  intro k hk
  have hp := Real.pi_pos
  rcases le_or_gt (0 : ℤ) k with h | h
  · have hk' : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast h
    nlinarith
  · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
    nlinarith

/-! ## Stone 2: the tan ladder (one identity, three rational rungs) -/

/-- LADDER RUNG ONE: tan(2a) = 5/12 where a = arctan(1/5) — the
addition formula alone, closed by norm_num. -/
theorem tan_two_arctan_one_fifth :
    Real.tan (2 * Real.arctan ((1 : ℝ) / (5 : ℝ))) = (5 : ℝ) / (12 : ℝ) := by
  have h : (2 : ℝ) * Real.arctan ((1 : ℝ) / (5 : ℝ))
      = Real.arctan ((1 : ℝ) / (5 : ℝ)) + Real.arctan ((1 : ℝ) / (5 : ℝ)) := by
    ring
  have ha0 : (0 : ℝ) < Real.arctan ((1 : ℝ) / (5 : ℝ)) :=
    arctan_pos_of_pos (by norm_num)
  have ha1 : Real.arctan ((1 : ℝ) / (5 : ℝ)) < Real.pi / 4 :=
    arctan_lt_pi_div_four_of_lt_one (by norm_num)
  have hp := Real.pi_pos
  have hne := ne_odd_pi_div_two (by linarith : -(Real.pi / 2) < Real.arctan ((1 : ℝ) / (5 : ℝ)))
    (by linarith : Real.arctan ((1 : ℝ) / (5 : ℝ)) < Real.pi / 2)
  rw [h, Real.tan_add (Or.inl ⟨hne, hne⟩), Real.tan_arctan]
  norm_num

/-- LADDER RUNG TWO: tan(4a) = 120/119 — the same identity one rung
up, on the rung-one value. -/
theorem tan_four_arctan_one_fifth :
    Real.tan (4 * Real.arctan ((1 : ℝ) / (5 : ℝ))) = (120 : ℝ) / (119 : ℝ) := by
  have h : (4 : ℝ) * Real.arctan ((1 : ℝ) / (5 : ℝ))
      = (2 : ℝ) * Real.arctan ((1 : ℝ) / (5 : ℝ))
        + (2 : ℝ) * Real.arctan ((1 : ℝ) / (5 : ℝ)) := by
    ring
  have ha0 : (0 : ℝ) < Real.arctan ((1 : ℝ) / (5 : ℝ)) :=
    arctan_pos_of_pos (by norm_num)
  have ha1 : Real.arctan ((1 : ℝ) / (5 : ℝ)) < Real.pi / 4 :=
    arctan_lt_pi_div_four_of_lt_one (by norm_num)
  have hp := Real.pi_pos
  have hne := ne_odd_pi_div_two (by linarith : -(Real.pi / 2) < (2 : ℝ) * Real.arctan ((1 : ℝ) / (5 : ℝ)))
    (by linarith : (2 : ℝ) * Real.arctan ((1 : ℝ) / (5 : ℝ)) < Real.pi / 2)
  rw [h, Real.tan_add (Or.inl ⟨hne, hne⟩), tan_two_arctan_one_fifth]
  norm_num

/-! ## Stone 3: the branch pinned (the arctan comparisons do all
branch work; tan is never trusted to pick a quadrant) -/

/-- 2a = arctan(5/12) exactly: a sits in the open half so arctan
undoes tan, and the rung-one value rides inside. -/
theorem two_arctan_one_fifth_eq_arctan :
    (2 : ℝ) * Real.arctan ((1 : ℝ) / (5 : ℝ))
      = Real.arctan ((5 : ℝ) / (12 : ℝ)) := by
  have h0 : (0 : ℝ) < Real.arctan ((1 : ℝ) / (5 : ℝ)) :=
    arctan_pos_of_pos (by norm_num)
  have hlt : Real.arctan ((1 : ℝ) / (5 : ℝ)) < Real.pi / 4 :=
    arctan_lt_pi_div_four_of_lt_one (by norm_num)
  have hp := Real.pi_pos
  have hlo : -(Real.pi / 2) < (2 : ℝ) * Real.arctan ((1 : ℝ) / (5 : ℝ)) := by
    linarith
  have hhi : (2 : ℝ) * Real.arctan ((1 : ℝ) / (5 : ℝ)) < Real.pi / 2 := by
    linarith
  have h := Real.arctan_tan hlo hhi
  rw [tan_two_arctan_one_fifth] at h
  exact h.symm

/-- 4a < pi/2: the branch fact for the difference step, one comparison
up the same ladder (arctan(5/12) < pi/4 since 5/12 < 1). -/
theorem four_arctan_one_fifth_lt_pi_div_two :
    (4 : ℝ) * Real.arctan ((1 : ℝ) / (5 : ℝ)) < Real.pi / 2 := by
  have h := arctan_lt_pi_div_four_of_lt_one
    (by norm_num : (5 : ℝ) / (12 : ℝ) < 1)
  rw [← two_arctan_one_fifth_eq_arctan] at h
  linarith

/-! ## Stone 4: the difference (the ladder ends on one) -/

/-- LADDER RUNG THREE: tan(4a - b) = 1 where b = arctan(1/239) —
(120/119 - 1/239) / (1 + 120/(119*239)); the numerator is
120*239 - 119 = 28561, the denominator is 119*239 + 120 = 28561,
AND THE LADDER ENDS ON ONE. -/
theorem tan_four_arctan_one_fifth_sub_arctan_one_239 :
    Real.tan ((4 : ℝ) * Real.arctan ((1 : ℝ) / (5 : ℝ))
      - Real.arctan ((1 : ℝ) / (239 : ℝ))) = 1 := by
  have hn : (4 : ℝ) * Real.arctan ((1 : ℝ) / (5 : ℝ))
        - Real.arctan ((1 : ℝ) / (239 : ℝ))
      = (4 : ℝ) * Real.arctan ((1 : ℝ) / (5 : ℝ))
        + -(Real.arctan ((1 : ℝ) / (239 : ℝ))) := by
    ring
  have ha0 : (0 : ℝ) < Real.arctan ((1 : ℝ) / (5 : ℝ)) :=
    arctan_pos_of_pos (by norm_num)
  have h4lt := four_arctan_one_fifth_lt_pi_div_two
  have hb0 : (0 : ℝ) < Real.arctan ((1 : ℝ) / (239 : ℝ)) :=
    arctan_pos_of_pos (by norm_num)
  have hb1 : Real.arctan ((1 : ℝ) / (239 : ℝ)) < Real.pi / 4 :=
    arctan_lt_pi_div_four_of_lt_one (by norm_num)
  have hp := Real.pi_pos
  have hne1 := ne_odd_pi_div_two (by linarith : -(Real.pi / 2) < (4 : ℝ) * Real.arctan ((1 : ℝ) / (5 : ℝ))) h4lt
  have hne2 := ne_odd_pi_div_two (by linarith : -(Real.pi / 2) < -Real.arctan ((1 : ℝ) / (239 : ℝ)))
    (by linarith : -Real.arctan ((1 : ℝ) / (239 : ℝ)) < Real.pi / 2)
  rw [hn, Real.tan_add (Or.inl ⟨hne1, hne2⟩), Real.tan_neg, tan_four_arctan_one_fifth,
    Real.tan_arctan]
  norm_num

/-- THE QUARTER-PI KEY: 4a - b = pi/4 — the difference sits inside the
strip (4a < pi/2 by the ladder, b positive and small), arctan undoes
tan, and arctan(1) = pi/4. -/
theorem four_arctan_sub_arctan_eq_pi_div_four :
    (4 : ℝ) * Real.arctan ((1 : ℝ) / (5 : ℝ))
      - Real.arctan ((1 : ℝ) / (239 : ℝ)) = Real.pi / 4 := by
  have hαpos : (0 : ℝ) < Real.arctan ((1 : ℝ) / (5 : ℝ)) :=
    arctan_pos_of_pos (by norm_num)
  have hβpos : (0 : ℝ) < Real.arctan ((1 : ℝ) / (239 : ℝ)) :=
    arctan_pos_of_pos (by norm_num)
  have hβlt : Real.arctan ((1 : ℝ) / (239 : ℝ)) < Real.pi / 4 :=
    arctan_lt_pi_div_four_of_lt_one (by norm_num)
  have h4lt := four_arctan_one_fifth_lt_pi_div_two
  have hp := Real.pi_pos
  have h4pos : (0 : ℝ) < (4 : ℝ) * Real.arctan ((1 : ℝ) / (5 : ℝ)) := by
    linarith
  have hlo : -(Real.pi / 2) < (4 : ℝ) * Real.arctan ((1 : ℝ) / (5 : ℝ))
      - Real.arctan ((1 : ℝ) / (239 : ℝ)) := by
    linarith
  have hhi : (4 : ℝ) * Real.arctan ((1 : ℝ) / (5 : ℝ))
      - Real.arctan ((1 : ℝ) / (239 : ℝ)) < Real.pi / 2 := by
    linarith
  have h := Real.arctan_tan hlo hhi
  rw [tan_four_arctan_one_fifth_sub_arctan_one_239, Real.arctan_one] at h
  linarith

/-! ## Stone 5: THE MACHIN IDENTITY -/

/-- THE MACHIN IDENTITY: 16 arctan(1/5) - 4 arctan(1/239) = pi —
the sworn seam between the rig's two co-certified pi machines, PAID.
16a - 4b = 4(4a - b) = 4(pi/4) = pi. THE PROOF NEVER COMPUTES PI —
it proves the two ladders agree. -/
theorem machin_pi :
    (16 : ℝ) * Real.arctan ((1 : ℝ) / (5 : ℝ))
      - (4 : ℝ) * Real.arctan ((1 : ℝ) / (239 : ℝ)) = Real.pi := by
  have h := four_arctan_sub_arctan_eq_pi_div_four
  have h16 : (16 : ℝ) * Real.arctan ((1 : ℝ) / (5 : ℝ))
        - (4 : ℝ) * Real.arctan ((1 : ℝ) / (239 : ℝ))
      = (4 : ℝ) * ((4 : ℝ) * Real.arctan ((1 : ℝ) / (5 : ℝ))
        - Real.arctan ((1 : ℝ) / (239 : ℝ))) := by
    ring
  rw [h16, h]
  ring

/-! ## Stone 6: the doors composed unconditional (the deployed-green
hull inventories carried VERBATIM from BallAlgebra12, hMachin GONE) -/

/-- THE UNCONDITIONAL PI DOOR: Rig_piMachin_real with hMachin
DISCHARGED by machin_pi — the deployed hull inventory verbatim, the
named hypothesis gone, the seam paid. -/
theorem Rig_piMachin_real' (g : Rig)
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
      > shrI g.ONE 1 + shrI g.ONE 10)) :
    Rig.holdsReal g (Rig.pi g) Real.pi :=
  Rig_piMachin_real g hRig hremmA hatnA hguardA hremmB hatnB hguardB machin_pi

/-- THE UNCONDITIONAL SIN DOOR: Rig.sin_real with hMachin DISCHARGED —
the deployed hull inventory verbatim, the front door total. -/
theorem Rig.sin_real' (g : Rig) (a : Ball) (x : ℝ)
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
  Rig.sin_real g a x hRig hremmA hatnA hguardA hremmB hatnB hguardB machin_pi
    hx hred hsinm hcosm hsin hcos

/-- THE UNCONDITIONAL COS DOOR: the cos twin of the sin door. -/
theorem Rig.cos_real' (g : Rig) (a : Ball) (x : ℝ)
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
  Rig.cos_real g a x hRig hremmA hatnA hguardA hremmB hatnB hguardB machin_pi
    hx hred hsinm hcosm hsin hcos

/-! ## The notary -/

#print axioms arctan_pos_of_pos
#print axioms arctan_lt_pi_div_four_of_lt_one
#print axioms tan_two_arctan_one_fifth
#print axioms tan_four_arctan_one_fifth
#print axioms two_arctan_one_fifth_eq_arctan
#print axioms four_arctan_one_fifth_lt_pi_div_two
#print axioms tan_four_arctan_one_fifth_sub_arctan_one_239
#print axioms four_arctan_sub_arctan_eq_pi_div_four
#print axioms machin_pi
#print axioms Rig_piMachin_real'
#print axioms Rig.sin_real'
#print axioms Rig.cos_real'

end BallAlg2
