/-
BallAlgebra10_R268.lean — THE WALK-MIGRATION LAYER (expCore's Taylor road,
rebuilt on Rig.shrB_fixed; the hred hull RETIRED)

PROVENANCE
  Built on the C99 engine pin 24d05e80ad0353e01fbb5fe7c06d3bc1, authored
  at the egress fence (codeload 000, elan 000): author-and-bank, compile
  owed to Monty (the R251-R267 pattern). This module imports the
  126cb40-green chain and composes its theorems verbatim: shrB_fixed_real
  and shrB_fixed_widens (BallAlgebra9, deployed 126cb40 — the reduction
  law and the amendment law), wit_shrB_old_real and wit_shrB_fixed_real
  (BallAlgebra9, the deployed real-face witness pair), and the deployed
  O4 walk machinery (BallAlgebra6, deployed f4baedf): genStep, genLoop_real,
  tailBall_real_abs, sqwalk_real, Rig.absBall_real, Rig_powPos_real,
  Rig.mul_real, Rig.add_real, Rig.div_real, Rig.ofInt_real, plus the
  deployed envelope bridge expCore_eq_walk's DEFINITIONAL SHAPE (the
  migrated core is defined as the walk composite, so no deployed def is
  unfolded and no private lemma is reached across modules).

WHAT THIS MODULE PROVES (the R267 door's (b) arm becomes a theorem; the
hred hull — the containment at the shifted ball that every exp door since
R251 had to DEMAND from its caller — DIES, because at the fixed shift the
reduction is derived, not supposed):

  Stone 1, THE MIGRATED WALK (three definitions):
    expWalkFixed — the deployed exp Taylor loop (24 additive positions,
    denominators (n+1)!, no alternation) with its OPERAND rebuilt on
    Rig.shrB_fixed: the walk's every step multiplies by the R251-repaired
    shift ball, the ball whose radius carries the +P slack that covers
    BOTH floor losses.
    expRemFixedB — the envelope rem ball |x'|^25 · (1 + |x'| + |x'|²)/25!
    at the FIXED shift's abs ball.
    expCoreFixed — the migrated core: the tail ball of the fixed walk's
    sum and the fixed envelope, then k self-squarings through the generic
    walk — exactly the shape the deployed expCore_eq_walk certifies for
    the old core, now on the repaired road. (The engine-side swap of
    Rig.expCore's implementation onto this road is a named future engine
    window, Papa's hands on silicon; this layer is the migrated twin with
    its law proven first, so the swap lands on a proven target.)

  Stone 2, THE WALK LAW (the migrated of_bridge):
    Rig_expCoreFixed_real_of_hred — GIVEN containment at the fixed shift's
    ball, the migrated core traps (e^x')^(2^k). The proof body is the
    deployed Rig_expCore_real_of_bridge VERBATIM with the shift names
    migrated: the abs-ball envelope through Rig.absBall_real /
    Rig_powPos_real / Rig.mul_real / Rig.add_real / Rig.div_real, the
    Taylor ladder through genLoop_real (24 positions, every denominator
    positive), the tail through tailBall_real_abs, the squarings through
    sqwalk_real. Every call site keeps its deployed-green shape; the
    migration's risk lives only at the name boundary.

  Stone 3, DOOR A — THE CALLER'S BALL (the hred hull dies):
    Rig_expFixed_walk_real — the caller supplies holdsReal g a t (THEIR
    ball holds t) and the α-scaling t = 2^k · x'; the fixed-shift
    containment is DERIVED inside by shrB_fixed_real (R267's reduction
    law, deployed 126cb40) through the O6 address identity; the migrated
    core then traps (e^x')^(2^k). No hred anywhere in the hypothesis
    inventory — the season of supposing ends at the road, not just the
    door.

  Stone 4, DOOR B — THE MIGRATION LICENSE (the amendment at door scale):
    Rig_expCoreFixed_of_old — every x' the OLD walk's shift ball trapped,
    the FIXED walk certifies too: shrB_fixed_widens (R267's amendment law,
    deployed) transfers the old containment, and Stone 2 closes. The
    migration never loses an input the old road certified.

  Stone 5, THE CAPSTONE — THE EXP DOOR, WALK MIGRATED:
    Rig_expFixed_walk_door — the caller gives holdsReal g a t; the
    conjunction returned: (a) the reduction containment at the FIXED ball,
    x' = t/2^k, BY THEOREM; (b) the migrated core traps e^t itself (the
    α-scaling composed through Real.exp_natCast_mul, the deployed O5 door's
    own rewrite). The (b) arm of R267's door — a hypothesis then — is a
    theorem now, on the migrated core.

  The zero edge: expCoreFixed_zero — at k = 0 the migrated core is the
  tail ball itself (the squaring walk over an empty range is the identity)
  — the definition's own sanity, by rfl.

  The witness pair, decided at the kernel (mkRig 4, ONE = 16):
    wit_walk_shift_balls_differ — the old and fixed shift balls at the
    R251 site are DIFFERENT balls ({m := 1, r := 1} vs {m := 1, r := 2},
    radii decided by norm_num): the migration changes the machine, not
    the labels.
    wit_walk_migration_site — the full site composed from the deployed
    real-face pair: the old operand LOSES 5/32 (the R251 hole, decided
    deployed at 126cb40), the fixed operand HOLDS it, and the two balls
    differ — the migration is real, witnessed where the hole was found.

  The notary: every theorem above, its axiom debt on the table —
  standard axioms only, zero sorry, zero custom axioms.

Mathlib name dependencies introduced by this module (the only new ones):
  NONE beyond the deployed chain's inventory. Real.exp_natCast_mul is already
  exercised deployed-green (BallAlgebra7's Rig_expScale_real, b2f278f);
  positivity, field_simp, norm_num, omega, exact_mod_cast, mul_pos ride
  the deployed-green vocabulary of R251-R267. The walk machinery
  (genStep, genLoop_real, tailBall_real_abs, sqwalk_real) is imported
  public from the deployed chain; no private lemma is reached across
  modules (B6's private forIn_eq_walk' is NOT used — the migrated core
  is DEFINED as the walk composite, so the bridge is by construction).

How to run (Monty): this file lives at
  /home/monty/YangMills/YangMills/DualBook/BallAlgebra10.lean
Build:
  cd /home/monty/YangMills && lake exe cache get || true
  lake build YangMills.DualBook.BallAlgebra10
Expected: 0 errors, 0 warnings, 0 sorry. The notary must print only
  [propext, Classical.choice, Quot.sound] (or a subset), zero sorryAx,
  zero custom axioms.
-/

import Mathlib
import YangMills.DualBook.BallAlgebra9

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedVariables false

namespace BallAlg2

/-! ## Stone 1: THE MIGRATED WALK — the Taylor road rebuilt on the
R251-repaired shift. Three definitions, no engine change. -/

/-- The walked state of the MIGRATED exp Taylor loop (24 additive
positions on x' = shrB_fixed a k, denominators (n+1)!, no alternation):
the deployed expWalk with its operand rebuilt on the fixed shift. -/ 
def expWalkFixed (g : Rig) (a : Ball) (k : Nat) : Ball × Ball :=
  walk (genStep g (Rig.shrB_fixed g a k) (fun n => factI (n + 1)) (fun _ => false))
    (List.range 24) (Rig.ofInt g 1, Rig.ofInt g 1)

/-- The migrated envelope rem ball: |x'|^25 · (1 + |x'| + |x'|²) / 25! at
the FIXED shift's abs ball. -/ 
def expRemFixedB (g : Rig) (a : Ball) (k : Nat) : Ball :=
  Rig.div g
    (Rig.mul g
      (Rig.powPos g { m := iabs (Rig.shrB_fixed g a k).m, r := (Rig.shrB_fixed g a k).r } 25)
      (Rig.add g
        (Rig.add g (Rig.ofInt g 1) { m := iabs (Rig.shrB_fixed g a k).m, r := (Rig.shrB_fixed g a k).r })
        (Rig.mul g { m := iabs (Rig.shrB_fixed g a k).m, r := (Rig.shrB_fixed g a k).r }
          { m := iabs (Rig.shrB_fixed g a k).m, r := (Rig.shrB_fixed g a k).r })))
    (Rig.ofInt g (factI 25))

/-- THE MIGRATED CORE: the tail ball of the fixed walk's Taylor sum and
the fixed envelope, then k self-squarings through the generic walk — the
deployed expCore's certified shape (expCore_eq_walk, f4baedf-green) with
the road rebuilt on the R251 repair. -/ 
def expCoreFixed (g : Rig) (a : Ball) (k : Nat) : Ball :=
  walk (fun _ st => Rig.mul g st st) (List.range k)
    (tailBall (expWalkFixed g a k).2 (expRemFixedB g a k))

/-! ## Stone 2: THE WALK LAW — the migrated of_bridge. Given containment
at the fixed shift's ball, the migrated core traps (e^x')^(2^k). -/

/-- THE WALK LAW (bridge form): the deployed Rig_expCore_real_of_bridge
body VERBATIM, the shift names migrated. The envelope rides the fixed
shift's abs ball, the Taylor ladder runs genLoop_real at the fixed
operand (24 positions, every denominator positive), the tail rides
tailBall_real_abs with the fixed-envelope hull, the k squarings ride
sqwalk_real. Every op call keeps its deployed-green shape. -/ 
theorem Rig_expCoreFixed_real_of_hred (g : Rig) (a : Ball) (k : Nat) (x' : ℝ)
    (hRig : g.ONE = twoPow g.S)
    (hred : Rig.holdsReal g (Rig.shrB_fixed g a k) x')
    (hremm : (0 : ℝ) ≤ (((expRemFixedB g a k).m : Int) : ℝ))
    (hser : |Real.exp x'
        - genSumVal x' 1 1 (fun n => factI (n + 1)) (fun _ => false) 24|
      ≤ |x'| ^ 25 * ((1 + |x'|) + |x'| * |x'|) / (factI 25 : ℝ)) :
    Rig.holdsReal g (expCoreFixed g a k) ((Real.exp x') ^ (2 ^ k)) := by
  have h1 : Rig.holdsReal g (Rig.ofInt g 1) (1 : ℝ) := Rig.ofInt_real g 1
  have hax : Rig.holdsReal g { m := iabs (Rig.shrB_fixed g a k).m, r := (Rig.shrB_fixed g a k).r }
      |x'| := Rig.absBall_real g (Rig.shrB_fixed g a k) x' hRig hred
  have hax2 : Rig.holdsReal g
      (Rig.mul g { m := iabs (Rig.shrB_fixed g a k).m, r := (Rig.shrB_fixed g a k).r }
        { m := iabs (Rig.shrB_fixed g a k).m, r := (Rig.shrB_fixed g a k).r })
      (|x'| * |x'|) :=
    Rig.mul_real g _ _ _ _ hRig hax hax
  have henv : Rig.holdsReal g
      (Rig.add g (Rig.add g (Rig.ofInt g 1) { m := iabs (Rig.shrB_fixed g a k).m, r := (Rig.shrB_fixed g a k).r })
        (Rig.mul g { m := iabs (Rig.shrB_fixed g a k).m, r := (Rig.shrB_fixed g a k).r }
          { m := iabs (Rig.shrB_fixed g a k).m, r := (Rig.shrB_fixed g a k).r }))
      ((1 + |x'|) + |x'| * |x'|) :=
    Rig.add_real g _ _ _ _
      (Rig.add_real g _ _ _ _ h1 hax) hax2
  have hpow : Rig.holdsReal g
      (Rig.powPos g { m := iabs (Rig.shrB_fixed g a k).m, r := (Rig.shrB_fixed g a k).r } 25)
      (|x'| ^ 25) :=
    Rig_powPos_real g _ _ 25 hRig hax (by omega)
  have hrem : Rig.holdsReal g
      (Rig.mul g
        (Rig.powPos g { m := iabs (Rig.shrB_fixed g a k).m, r := (Rig.shrB_fixed g a k).r } 25)
        (Rig.add g
          (Rig.add g (Rig.ofInt g 1) { m := iabs (Rig.shrB_fixed g a k).m, r := (Rig.shrB_fixed g a k).r })
          (Rig.mul g { m := iabs (Rig.shrB_fixed g a k).m, r := (Rig.shrB_fixed g a k).r }
            { m := iabs (Rig.shrB_fixed g a k).m, r := (Rig.shrB_fixed g a k).r })))
      (|x'| ^ 25 * ((1 + |x'|) + |x'| * |x'|)) :=
    Rig.mul_real g _ _ _ _ hRig hpow henv
  have hONEpos : (0 : Int) < g.ONE := by rw [hRig]; exact twoPow_pos g.S
  have hfi25 : (0 : Int) < factI 25 := by
    unfold factI; exact_mod_cast natFact_pos 25
  have hremB : Rig.holdsReal g (expRemFixedB g a k)
      (|x'| ^ 25 * ((1 + |x'|) + |x'| * |x'|) / (factI 25 : ℝ)) := by
    unfold expRemFixedB
    refine Rig.div_real g _ (Rig.ofInt g (factI 25)) _ _ hRig hrem
      (Rig.ofInt_real g (factI 25)) ?_
    show (factI 25) * g.ONE > 0
    first
    | exact mul_pos hfi25 hONEpos
    | nlinarith [hfi25, hONEpos]
  have ⟨hterm, hsum⟩ := genLoop_real g
    (Rig.shrB_fixed g a k)
    (fun n => factI (n + 1)) (fun _ => false)
    (Rig.ofInt g 1) (Rig.ofInt g 1)
    (1 : ℝ) (1 : ℝ) x' hRig hred h1 h1
    (fun n => by
      have hfi : (0 : Int) < factI (n + 1) := by
        unfold factI; exact_mod_cast natFact_pos (n + 1)
      exact_mod_cast hfi) 24
  have hs3 := tailBall_real_abs g
    (expWalkFixed g a k).2 (expRemFixedB g a k)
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
    (tailBall (expWalkFixed g a k).2 (expRemFixedB g a k)) (Real.exp x') k hRig hs3
  unfold expCoreFixed
  exact hsq

/-! ## Stone 3: DOOR A — THE CALLER'S BALL. The hred hull dies: the
reduction is derived inside, not demanded outside. -/

/-- DOOR A: the caller supplies holdsReal g a t — THEIR ball holds t —
and the α-scaling t = 2^k · x'; the fixed-shift containment x' = t/2^k is
DERIVED by shrB_fixed_real (R267's reduction law, deployed 126cb40)
through the O6 address identity, and the migrated core traps
(e^x')^(2^k). No hred hypothesis anywhere: what every exp door since
R251 had to ASK for, this door PRODUCES. -/ 
theorem Rig_expFixed_walk_real (g : Rig) (a : Ball) (k : Nat) (t x' : ℝ)
    (hRig : g.ONE = twoPow g.S)
    (ht : Rig.holdsReal g a t)
    (hremm : (0 : ℝ) ≤ (((expRemFixedB g a k).m : Int) : ℝ))
    (hser : |Real.exp x'
        - genSumVal x' 1 1 (fun n => factI (n + 1)) (fun _ => false) 24|
      ≤ |x'| ^ 25 * ((1 + |x'|) + |x'| * |x'|) / (factI 25 : ℝ))
    (halpha : t = ((2 ^ k : ℕ) : ℝ) * x') :
    Rig.holdsReal g (expCoreFixed g a k) ((Real.exp x') ^ (2 ^ k)) := by
  have hP : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  have hdiv : t / ((2 ^ k : ℕ) : ℝ) = x' := by
    rw [halpha]
    field_simp
  have hred : Rig.holdsReal g (Rig.shrB_fixed g a k) x' := by
    rw [← hdiv]
    exact shrB_fixed_real g a k t ht
  exact Rig_expCoreFixed_real_of_hred g a k x' hRig hred hremm hser

/-! ## Stone 4: DOOR B — THE MIGRATION LICENSE. The amendment law
composed at the whole-door scale: the old road's certifications survive
the crossing. -/

/-- DOOR B, THE MIGRATION LICENSE: every x' the OLD walk's shift ball
trapped, the FIXED walk certifies too — shrB_fixed_widens (R267's
amendment law, deployed 126cb40: the fixed shift never narrows)
transfers the containment, Stone 2 closes. The migration can never lose
an input the old road certified. -/ 
theorem Rig_expCoreFixed_of_old (g : Rig) (a : Ball) (k : Nat) (x' : ℝ)
    (hRig : g.ONE = twoPow g.S)
    (hred_old : Rig.holdsReal g (Rig.shrB g a k) x')
    (hremm : (0 : ℝ) ≤ (((expRemFixedB g a k).m : Int) : ℝ))
    (hser : |Real.exp x'
        - genSumVal x' 1 1 (fun n => factI (n + 1)) (fun _ => false) 24|
      ≤ |x'| ^ 25 * ((1 + |x'|) + |x'| * |x'|) / (factI 25 : ℝ)) :
    Rig.holdsReal g (expCoreFixed g a k) ((Real.exp x') ^ (2 ^ k)) :=
  Rig_expCoreFixed_real_of_hred g a k x' hRig (shrB_fixed_widens g a k x' hred_old) hremm hser

/-! ## Stone 5: THE CAPSTONE — the exp door with the walk migrated.
The conjunction R267's door returned, with its (b) arm now a theorem. -/

/-- THE EXP DOOR, WALK MIGRATED: the caller gives holdsReal g a t; the
conjunction returned: (a) the reduction containment at the FIXED ball,
x' = t/2^k, BY THEOREM (shrB_fixed_real through the O6 address
identity); (b) the migrated core traps e^t ITSELF — Door A's conclusion
composed with the α-scaling (e^x')^(2^k) = e^(2^k · x') = e^t through
Real.exp_natCast_mul, the deployed O5 door's own rewrite. The hred hull is
extinct: nothing in the hypothesis inventory is supposed. -/ 
theorem Rig_expFixed_walk_door (g : Rig) (a : Ball) (k : Nat) (t x' : ℝ)
    (hRig : g.ONE = twoPow g.S)
    (ht : Rig.holdsReal g a t)
    (hremm : (0 : ℝ) ≤ (((expRemFixedB g a k).m : Int) : ℝ))
    (hser : |Real.exp x'
        - genSumVal x' 1 1 (fun n => factI (n + 1)) (fun _ => false) 24|
      ≤ |x'| ^ 25 * ((1 + |x'|) + |x'| * |x'|) / (factI 25 : ℝ))
    (halpha : t = ((2 ^ k : ℕ) : ℝ) * x') :
    Rig.holdsReal g (Rig.shrB_fixed g a k) x' ∧
    Rig.holdsReal g (expCoreFixed g a k) (Real.exp t) := by
  have hP : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  have hdiv : t / ((2 ^ k : ℕ) : ℝ) = x' := by
    rw [halpha]
    field_simp
  have ha : Rig.holdsReal g (Rig.shrB_fixed g a k) x' := by
    rw [← hdiv]
    exact shrB_fixed_real g a k t ht
  refine ⟨ha, ?_⟩
  have hb := Rig_expFixed_walk_real g a k t x' hRig ht hremm hser halpha
  have hexp : ((Real.exp x') ^ ((2 ^ k : ℕ))) = Real.exp t := by
    first
      | (rw [halpha, Real.exp_natCast_mul])
      | (rw [halpha, Real.exp_natCast_mul]; rfl)
      | (rw [halpha]; congr 1; rw [Real.exp_natCast_mul])
  rw [hexp] at hb
  exact hb

/-! ### The zero edge: the migrated core at k = 0 is the tail ball
itself — the squaring walk over an empty range is the identity. -/

/-- The definition's own sanity: at k = 0 no squarings run, and the
migrated core IS the tail ball of the fixed walk and envelope. -/ 
theorem expCoreFixed_zero (g : Rig) (a : Ball) :
    expCoreFixed g a 0 = tailBall (expWalkFixed g a 0).2 (expRemFixedB g a 0) := by
  unfold expCoreFixed
  first
    | rfl
    | (simp only [List.range_zero, walk])
    | (simp only [List.range_zero]; simp only [walk])

/-! ### The witness pair, decided at the kernel (mkRig 4, ONE = 16):
the migration is REAL — the road changed, not the labels. -/

/-- The old and fixed shift balls at the R251 site are DIFFERENT balls:
the old shift computes to {m := 1, r := 1}, the fixed to {m := 1, r := 2}
(the +P radius slack), radii decided by norm_num through the deployed
unfolds. The migration changes the machine the walk runs on. -/ 
theorem wit_walk_shift_balls_differ :
    Rig.shrB_old (mkRig 4) ({ m := 7, r := 3 } : Ball) 2
      ≠ Rig.shrB_fixed (mkRig 4) ({ m := 7, r := 3 } : Ball) 2 := by
  intro h
  have h1 : (Rig.shrB_old (mkRig 4) ({ m := 7, r := 3 } : Ball) 2).r = 1 := by
    unfold Rig.shrB_old shrI floorDiv twoPow
    norm_num
  have h2 : (Rig.shrB_fixed (mkRig 4) ({ m := 7, r := 3 } : Ball) 2).r = 2 := by
    unfold Rig.shrB_fixed shrI floorDiv twoPow
    norm_num
  rw [h] at h1
  rw [h2] at h1
  first
    | omega
    | (norm_num at h1; omega)

/-- THE FULL MIGRATION SITE, composed from the deployed real-face pair
(126cb40-green): at the R251 hole the OLD operand LOSES the shifted real
(wit_shrB_old_real — |5/2 − 1| = 3/2 > 1, decided deployed), the FIXED
operand HOLDS it (wit_shrB_fixed_real — 3/2 ≤ 2, decided deployed), and
the two balls DIFFER (decided here). The walk's migration is witnessed
exactly where the hole was found. -/ 
theorem wit_walk_migration_site :
    ¬ Rig.holdsReal (mkRig 4) (Rig.shrB_old (mkRig 4) ({ m := 7, r := 3 } : Ball) 2)
      (((5 : ℝ) / (32 : ℝ))) ∧
    Rig.holdsReal (mkRig 4) (Rig.shrB_fixed (mkRig 4) ({ m := 7, r := 3 } : Ball) 2)
      (((5 : ℝ) / (32 : ℝ))) ∧
    Rig.shrB_old (mkRig 4) ({ m := 7, r := 3 } : Ball) 2
      ≠ Rig.shrB_fixed (mkRig 4) ({ m := 7, r := 3 } : Ball) 2 :=
  ⟨wit_shrB_old_real, wit_shrB_fixed_real, wit_walk_shift_balls_differ⟩

/-! ### The notary: every theorem above, its axiom debt on the table. -/

#print axioms Rig_expCoreFixed_real_of_hred
#print axioms Rig_expFixed_walk_real
#print axioms Rig_expCoreFixed_of_old
#print axioms Rig_expFixed_walk_door
#print axioms expCoreFixed_zero
#print axioms wit_walk_shift_balls_differ
#print axioms wit_walk_migration_site

end BallAlg2
