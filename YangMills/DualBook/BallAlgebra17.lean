/-
R275 — THE ENGINE-SIDE SWAP (BallAlgebra17_R275.lean)

THE RUNG. R274 closed the composite at the FIXED road and named the seam
honestly in its header: the deployed def Rig.exp still walks Rig.expCore
on the holed Rig.shrB — the R251 double-floor hole (both floor losses
land at once, the +1 covers only one; witness 5/32 lost at {7,3} k=2).
R275 closes that seam in its most irreducible form: the harness's
Rig.shrB takes the R251 repair IN PLACE, definitionally equal to
Rig.shrB_fixed, the road the certified walk has run on since R268; the
holed body is kept by name as Rig.shrB_old; and the four theorems that
witnessed the hole are re-pointed at the snapshot, so the record stays
true exactly where it was earned.
-/
import Mathlib
import YangMills.DualBook.BallAlgebra16

namespace BallAlg2

open NormedSpace

/-! ## Stone 1: the swap's certificates -/

theorem shrB_eq_fixed (g : Rig) (a : Ball) (k : Nat) :
    Rig.shrB g a k = Rig.shrB_fixed g a k := rfl

theorem expRemB_eq_fixed (g : Rig) (a : Ball) (k : Nat) :
    expRemB g a k = expRemFixedB g a k := rfl

theorem expWalk_eq_fixed (g : Rig) (a : Ball) (k : Nat) :
    expWalk g a k = expWalkFixed g a k := rfl

/-! ## Stone 2: the core is the fixed walk's machine -/

theorem expCore_eq_expCoreFixed (g : Rig) (a : Ball) (k : Nat) :
    Rig.expCore g a k = expCoreFixed g a k := by
  rw [expCore_eq_walk]
  rfl

/-! ## Stone 3: THE CAPSTONE — the deployed exp door, suppositions retired -/

theorem Rig_exp_composite_real (g : Rig) (a : Ball) (t : ℝ)
    (hRig : g.ONE = twoPow g.S)
    (ht : Rig.holdsReal g a t)
    (hdom : ¬ (Rig.mag g a > g.ONE * 256))
    (hremm : (0 : ℝ) ≤ (((expRemB g a
        ((imax 0 (((bitLenI (Rig.mag g a) : Int) + 8 - (g.S : Int)))).toNat)).m : Int) : ℝ))
    (hfuel : (Rig.mag g a).natAbs < 2 ^ 63) :
    Rig.holdsReal g (Rig.exp g a) (Real.exp t) := by
  obtain ⟨k, x', halpha, hx, hred, hk⟩ := Rig_expAddress g a t hRig ht hfuel
  have hred' : Rig.holdsReal g (Rig.shrB g a k) x' := by
    rw [shrB_eq_fixed]
    exact hred
  have hremm' : (0 : ℝ) ≤ (((expRemB g a k).m : Int) : ℝ) := by
    rw [← hk]
    exact hremm
  exact Rig_expAny_real' g a t hRig ⟨k, x', halpha, hx, hred', hremm', hdom, hk⟩

/-! ## The notary: every theorem above, its axiom debt on the table. -/

#print axioms shrB_eq_fixed
#print axioms expRemB_eq_fixed
#print axioms expWalk_eq_fixed
#print axioms expCore_eq_expCoreFixed
#print axioms Rig_exp_composite_real

end BallAlg2
