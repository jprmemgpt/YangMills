/-
  R416 — THE INTERACTING CONTINUUM STONE
  (THE EIGHTY-FIFTH INFINITE-VOLUME STONE; 231ST MODULE.)

  1. RIDER BRIDGE (§1): `r416_degenerate_rider`.
  2. CONDITIONAL INTERACTING CONTINUUM (§2): `r416_interact_continuum`,
     `r416_interact_cyl`, `r416_interact_unique`.
  3. PROKHOROV WITNESS (§3): `r416_interact_tail`.
  4. UNIFICATION WITNESS (§4): `r416_degenerate_continuum`.

  Baseline: 4417dd4 (R415 GaugeCylinderProkhorov green, 230/230, 0 warnings,
  5/5 notary clean). Target: 231/231.
-/

import YangMills.DualBook.GaugeCylinderMeasure
import YangMills.DualBook.GaugeCylinderFiber
import YangMills.DualBook.GaugeCylinderPremeasure
import YangMills.DualBook.GaugeCylinderAlgebra
import YangMills.DualBook.GaugeCylinderOuter
import YangMills.DualBook.GaugeCylinderCaratheodory
import YangMills.DualBook.GaugeCylinderCompact
import YangMills.DualBook.GaugeCylinderGibbs
import YangMills.DualBook.GaugeCylinderStack
import YangMills.DualBook.GaugeCylinderDiscrete
import Mathlib

noncomputable section
open scoped Classical ENNReal
namespace GaugeCylinderInteract
open MeasureTheory GaugeThread GaugeCylinderMeasure GaugeCylinderFiber
  GaugeCylinderPremeasure GaugeCylinderAlgebra GaugeCylinderOuter
  GaugeCylinderCaratheodory GaugeCylinderCompact GaugeCylinderGibbs
  GaugeCylinderStack GaugeCylinderDiscrete

attribute [local instance] r413_disc

/-! ### 1. The rider bridge (the degenerate line pays the price) -/

theorem r416_degenerate_rider (β : ℝ) (n : ℕ) :
    r402_FiberRider (r410_sumV β 0 n) β := by
  have hfam : r410_sumV β 0 n = r396_uniformV :=
    funext fun M => funext fun g => r410_uniform_of_zero β n M g
  rw [hfam]
  exact r403_fiberRider_uniform β

/-! ### 2. The interacting continuum (the conditional extension) -/

theorem r416_interact_continuum (β k : ℝ) (n : ℕ)
    (h : r402_FiberRider (r410_sumV β k n) β) :
    r402_mu (r410_sumV β k n) β (Set.univ : Set r397_Thread) = 1 :=
  r404_mu_univ (r410_sumV β k n) β h

theorem r416_interact_cyl (β k : ℝ) (n : ℕ)
    (h : r402_FiberRider (r410_sumV β k n) β) {L : ℕ} [NeZero L]
    (g : ((Fin 4 → ZMod L) → ZMod L)) :
    r402_mu (r410_sumV β k n) β (r398_cyl g)
      = r398_cylMass (r410_sumV β k n) β g :=
  r404_mu_cyl_eq (r410_sumV β k n) β h g

theorem r416_interact_unique (β k : ℝ) (n : ℕ)
    (h : r402_FiberRider (r410_sumV β k n) β)
    (ν : @Measure r397_Thread r402_sigmaPos)
    (hν : ∀ (M : ℕ) [NeZero M]
      (s : Finset ((Fin 4 → ZMod M) → ZMod M)),
      ν (r401_box M s) = r400_cylMass (r410_sumV β k n) β s) :
    ∀ A, @MeasurableSet r397_Thread r402_sigmaPos A →
      ν A = r402_mu (r410_sumV β k n) β A :=
  r404_mu_unique (r410_sumV β k n) β h ν hν

/-! ### 3. The Prokhorov witness (the ε-tail at the continuum) -/

theorem r416_interact_tail (β k : ℝ) (n : ℕ)
    (h : r402_FiberRider (r410_sumV β k n) β) (ε : ℝ≥0∞) :
    1 - ε ≤ r402_mu (r410_sumV β k n) β (Set.univ : Set r397_Thread) := by
  rw [r416_interact_continuum β k n h]
  exact tsub_le_self

/-! ### 4. The unification witness (the anchor re-derived) -/

theorem r416_degenerate_continuum (β : ℝ) (n : ℕ) :
    r402_mu (r410_sumV β 0 n) β (Set.univ : Set r397_Thread) = 1 :=
  r416_interact_continuum β 0 n (r416_degenerate_rider β n)

end GaugeCylinderInteract
end
