/-
  R415 — THE PROKHOROV / CONTINUUM ANCHOR STONE
  (THE EIGHTY-FOURTH INFINITE-VOLUME STONE; 230TH MODULE.)

  1. PROBABILITY FAMILY & TAIL (§1): `r415_stack_probability`, `r415_stack_tail`.
  2. DEGENERATE CONTINUUM ANCHOR (§2): `r415_uniform_continuum`,
     `r415_uniform_cyl`, `r415_uniform_unique`.

  Baseline: 237b96f (R414 GaugeCylinderKolmogorov green, 229/229, 0 warnings,
  3/3 notary clean). Target: 230/230.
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
namespace GaugeCylinderProkhorov
open MeasureTheory GaugeThread GaugeCylinderMeasure GaugeCylinderFiber
  GaugeCylinderPremeasure GaugeCylinderAlgebra GaugeCylinderOuter
  GaugeCylinderCaratheodory GaugeCylinderCompact GaugeCylinderGibbs
  GaugeCylinderStack GaugeCylinderDiscrete

attribute [local instance] r413_disc

/-! ### 1. The probability family (Prokhorov's first input) -/

theorem r415_stack_probability (β k : ℝ) (n M : ℕ) [NeZero M] :
    IsProbabilityMeasure ((r393_pmf (r410_sumV β k n) β M).toMeasure) :=
  inferInstance

theorem r415_stack_tail (β k : ℝ) (n M : ℕ) [NeZero M] (ε : ℝ≥0∞) :
    1 - ε ≤ (r393_pmf (r410_sumV β k n) β M).toMeasure Set.univ := by
  rw [measure_univ]
  exact tsub_le_self

/-! ### 2. The degenerate continuum (the anchor the interacting
extension generalizes) -/

theorem r415_uniform_continuum (β : ℝ) (n : ℕ) :
    r402_mu (r410_sumV β 0 n) β (Set.univ : Set r397_Thread) = 1 := by
  have hfam : r410_sumV β 0 n = r396_uniformV :=
    funext fun M => funext fun g => r410_uniform_of_zero β n M g
  rw [hfam]
  exact r404_mu_univ r396_uniformV β (r403_fiberRider_uniform β)

theorem r415_uniform_cyl (β : ℝ) (n : ℕ) {L : ℕ} [NeZero L]
    (g : ((Fin 4 → ZMod L) → ZMod L)) :
    r402_mu (r410_sumV β 0 n) β (r398_cyl g)
      = r398_cylMass (r410_sumV β 0 n) β g := by
  have hfam : r410_sumV β 0 n = r396_uniformV :=
    funext fun M => funext fun g => r410_uniform_of_zero β n M g
  rw [hfam]
  exact r404_mu_cyl_eq r396_uniformV β (r403_fiberRider_uniform β) g

theorem r415_uniform_unique (β : ℝ) (n : ℕ)
    (ν : @Measure r397_Thread r402_sigmaPos)
    (hν : ∀ (M : ℕ) [NeZero M]
      (s : Finset ((Fin 4 → ZMod M) → ZMod M)),
      ν (r401_box M s) = r400_cylMass (r410_sumV β 0 n) β s) :
    ∀ A, @MeasurableSet r397_Thread r402_sigmaPos A →
      ν A = r402_mu (r410_sumV β 0 n) β A := by
  have hfam : r410_sumV β 0 n = r396_uniformV :=
    funext fun M => funext fun g => r410_uniform_of_zero β n M g
  rw [hfam] at hν ⊢
  exact r404_mu_unique r396_uniformV β (r403_fiberRider_uniform β) ν hν

end GaugeCylinderProkhorov
end
