/-
  R417 — THE BLANKET RIDER AT TWO PLAQUETTES
  (THE EIGHTY-SIXTH INFINITE-VOLUME STONE; 232ND MODULE.)

  1. COLLAPSED LEVEL (§1): `r417_zmod1_eq`, `r417_level1_eq`.
  2. BLANKET RIDER AT n = 2 (§2): `r417_blanket_two`.
  3. UNCONDITIONAL INTERACTING CONTINUUM (§3): `r417_interact_continuum`,
     `r417_interact_cyl`, `r417_interact_unique`, `r417_interact_tail`.
  4. UNIFICATION WITNESS (§4): `r417_degenerate_continuum`.

  Baseline: 972e5bb (R416 GaugeCylinderInteract green, 231/231, 0 warnings,
  6/6 notary clean). Target: 232/232.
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
import YangMills.DualBook.GaugeCylinderInteract
import Mathlib

noncomputable section
open scoped Classical ENNReal
namespace GaugeCylinderBlanket
open MeasureTheory GaugeThread GaugeCylinderMeasure GaugeCylinderMarginal GaugeCylinderFiber GaugeCylinderPlaquette
  GaugeCylinderPremeasure GaugeCylinderAlgebra GaugeCylinderOuter
  GaugeCylinderCaratheodory GaugeCylinderCompact GaugeCylinderGibbs
  GaugeCylinderStack GaugeCylinderDiscrete GaugeCylinderInteract

attribute [local instance] r413_disc

/-! ### 1. The collapsed level (R410's certified route, restated) -/

private theorem r417_zmod1_eq : ∀ x y : ZMod 1, x = y :=
  fun x y => Subsingleton.elim x y

private theorem r417_level1_eq :
    ∀ (m m' : ((Fin 4 → ZMod 1) → ZMod 1)), m = m' :=
  fun m m' => funext fun f => r417_zmod1_eq (m f) (m' f)

/-! ### 2. The blanket rider at two plaquettes (the head stone) -/

theorem r417_blanket_two (β k : ℝ) (hβ : β ≠ 0) (hk : 0 ≤ k) :
    r402_FiberRider (r410_sumV β k 2) β := by
  intro P Q _ _ _
  by_cases hP : P = 1
  · subst hP
    let m₀ : ((Fin 4 → ZMod 1) → ZMod 1) := fun _ => 0
    refine ⟨(∑ j ∈ Finset.univ.filter
        (fun j => r394_cfgProj (L := 1) (L' := Q) j = m₀),
        Real.exp (-(β * r410_sumV β k 2 Q j)))
      / Real.exp (-(β * r410_sumV β k 2 1 m₀)), fun m => ?_⟩
    rw [r417_level1_eq m m₀, div_mul_cancel₀ _ (Real.exp_ne_zero _)]
  · have h2P : 2 ≤ P := by
      have h1 : 1 ≤ P := Nat.pos_of_ne_zero (NeZero.ne P)
      omega
    have hPQ : P ≤ Q :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne Q)) Fact.out
    have h2Q : 2 ≤ Q := Nat.le_trans h2P hPQ
    exact ⟨r408_fiberConst P Q,
      fun m => r410_fiber_sum (P := P) (Q := Q) β k hβ hk 2 h2P h2Q m⟩

/-! ### 3. The conditional package, discharged (the unconditional
extension at two plaquettes) -/

theorem r417_interact_continuum (β k : ℝ) (hβ : β ≠ 0) (hk : 0 ≤ k) :
    r402_mu (r410_sumV β k 2) β (Set.univ : Set r397_Thread) = 1 :=
  r416_interact_continuum β k 2 (r417_blanket_two β k hβ hk)

theorem r417_interact_cyl (β k : ℝ) (hβ : β ≠ 0) (hk : 0 ≤ k)
    {L : ℕ} [NeZero L]
    (g : ((Fin 4 → ZMod L) → ZMod L)) :
    r402_mu (r410_sumV β k 2) β (r398_cyl g)
      = r398_cylMass (r410_sumV β k 2) β g :=
  r416_interact_cyl β k 2 (r417_blanket_two β k hβ hk) g

theorem r417_interact_unique (β k : ℝ) (hβ : β ≠ 0) (hk : 0 ≤ k)
    (ν : @Measure r397_Thread r402_sigmaPos)
    (hν : ∀ (M : ℕ) [NeZero M]
      (s : Finset ((Fin 4 → ZMod M) → ZMod M)),
      ν (r401_box M s) = r400_cylMass (r410_sumV β k 2) β s) :
    ∀ A, @MeasurableSet r397_Thread r402_sigmaPos A →
      ν A = r402_mu (r410_sumV β k 2) β A :=
  r416_interact_unique β k 2 (r417_blanket_two β k hβ hk) ν hν

theorem r417_interact_tail (β k : ℝ) (hβ : β ≠ 0) (hk : 0 ≤ k)
    (ε : ℝ≥0∞) :
    1 - ε ≤ r402_mu (r410_sumV β k 2) β (Set.univ : Set r397_Thread) :=
  r416_interact_tail β k 2 (r417_blanket_two β k hβ hk) ε

/-! ### 4. The unification witness (the anchor through the new
blanket) -/

theorem r417_degenerate_continuum (β : ℝ) (hβ : β ≠ 0) :
    r402_mu (r410_sumV β 0 2) β (Set.univ : Set r397_Thread) = 1 :=
  r417_interact_continuum β 0 hβ (le_refl 0)

end GaugeCylinderBlanket
end
