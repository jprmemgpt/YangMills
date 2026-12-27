/-
  R418 — THE OFF-WINDOW BLANKET
  (THE EIGHTY-SEVENTH INFINITE-VOLUME STONE; 233RD MODULE.)

  1. COLLAPSED LEVEL (§1–§2): `r418_zmod1_eq`, `r418_level1_eq`,
     `r418_collapse_any`.
  2. OFF-WINDOW PAIR (§3): `r418_offwindow_pair`.
  3. OBSTRUCTION WINDOW TRICHOTOMY (§4): `r418_window_complement`.
  4. SUBLIMATION AT n = 2 (§5): `r418_blanket_two`.

  Baseline: 6f03c8f (R417 GaugeCylinderBlanket green, 232/232, 0 warnings,
  6/6 notary clean). Target: 233/233.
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
namespace GaugeCylinderOffwindow
open MeasureTheory GaugeThread GaugeCylinderMeasure GaugeCylinderFiber
  GaugeCylinderPremeasure GaugeCylinderAlgebra GaugeCylinderOuter
  GaugeCylinderCaratheodory GaugeCylinderCompact GaugeCylinderGibbs
  GaugeCylinderStack GaugeCylinderDiscrete GaugeCylinderInteract
  GaugeCylinderMarginal GaugeCylinderPlaquette

attribute [local instance] r413_disc

/-! ### 1. The collapsed level (the certified route, lifted) -/

private theorem r418_zmod1_eq : ∀ x y : ZMod 1, x = y :=
  fun x y => Subsingleton.elim x y

private theorem r418_level1_eq :
    ∀ (m m' : ((Fin 4 → ZMod 1) → ZMod 1)), m = m' :=
  fun m m' => funext fun f => r418_zmod1_eq (m f) (m' f)

/-! ### 2. The collapsed pair, every stack size -/

theorem r418_collapse_any (β k : ℝ) (n Q : ℕ) [NeZero Q] [Fact (1 ∣ Q)] :
    ∃ c : ℝ, ∀ m : ((Fin 4 → ZMod 1) → ZMod 1),
      ∑ j ∈ Finset.univ.filter
          (fun j => r394_cfgProj (L := 1) (L' := Q) j = m),
        Real.exp (-(β * r410_sumV β k n Q j))
      = c * Real.exp (-(β * r410_sumV β k n 1 m)) := by
  let m₀ : ((Fin 4 → ZMod 1) → ZMod 1) := fun _ => 0
  refine ⟨(∑ j ∈ Finset.univ.filter
      (fun j => r394_cfgProj (L := 1) (L' := Q) j = m₀),
      Real.exp (-(β * r410_sumV β k n Q j)))
    / Real.exp (-(β * r410_sumV β k n 1 m₀)), fun m => ?_⟩
  rw [r418_level1_eq m m₀, div_mul_cancel₀ _ (Real.exp_ne_zero _)]

/-! ### 3. The off-window pair (the head stone, cut at the window's edge) -/

theorem r418_offwindow_pair (β k : ℝ) (hβ : β ≠ 0) (hk : 0 ≤ k)
    (n P Q : ℕ) [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (h : P = 1 ∨ n ≤ P) :
    ∃ c : ℝ, ∀ m : ((Fin 4 → ZMod P) → ZMod P),
      ∑ j ∈ Finset.univ.filter
          (fun j => r394_cfgProj (L := P) (L' := Q) j = m),
        Real.exp (-(β * r410_sumV β k n Q j))
      = c * Real.exp (-(β * r410_sumV β k n P m)) := by
  rcases h with hP | hP
  · subst hP
    exact r418_collapse_any β k n Q
  · have hnP : n ≤ P := hP
    have hPQ : P ≤ Q :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne Q)) Fact.out
    have hnQ : n ≤ Q := Nat.le_trans hnP hPQ
    exact ⟨r408_fiberConst P Q,
      fun m => r410_fiber_sum (P := P) (Q := Q) β k hβ hk n hnP hnQ m⟩

/-! ### 4. The window, named (the trichotomy) -/

theorem r418_window_complement (n P : ℕ) (h2n : 2 ≤ n) (h1P : 1 ≤ P) :
    P = 1 ∨ n ≤ P ∨ (2 ≤ P ∧ P < n) := by
  have _ := h2n
  by_cases hP1 : P = 1
  · exact Or.inl hP1
  · by_cases hle : n ≤ P
    · exact Or.inr (Or.inl hle)
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)

/-! ### 5. The sublimation (R417's head is the n = 2 special case) -/

theorem r418_blanket_two (β k : ℝ) (hβ : β ≠ 0) (hk : 0 ≤ k) :
    r402_FiberRider (r410_sumV β k 2) β := by
  intro P Q _ _ _
  refine r418_offwindow_pair β k hβ hk 2 P Q ?_
  by_cases hP : P = 1
  · exact Or.inl hP
  · refine Or.inr ?_
    have h1 : 1 ≤ P := Nat.pos_of_ne_zero (NeZero.ne P)
    omega

end GaugeCylinderOffwindow
end
