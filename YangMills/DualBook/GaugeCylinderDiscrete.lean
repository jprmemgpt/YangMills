/-
  R413 — THE DISCRETE MEASURABILITY STONE
  (THE EIGHTY-SECOND INFINITE-VOLUME STONE; 228TH MODULE.)

  0. DISCRETE σ-ALGEBRA & ALL-SETS LAW (§0): `r413_disc`, `r413_disc_measurableSet`.
  1. PROJECTION MEASURABILITY DISCHARGE (§1): `r413_proj_measurable`.
  2. WIRED TOWER LAWS (§2–§4): `r413_tower_marginal`, `r413_tower_chain`,
     `r413_tower_wellDefined`.

  Baseline: a76f7b0 (R412 GaugeCylinderTower green, 227/227, 0 warnings,
  7/7 notary clean). Target: 228/228.
-/

import YangMills.DualBook.GaugeCylinderTower
import Mathlib

noncomputable section
open scoped Classical ENNReal
namespace GaugeCylinderDiscrete
open MeasureTheory GaugeCylinderMeasure GaugeCylinderMarginal
  GaugeCylinderStack GaugeCylinderTower

/-! ### 0. The discrete structure on a configuration volume -/

@[reducible]
def r413_disc (M : ℕ) :
    MeasurableSpace ((Fin 4 → ZMod M) → ZMod M) := ⊤

attribute [local instance] r413_disc

theorem r413_disc_measurableSet (M : ℕ)
    (B : Set ((Fin 4 → ZMod M) → ZMod M)) :
    MeasurableSet B :=
  trivial

/-! ### 1. The discharge: the cylinder projection is measurable -/

theorem r413_proj_measurable {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)] :
    Measurable (r394_cfgProj (L := P) (L' := Q)) :=
  fun _ _ => trivial

/-! ### 2. The stack tower marginal, wired -/

theorem r413_tower_marginal (β k : ℝ) (hβ : β ≠ 0) (hk : 0 ≤ k) (n : ℕ)
    {P Q R : ℕ} [NeZero P] [NeZero Q] [NeZero R]
    [Fact (P ∣ Q)] [Fact (Q ∣ R)] [Fact (P ∣ R)]
    (hnp : n ≤ P)
    {B : Set ((Fin 4 → ZMod P) → ZMod P)} :
    (r393_pmf (fun M g => r410_sumV β k n M g) β R).toMeasure
        ((r394_cfgProj (L := P) (L' := R)) ⁻¹' B)
      = (r393_pmf (fun M g => r410_sumV β k n M g) β P).toMeasure B :=
  r412_stack_marginal β k hβ hk n
    (r413_proj_measurable (P := P) (Q := Q))
    (r413_proj_measurable (P := Q) (Q := R))
    hnp (r413_disc_measurableSet P B)

/-! ### 3. The stack tower chain road, wired -/

theorem r413_tower_chain (β k : ℝ) (hβ : β ≠ 0) (hk : 0 ≤ k) (n : ℕ)
    {P Q R : ℕ} [NeZero P] [NeZero Q] [NeZero R]
    [Fact (P ∣ Q)] [Fact (Q ∣ R)] [Fact (P ∣ R)]
    (hnp : n ≤ P)
    {B : Set ((Fin 4 → ZMod P) → ZMod P)} :
    (r393_pmf (fun M g => r410_sumV β k n M g) β R).toMeasure
        ((r394_cfgProj (L := P) (L' := R)) ⁻¹' B)
      = (r393_pmf (fun M g => r410_sumV β k n M g) β P).toMeasure B :=
  r412_stack_chain (Q := Q) β k hβ hk n
    (r413_proj_measurable (P := P) (Q := R))
    hnp (r413_disc_measurableSet P B)

/-! ### 4. The composed well-definedness, wired -/

theorem r413_tower_wellDefined (β k : ℝ) (hβ : β ≠ 0) (hk : 0 ≤ k) (n : ℕ)
    {P Q R : ℕ} [NeZero P] [NeZero Q] [NeZero R]
    [Fact (P ∣ Q)] [Fact (Q ∣ R)] [Fact (P ∣ R)]
    (hnp : n ≤ P)
    {B : Set ((Fin 4 → ZMod P) → ZMod P)}
    {B' : Set ((Fin 4 → ZMod Q) → ZMod Q)}
    (hEq : (r394_cfgProj (L := P) (L' := R)) ⁻¹' B
      = (r394_cfgProj (L := Q) (L' := R)) ⁻¹' B') :
    (r393_pmf (fun M g => r410_sumV β k n M g) β P).toMeasure B
      = (r393_pmf (fun M g => r410_sumV β k n M g) β Q).toMeasure B' :=
  r412_stack_wellDefined β k hβ hk n
    (r413_proj_measurable (P := P) (Q := Q))
    (r413_proj_measurable (P := Q) (Q := R))
    hnp (r413_disc_measurableSet P B) (r413_disc_measurableSet Q B') hEq

end GaugeCylinderDiscrete
end
