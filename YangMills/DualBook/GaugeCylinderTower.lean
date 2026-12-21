/-
  R412 — THE MEASURE-LEVEL TOWER/CONTENT COMPATIBILITY STONE
  (THE EIGHTY-FIRST INFINITE-VOLUME STONE; 227TH MODULE.)

  0. MEASURE-LEVEL UNIT LAW (§0): `r412_marginal_self`.
  1. PREIMAGE FACTORIZATION (§1): `r412_pt`, `r412_preimage`.
  2. MEASURE-LEVEL SUB-CHAIN ENGINE (§2): `r412_marginal_engine`.
  3. STACK INSTANCE, TWO ROADS (§3): `r412_stack_marginal`, `r412_stack_chain`.
  4. COMPOSED WELL-DEFINEDNESS (§4–§5): `r412_wellDefined`,
     `r412_stack_wellDefined`.

  Baseline: fa308b5 (R411 GaugeCylinderChain green, 226/226, 0 warnings,
  6/6 notary clean). Target: 227/227.
-/

import YangMills.DualBook.GaugeCylinderChain
import YangMills.DualBook.GaugeCylinderProjective
import Mathlib

noncomputable section
open scoped Classical ENNReal
namespace GaugeCylinderTower
open MeasureTheory GaugeCylinderMeasure GaugeCylinderMarginal
  GaugeCylinderProjective GaugeCylinderPlaquette GaugeCylinderStack
  GaugeCylinderChain

/-! ### 0. The measure-level unit law -/

theorem r412_marginal_self
    (famV : (M : ℕ) → (((Fin 4 → ZMod M) → ZMod M) → ℝ))
    (β : ℝ) (P : ℕ) [NeZero P] [Fact (P ∣ P)]
    [MeasurableSpace ((Fin 4 → ZMod P) → ZMod P)]
    {B : Set ((Fin 4 → ZMod P) → ZMod P)} :
    (r393_pmf famV β P).toMeasure ((r394_cfgProj (L := P) (L' := P)) ⁻¹' B)
      = (r393_pmf famV β P).toMeasure B := by
  rw [r395_cfgProj_id, Set.preimage_id]

/-! ### 1. The preimage factorization (the set-level tower law) -/

private theorem r412_pt {P Q R : ℕ} [NeZero P] [NeZero Q] [NeZero R]
    [Fact (P ∣ Q)] [Fact (Q ∣ R)] [Fact (P ∣ R)]
    (j : ((Fin 4 → ZMod R) → ZMod R)) :
    r394_cfgProj (L := P) (L' := R) j
      = r394_cfgProj (L := P) (L' := Q) (r394_cfgProj (L := Q) (L' := R) j) :=
  congrFun (r395_cfgProj_comp (L := P) (L' := Q) (L'' := R)).symm j

theorem r412_preimage {P Q R : ℕ} [NeZero P] [NeZero Q] [NeZero R]
    [Fact (P ∣ Q)] [Fact (Q ∣ R)] [Fact (P ∣ R)]
    (B : Set ((Fin 4 → ZMod P) → ZMod P)) :
    (r394_cfgProj (L := P) (L' := R)) ⁻¹' B
      = (r394_cfgProj (L := Q) (L' := R)) ⁻¹'
        ((r394_cfgProj (L := P) (L' := Q)) ⁻¹' B) := by
  ext j
  simp only [Set.mem_preimage]
  rw [r412_pt (Q := Q) j]

/-! ### 2. The measure-level sub-chain engine -/

theorem r412_marginal_engine
    (famV : (M : ℕ) → (((Fin 4 → ZMod M) → ZMod M) → ℝ))
    (β : ℝ) {P Q R : ℕ} [NeZero P] [NeZero Q] [NeZero R]
    [Fact (P ∣ Q)] [Fact (Q ∣ R)] [Fact (P ∣ R)] {c₁ c₂ : ℝ}
    [MeasurableSpace ((Fin 4 → ZMod P) → ZMod P)]
    [MeasurableSpace ((Fin 4 → ZMod Q) → ZMod Q)]
    [MeasurableSpace ((Fin 4 → ZMod R) → ZMod R)]
    (hFiberQR : ∀ j' : ((Fin 4 → ZMod Q) → ZMod Q),
      ∑ j ∈ Finset.univ.filter
          (fun j => r394_cfgProj (L := Q) (L' := R) j = j'),
        Real.exp (-(β * famV R j)) = c₁ * Real.exp (-(β * famV Q j')))
    (hFiberPQ : ∀ m : ((Fin 4 → ZMod P) → ZMod P),
      ∑ j' ∈ Finset.univ.filter
          (fun j' => r394_cfgProj (L := P) (L' := Q) j' = m),
        Real.exp (-(β * famV Q j')) = c₂ * Real.exp (-(β * famV P m)))
    (hmQ : Measurable (r394_cfgProj (L := P) (L' := Q)))
    (hmR : Measurable (r394_cfgProj (L := Q) (L' := R)))
    {B : Set ((Fin 4 → ZMod P) → ZMod P)} (hB : MeasurableSet B) :
    (r393_pmf famV β R).toMeasure ((r394_cfgProj (L := P) (L' := R)) ⁻¹' B)
      = (r393_pmf famV β P).toMeasure B := by
  have hB' : MeasurableSet ((r394_cfgProj (L := P) (L' := Q)) ⁻¹' B) :=
    hB.preimage hmQ
  have h1 := r395_cyl_marginal famV β hFiberQR hmR hB'
  have h2 := r395_cyl_marginal famV β hFiberPQ hmQ hB
  rw [r412_preimage (Q := Q) B, h1, h2]

/-! ### 3. The stack instance: the tower marginal, two roads -/

theorem r412_stack_marginal (β k : ℝ) (hβ : β ≠ 0) (hk : 0 ≤ k) (n : ℕ)
    {P Q R : ℕ} [NeZero P] [NeZero Q] [NeZero R]
    [Fact (P ∣ Q)] [Fact (Q ∣ R)] [Fact (P ∣ R)]
    [MeasurableSpace ((Fin 4 → ZMod P) → ZMod P)]
    [MeasurableSpace ((Fin 4 → ZMod Q) → ZMod Q)]
    [MeasurableSpace ((Fin 4 → ZMod R) → ZMod R)]
    (hmQ : Measurable (r394_cfgProj (L := P) (L' := Q)))
    (hmR : Measurable (r394_cfgProj (L := Q) (L' := R)))
    (hnp : n ≤ P)
    {B : Set ((Fin 4 → ZMod P) → ZMod P)} (hB : MeasurableSet B) :
    (r393_pmf (fun M g => r410_sumV β k n M g) β R).toMeasure
        ((r394_cfgProj (L := P) (L' := R)) ⁻¹' B)
      = (r393_pmf (fun M g => r410_sumV β k n M g) β P).toMeasure B := by
  have hPQ : P ≤ Q := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne Q)) Fact.out
  have hQR : Q ≤ R := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne R)) Fact.out
  have hnQ : n ≤ Q := by omega
  have hnR : n ≤ R := by omega
  exact r412_marginal_engine (fun M g => r410_sumV β k n M g) β
    (fun j' => r410_fiber_sum (P := Q) (Q := R) β k hβ hk n hnQ hnR j')
    (fun m => r410_fiber_sum (P := P) (Q := Q) β k hβ hk n hnp hnQ m)
    hmQ hmR hB

theorem r412_stack_chain (β k : ℝ) (hβ : β ≠ 0) (hk : 0 ≤ k) (n : ℕ)
    {P Q R : ℕ} [NeZero P] [NeZero Q] [NeZero R]
    [Fact (P ∣ Q)] [Fact (Q ∣ R)] [Fact (P ∣ R)]
    [MeasurableSpace ((Fin 4 → ZMod P) → ZMod P)]
    [MeasurableSpace ((Fin 4 → ZMod R) → ZMod R)]
    (hm : Measurable (r394_cfgProj (L := P) (L' := R)))
    (hnp : n ≤ P)
    {B : Set ((Fin 4 → ZMod P) → ZMod P)} (hB : MeasurableSet B) :
    (r393_pmf (fun M g => r410_sumV β k n M g) β R).toMeasure
        ((r394_cfgProj (L := P) (L' := R)) ⁻¹' B)
      = (r393_pmf (fun M g => r410_sumV β k n M g) β P).toMeasure B :=
  r395_cyl_marginal (fun M g => r410_sumV β k n M g) β
    (fun m => r411_chain_sum (Q := Q) β k hβ hk n hnp m) hm hB

/-! ### 4. The composed §7: content level-independence along towers -/

theorem r412_wellDefined
    (famV : (M : ℕ) → (((Fin 4 → ZMod M) → ZMod M) → ℝ))
    (β : ℝ) {P Q R : ℕ} [NeZero P] [NeZero Q] [NeZero R]
    [Fact (P ∣ Q)] [Fact (Q ∣ R)] [Fact (P ∣ R)] {c₁ c₂ : ℝ}
    [MeasurableSpace ((Fin 4 → ZMod P) → ZMod P)]
    [MeasurableSpace ((Fin 4 → ZMod Q) → ZMod Q)]
    [MeasurableSpace ((Fin 4 → ZMod R) → ZMod R)]
    (hFiberQR : ∀ j' : ((Fin 4 → ZMod Q) → ZMod Q),
      ∑ j ∈ Finset.univ.filter
          (fun j => r394_cfgProj (L := Q) (L' := R) j = j'),
        Real.exp (-(β * famV R j)) = c₁ * Real.exp (-(β * famV Q j')))
    (hFiberPQ : ∀ m : ((Fin 4 → ZMod P) → ZMod P),
      ∑ j' ∈ Finset.univ.filter
          (fun j' => r394_cfgProj (L := P) (L' := Q) j' = m),
        Real.exp (-(β * famV Q j')) = c₂ * Real.exp (-(β * famV P m)))
    (hmQ : Measurable (r394_cfgProj (L := P) (L' := Q)))
    (hmR : Measurable (r394_cfgProj (L := Q) (L' := R)))
    {B : Set ((Fin 4 → ZMod P) → ZMod P)} (hB : MeasurableSet B)
    {B' : Set ((Fin 4 → ZMod Q) → ZMod Q)} (hB' : MeasurableSet B')
    (hEq : (r394_cfgProj (L := P) (L' := R)) ⁻¹' B
      = (r394_cfgProj (L := Q) (L' := R)) ⁻¹' B') :
    (r393_pmf famV β P).toMeasure B = (r393_pmf famV β Q).toMeasure B' := by
  have hE1 := r412_marginal_engine famV β hFiberQR hFiberPQ hmQ hmR hB
  have hE2 := r395_cyl_marginal famV β hFiberQR hmR hB'
  rw [← hE1, ← hE2, hEq]

/-! ### 5. The stack instance of the composed well-definedness -/

theorem r412_stack_wellDefined (β k : ℝ) (hβ : β ≠ 0) (hk : 0 ≤ k) (n : ℕ)
    {P Q R : ℕ} [NeZero P] [NeZero Q] [NeZero R]
    [Fact (P ∣ Q)] [Fact (Q ∣ R)] [Fact (P ∣ R)]
    [MeasurableSpace ((Fin 4 → ZMod P) → ZMod P)]
    [MeasurableSpace ((Fin 4 → ZMod Q) → ZMod Q)]
    [MeasurableSpace ((Fin 4 → ZMod R) → ZMod R)]
    (hmQ : Measurable (r394_cfgProj (L := P) (L' := Q)))
    (hmR : Measurable (r394_cfgProj (L := Q) (L' := R)))
    (hnp : n ≤ P)
    {B : Set ((Fin 4 → ZMod P) → ZMod P)} (hB : MeasurableSet B)
    {B' : Set ((Fin 4 → ZMod Q) → ZMod Q)} (hB' : MeasurableSet B')
    (hEq : (r394_cfgProj (L := P) (L' := R)) ⁻¹' B
      = (r394_cfgProj (L := Q) (L' := R)) ⁻¹' B') :
    (r393_pmf (fun M g => r410_sumV β k n M g) β P).toMeasure B
      = (r393_pmf (fun M g => r410_sumV β k n M g) β Q).toMeasure B' := by
  have hPQ : P ≤ Q := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne Q)) Fact.out
  have hQR : Q ≤ R := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne R)) Fact.out
  have hnQ : n ≤ Q := by omega
  have hnR : n ≤ R := by omega
  exact r412_wellDefined (fun M g => r410_sumV β k n M g) β
    (fun j' => r410_fiber_sum (P := Q) (Q := R) β k hβ hk n hnQ hnR j')
    (fun m => r410_fiber_sum (P := P) (Q := Q) β k hβ hk n hnp hnQ m)
    hmQ hmR hB hB' hEq

end GaugeCylinderTower
end
