/-
  R414 — THE KOLMOGOROV PAIR WIRING STONE
  (THE EIGHTY-THIRD INFINITE-VOLUME STONE; 229TH MODULE.)

  1. PAIR MARGINAL, WIRED (§1): `r414_pair_marginal`.
  2. CYLINDER CONTENT WELL-DEFINEDNESS, WIRED (§2): `r414_pair_wellDefined`.
  3. PARTITION TOWER, WIRED (§3): `r414_partition_tower`.

  Baseline: 76a5545 (R413 GaugeCylinderDiscrete green, 228/228, 0 warnings,
  5/5 notary clean). Target: 229/229.
-/

import YangMills.DualBook.GaugeCylinderDiscrete
import YangMills.DualBook.GaugeCylinderProjective
import Mathlib

noncomputable section
open scoped Classical ENNReal
namespace GaugeCylinderKolmogorov
open MeasureTheory GaugeCylinderMeasure GaugeCylinderMarginal
  GaugeCylinderProjective GaugeCylinderPlaquette GaugeCylinderStack
  GaugeCylinderDiscrete

attribute [local instance] r413_disc

/-! ### 1. The pair marginal, wired (the Kolmogorov consistency step) -/

theorem r414_pair_marginal (β k : ℝ) (hβ : β ≠ 0) (hk : 0 ≤ k) (n : ℕ)
    {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (hnp : n ≤ P) (hnq : n ≤ Q)
    {B : Set ((Fin 4 → ZMod P) → ZMod P)} :
    (r393_pmf (r410_sumV β k n) β Q).toMeasure
        ((r394_cfgProj (L := P) (L' := Q)) ⁻¹' B)
      = (r393_pmf (r410_sumV β k n) β P).toMeasure B :=
  r395_cyl_marginal (r410_sumV β k n) β
    (fun m => r410_fiber_sum (P := P) (Q := Q) β k hβ hk n hnp hnq m)
    (r413_proj_measurable (P := P) (Q := Q))
    (r413_disc_measurableSet P B)

/-! ### 2. The cylinder content well-definedness, wired -/

theorem r414_pair_wellDefined (β k : ℝ) (hβ : β ≠ 0) (hk : 0 ≤ k) (n : ℕ)
    {P Q R : ℕ} [NeZero P] [NeZero Q] [NeZero R]
    [Fact (P ∣ R)] [Fact (Q ∣ R)]
    (hnp : n ≤ P) (hnq : n ≤ Q) (hnr : n ≤ R)
    {B : Set ((Fin 4 → ZMod P) → ZMod P)}
    {B' : Set ((Fin 4 → ZMod Q) → ZMod Q)}
    (hEq : (r394_cfgProj (L := P) (L' := R)) ⁻¹' B
      = (r394_cfgProj (L := Q) (L' := R)) ⁻¹' B') :
    (r393_pmf (r410_sumV β k n) β P).toMeasure B
      = (r393_pmf (r410_sumV β k n) β Q).toMeasure B' :=
  r395_cyl_wellDefined (r410_sumV β k n) β
    (fun m => r410_fiber_sum (P := P) (Q := R) β k hβ hk n hnp hnr m)
    (fun m => r410_fiber_sum (P := Q) (Q := R) β k hβ hk n hnq hnr m)
    (r413_proj_measurable (P := P) (Q := R))
    (r413_proj_measurable (P := Q) (Q := R))
    (r413_disc_measurableSet P B) (r413_disc_measurableSet Q B') hEq

/-! ### 3. The partition tower, wired (the normalization consistency) -/

theorem r414_partition_tower (β k : ℝ) (hβ : β ≠ 0) (hk : 0 ≤ k) (n : ℕ)
    {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (hnp : n ≤ P) (hnq : n ≤ Q) :
    ∑ j : ((Fin 4 → ZMod Q) → ZMod Q),
        Real.exp (-(β * r410_sumV β k n Q j))
      = r408_fiberConst P Q *
        ∑ m : ((Fin 4 → ZMod P) → ZMod P),
            Real.exp (-(β * r410_sumV β k n P m)) := by
  have hPart :
    ∑ j : ((Fin 4 → ZMod Q) → ZMod Q),
        Real.exp (-(β * r410_sumV β k n Q j))
      = ∑ m : ((Fin 4 → ZMod P) → ZMod P),
          ∑ j ∈ Finset.univ.filter
            (fun j => r394_cfgProj (L := P) (L' := Q) j = m),
            Real.exp (-(β * r410_sumV β k n Q j)) := by
    have h1 : ∀ j : ((Fin 4 → ZMod Q) → ZMod Q),
        (∑ m : ((Fin 4 → ZMod P) → ZMod P),
          if r394_cfgProj (L := P) (L' := Q) j = m
            then Real.exp (-(β * r410_sumV β k n Q j)) else 0)
          = Real.exp (-(β * r410_sumV β k n Q j)) := by
      intro j
      simp
    rw [Finset.sum_congr rfl (fun j _ => (h1 j).symm), Finset.sum_comm]
    exact Finset.sum_congr rfl (fun m _ => (Finset.sum_filter _ _).symm)
  rw [hPart,
    Finset.sum_congr rfl (fun m _ => r410_fiber_sum (P := P) (Q := Q) β k hβ hk n hnp hnq m),
    ← Finset.mul_sum]

end GaugeCylinderKolmogorov
end
