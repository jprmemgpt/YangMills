/-
  R388 — THE SHARP-THRESHOLD STONE
  (THE FIFTY-SEVENTH INFINITE-VOLUME STONE; 203RD MODULE).

  1. SHARP UPPER ZERO (§1): `r388_sharp_upper_zero`.
  2. SHARP LOWER ZERO (§2): `r388_sharp_lower_zero`.
  3. SHARP ABSOLUTE ZERO (§3): `r388_sharp_absolute_zero`.
  4. SHARP WITHIN ONE (§4): `r388_sharp_within_one`.

  Baseline: eed4746 (R387 GaugeGibbsZFree green, 202/202, 0 warnings,
  4/4 notary clean). Target: 203/203.
-/

import YangMills.DualBook.GaugeGibbsZFree

noncomputable section
open scoped Classical
namespace GaugeGibbsSharp
open GaugeGibbsConditional

/-! ### 1. The upper empty -/

theorem r388_sharp_upper_zero {M : ℕ} [NeZero M]
    (H V : ((Fin 4 → ZMod M) → ZMod M) → ℝ)
    (β : ℝ) (c t B : ℝ)
    (hB : ∀ g : ((Fin 4 → ZMod M) → ZMod M), |H g - c| ≤ B)
    (hBt : B < t) :
    (∑ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
        (fun g : ((Fin 4 → ZMod M) → ZMod M) => t ≤ H g - c),
        Real.exp (-(β * V g)))
      / ∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g))
    = 0 := by
  have hE : (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
      (fun g : ((Fin 4 → ZMod M) → ZMod M) => t ≤ H g - c) = ∅ := by
    refine Finset.filter_eq_empty_iff.mpr (fun g _ hg => ?_)
    exact (not_le.mpr hBt) (hg.trans (abs_le.mp (hB g)).2)
  rw [hE, Finset.sum_empty, zero_div]

/-! ### 2. The lower empty -/

theorem r388_sharp_lower_zero {M : ℕ} [NeZero M]
    (H V : ((Fin 4 → ZMod M) → ZMod M) → ℝ)
    (β : ℝ) (c t B : ℝ)
    (hB : ∀ g : ((Fin 4 → ZMod M) → ZMod M), |H g - c| ≤ B)
    (hBt : B < t) :
    (∑ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
        (fun g : ((Fin 4 → ZMod M) → ZMod M) => H g - c ≤ -t),
        Real.exp (-(β * V g)))
      / ∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g))
    = 0 := by
  have hE : (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
      (fun g : ((Fin 4 → ZMod M) → ZMod M) => H g - c ≤ -t) = ∅ := by
    refine Finset.filter_eq_empty_iff.mpr (fun g _ hg => ?_)
    have hn : -(H g - c) ≤ B :=
      (neg_le_neg (abs_le.mp (hB g)).1).trans_eq (neg_neg B)
    have h1 : t ≤ -(H g - c) := by
      rw [← neg_neg t]
      exact neg_le_neg hg
    exact (not_le.mpr hBt) (h1.trans hn)
  rw [hE, Finset.sum_empty, zero_div]

/-! ### 3. The absolute empty -/

theorem r388_sharp_absolute_zero {M : ℕ} [NeZero M]
    (H V : ((Fin 4 → ZMod M) → ZMod M) → ℝ)
    (β : ℝ) (c t B : ℝ)
    (hB : ∀ g : ((Fin 4 → ZMod M) → ZMod M), |H g - c| ≤ B)
    (hBt : B < t) :
    (∑ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
        (fun g : ((Fin 4 → ZMod M) → ZMod M) => t ≤ |H g - c|),
        Real.exp (-(β * V g)))
      / ∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g))
    = 0 := by
  have hE : (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
      (fun g : ((Fin 4 → ZMod M) → ZMod M) => t ≤ |H g - c|) = ∅ := by
    refine Finset.filter_eq_empty_iff.mpr (fun g _ hg => ?_)
    exact (not_le.mpr hBt) (hg.trans (hB g))
  rw [hE, Finset.sum_empty, zero_div]

/-! ### 4. The within-one -/

theorem r388_sharp_within_one {M : ℕ} [NeZero M]
    (H V : ((Fin 4 → ZMod M) → ZMod M) → ℝ)
    (β : ℝ) (c B : ℝ)
    (hB : ∀ g : ((Fin 4 → ZMod M) → ZMod M), |H g - c| ≤ B) :
    (∑ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
        (fun g : ((Fin 4 → ZMod M) → ZMod M) => |H g - c| ≤ B),
        Real.exp (-(β * V g)))
      / ∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g))
    = 1 := by
  have hZ := r385_partition_positive V β
  have hE : (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
      (fun g : ((Fin 4 → ZMod M) → ZMod M) => |H g - c| ≤ B)
      = (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)) := by
    refine Finset.filter_eq_self.mpr (fun g _ => hB g)
  rw [hE, div_self hZ.ne']

end GaugeGibbsSharp
end
