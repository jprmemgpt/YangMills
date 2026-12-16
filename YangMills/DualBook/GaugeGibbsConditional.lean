/-
  R385 — THE CONDITIONAL MEASURE
  (THE FIFTY-FOURTH INFINITE-VOLUME STONE; 200TH MODULE).

  1. PARTITION POSITIVE (§1): `r385_partition_positive`.
  2. CONDITIONAL TAIL (§2): `r385_conditional_tail`.
  3. CONDITIONAL CENSUS CAP (§3): `r385_conditional_census_cap`.
  4. CONDITIONAL CHEBYSHEV (§4): `r385_conditional_chebyshev`.

  Baseline: 6e40ff6 (R384 GaugeGibbsFalloff green, 199/199, 0 warnings,
  4/4 notary clean). Target: 200/200.
-/

import YangMills.DualBook.GaugeGibbsFalloff

noncomputable section
open scoped Classical
namespace GaugeGibbsConditional
open GaugeGibbsFalloff

/-! ### 1. The partition positive -/

theorem r385_partition_positive {M : ℕ} [NeZero M]
    (V : ((Fin 4 → ZMod M) → ZMod M) → ℝ)
    (β : ℝ) :
    0 < ∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g)) := by
  have hkind : ∀ g : ((Fin 4 → ZMod M) → ZMod M),
      0 ≤ Real.exp (-(β * V g)) := fun _ => Real.exp_nonneg _
  have hsingle : Real.exp (-(β * V (fun _ => 0)))
      ≤ ∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g)) :=
    Finset.single_le_sum (fun g _ => hkind g) (Finset.mem_univ _)
  exact lt_of_lt_of_le (Real.exp_pos _) hsingle

/-! ### 2. The conditional tail -/

theorem r385_conditional_tail {M : ℕ} [NeZero M]
    (V : ((Fin 4 → ZMod M) → ZMod M) → ℝ)
    (β : ℝ) (hβ : 0 ≤ β) (c c₀ : ℝ)
    (hg : ∃ g : ((Fin 4 → ZMod M) → ZMod M), V g ≤ c₀) :
    (∑ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
        (fun g : ((Fin 4 → ZMod M) → ZMod M) => c ≤ V g),
        Real.exp (-(β * V g)))
      / ∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g))
    ≤ (((((Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
          (fun g : ((Fin 4 → ZMod M) → ZMod M) => c ≤ V g)).card : ℝ)
        / (((Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
          (fun g : ((Fin 4 → ZMod M) → ZMod M) => V g ≤ c₀)).card : ℝ))
      * Real.exp (-(β * (c - c₀)))) := by
  have hZ := r385_partition_positive V β
  obtain ⟨g₀, hg₀⟩ := hg
  have hne : ((Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
      (fun g : ((Fin 4 → ZMod M) → ZMod M) => V g ≤ c₀)).Nonempty :=
    ⟨g₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg₀⟩⟩
  have hN₀ : (0 : ℝ) < (((Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
      (fun g : ((Fin 4 → ZMod M) → ZMod M) => V g ≤ c₀)).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hne
  rw [div_mul_eq_mul_div]
  exact (div_le_div_iff₀ hZ hN₀).mpr (r384_exponential_falloff V β hβ c c₀)

/-! ### 3. The conditional census cap -/

theorem r385_conditional_census_cap {M : ℕ} [NeZero M]
    (V : ((Fin 4 → ZMod M) → ZMod M) → ℝ)
    (β : ℝ) (hβ : 0 ≤ β) (c c₀ : ℝ) (hc : c₀ ≤ c)
    (hg : ∃ g : ((Fin 4 → ZMod M) → ZMod M), V g ≤ c₀) :
    (∑ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
        (fun g : ((Fin 4 → ZMod M) → ZMod M) => c ≤ V g),
        Real.exp (-(β * V g)))
      / ∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g))
    ≤ ((((Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
          (fun g : ((Fin 4 → ZMod M) → ZMod M) => c ≤ V g)).card : ℝ)
        / (((Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
          (fun g : ((Fin 4 → ZMod M) → ZMod M) => V g ≤ c₀)).card : ℝ)) := by
  have h2 := r385_conditional_tail V β hβ c c₀ hg
  have hE : Real.exp (-(β * (c - c₀))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hβ (sub_nonneg.mpr hc)))
  have hnn : (0 : ℝ) ≤
      ((((Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
          (fun g : ((Fin 4 → ZMod M) → ZMod M) => c ≤ V g)).card : ℝ)
        / (((Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
          (fun g : ((Fin 4 → ZMod M) → ZMod M) => V g ≤ c₀)).card : ℝ)) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  exact h2.trans ((mul_le_mul_of_nonneg_left hE hnn).trans_eq (mul_one _))

/-! ### 4. The conditional Chebyshev -/

theorem r385_conditional_chebyshev {M : ℕ} [NeZero M]
    (H V : ((Fin 4 → ZMod M) → ZMod M) → ℝ)
    (β : ℝ) (c t : ℝ) (ht : 0 < t) :
    (∑ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
        (fun g : ((Fin 4 → ZMod M) → ZMod M) => t ≤ |H g - c|),
        Real.exp (-(β * V g)))
      / ∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g))
    ≤ (∑ g : ((Fin 4 → ZMod M) → ZMod M),
          Real.exp (-(β * V g)) * (H g - c) ^ 2)
      / ((∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g)))
          * t ^ 2) := by
  have hZ := r385_partition_positive V β
  have h := r384_gibbs_enters_the_tail H V β c t ht.le
  have ht2 : 0 < t ^ 2 := pow_pos ht 2
  refine (div_le_div_iff₀ hZ (mul_pos hZ ht2)).mpr ?_
  calc (∑ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
          (fun g : ((Fin 4 → ZMod M) → ZMod M) => t ≤ |H g - c|),
          Real.exp (-(β * V g)))
        * ((∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g))) * t ^ 2)
      = (t ^ 2 * ∑ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
            (fun g : ((Fin 4 → ZMod M) → ZMod M) => t ≤ |H g - c|),
            Real.exp (-(β * V g)))
        * ∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g)) := by
          ring
    _ ≤ (∑ g : ((Fin 4 → ZMod M) → ZMod M),
            Real.exp (-(β * V g)) * (H g - c) ^ 2)
        * ∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g)) :=
        mul_le_mul_of_nonneg_right h hZ.le

end GaugeGibbsConditional
end
