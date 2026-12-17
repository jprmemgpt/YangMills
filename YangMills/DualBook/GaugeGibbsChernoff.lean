/-
  R386 — THE CHERNOFF STONE
  (THE FIFTY-FIFTH INFINITE-VOLUME STONE; 201ST MODULE).

  1. CHERNOFF UPPER (§1): `r386_chernoff_upper`.
  2. CHERNOFF LOWER (§2): `r386_chernoff_lower`.
  3. CHERNOFF ABSOLUTE (§3): `r386_chernoff_absolute`.
  4. CHERNOFF TWO-SIDED (§4): `r386_chernoff_two_sided`.

  Baseline: b570ab3 (R385 GaugeGibbsConditional green, 200/200, 0 warnings,
  4/4 notary clean). Target: 201/201.
-/

import YangMills.DualBook.GaugeGibbsConditional

noncomputable section
open scoped Classical
namespace GaugeGibbsChernoff
open GaugeGibbsConditional

/-! ### 1. The Chernoff upper -/

theorem r386_chernoff_upper {M : ℕ} [NeZero M]
    (H V : ((Fin 4 → ZMod M) → ZMod M) → ℝ)
    (β : ℝ) (c t s : ℝ) (hs : 0 ≤ s) :
    (∑ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
        (fun g : ((Fin 4 → ZMod M) → ZMod M) => t ≤ H g - c),
        Real.exp (-(β * V g)))
      / ∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g))
    ≤ ((∑ g : ((Fin 4 → ZMod M) → ZMod M),
          Real.exp (-(β * V g)) * Real.exp (s * (H g - c)))
        * Real.exp (-(s * t)))
      / ∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g)) := by
  have hZ := r385_partition_positive V β
  have hPt : ∀ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
      (fun g : ((Fin 4 → ZMod M) → ZMod M) => t ≤ H g - c),
      Real.exp (-(β * V g))
        ≤ (Real.exp (-(β * V g)) * Real.exp (s * (H g - c)))
          * Real.exp (-(s * t)) := by
    intro g hg
    have hmem : t ≤ H g - c := (Finset.mem_filter.mp hg).2
    have hst : s * t ≤ s * (H g - c) := mul_le_mul_of_nonneg_left hmem hs
    have h1 : (1 : ℝ) ≤ Real.exp (s * (H g - c)) * Real.exp (-(s * t)) := by
      rw [← Real.exp_add, ← sub_eq_add_neg]
      exact Real.one_le_exp_iff.mpr (sub_nonneg.mpr hst)
    have hw : 0 ≤ Real.exp (-(β * V g)) := Real.exp_nonneg _
    calc Real.exp (-(β * V g)) = Real.exp (-(β * V g)) * 1 := by ring
      _ ≤ Real.exp (-(β * V g))
          * (Real.exp (s * (H g - c)) * Real.exp (-(s * t))) :=
          mul_le_mul_of_nonneg_left h1 hw
      _ = (Real.exp (-(β * V g)) * Real.exp (s * (H g - c)))
          * Real.exp (-(s * t)) := by ring
  have hPair : (∑ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
        (fun g : ((Fin 4 → ZMod M) → ZMod M) => t ≤ H g - c),
        Real.exp (-(β * V g)))
      ≤ (∑ g : ((Fin 4 → ZMod M) → ZMod M),
          Real.exp (-(β * V g)) * Real.exp (s * (H g - c)))
        * Real.exp (-(s * t)) := by
    calc (∑ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
            (fun g : ((Fin 4 → ZMod M) → ZMod M) => t ≤ H g - c),
            Real.exp (-(β * V g)))
        ≤ ∑ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
            (fun g : ((Fin 4 → ZMod M) → ZMod M) => t ≤ H g - c),
            (Real.exp (-(β * V g)) * Real.exp (s * (H g - c)))
              * Real.exp (-(s * t)) :=
          Finset.sum_le_sum (fun g hg => hPt g hg)
      _ = (∑ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
            (fun g : ((Fin 4 → ZMod M) → ZMod M) => t ≤ H g - c),
            Real.exp (-(β * V g)) * Real.exp (s * (H g - c)))
          * Real.exp (-(s * t)) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ g : ((Fin 4 → ZMod M) → ZMod M),
            Real.exp (-(β * V g)) * Real.exp (s * (H g - c)))
          * Real.exp (-(s * t)) :=
          mul_le_mul_of_nonneg_right
            (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset _ _)
              (fun _ _ _ => mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)))
            (Real.exp_nonneg _)
  exact (div_le_div_iff₀ hZ hZ).mpr (mul_le_mul_of_nonneg_right hPair hZ.le)

/-! ### 2. The Chernoff lower -/

theorem r386_chernoff_lower {M : ℕ} [NeZero M]
    (H V : ((Fin 4 → ZMod M) → ZMod M) → ℝ)
    (β : ℝ) (c t s : ℝ) (hs : 0 ≤ s) :
    (∑ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
        (fun g : ((Fin 4 → ZMod M) → ZMod M) => H g - c ≤ -t),
        Real.exp (-(β * V g)))
      / ∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g))
    ≤ ((∑ g : ((Fin 4 → ZMod M) → ZMod M),
          Real.exp (-(β * V g)) * Real.exp (-(s * (H g - c))))
        * Real.exp (-(s * t)))
      / ∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g)) := by
  have hZ := r385_partition_positive V β
  have hPt : ∀ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
      (fun g : ((Fin 4 → ZMod M) → ZMod M) => H g - c ≤ -t),
      Real.exp (-(β * V g))
        ≤ (Real.exp (-(β * V g)) * Real.exp (-(s * (H g - c))))
          * Real.exp (-(s * t)) := by
    intro g hg
    have hmem : H g - c ≤ -t := (Finset.mem_filter.mp hg).2
    have hu : s * (H g - c) ≤ s * (-t) :=
      mul_le_mul_of_nonneg_left hmem hs
    have hz : s * (-t) + s * t = 0 := by ring
    have hsum : s * (H g - c) + s * t ≤ 0 :=
      (add_le_add hu (le_refl _)).trans hz.le
    have h1 : (1 : ℝ)
        ≤ Real.exp (-(s * (H g - c))) * Real.exp (-(s * t)) := by
      rw [← Real.exp_add, ← neg_add]
      exact Real.one_le_exp_iff.mpr (neg_nonneg.mpr hsum)
    have hw : 0 ≤ Real.exp (-(β * V g)) := Real.exp_nonneg _
    calc Real.exp (-(β * V g)) = Real.exp (-(β * V g)) * 1 := by ring
      _ ≤ Real.exp (-(β * V g))
          * (Real.exp (-(s * (H g - c))) * Real.exp (-(s * t))) :=
          mul_le_mul_of_nonneg_left h1 hw
      _ = (Real.exp (-(β * V g)) * Real.exp (-(s * (H g - c))))
          * Real.exp (-(s * t)) := by ring
  have hPair : (∑ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
        (fun g : ((Fin 4 → ZMod M) → ZMod M) => H g - c ≤ -t),
        Real.exp (-(β * V g)))
      ≤ (∑ g : ((Fin 4 → ZMod M) → ZMod M),
          Real.exp (-(β * V g)) * Real.exp (-(s * (H g - c))))
        * Real.exp (-(s * t)) := by
    calc (∑ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
            (fun g : ((Fin 4 → ZMod M) → ZMod M) => H g - c ≤ -t),
            Real.exp (-(β * V g)))
        ≤ ∑ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
            (fun g : ((Fin 4 → ZMod M) → ZMod M) => H g - c ≤ -t),
            (Real.exp (-(β * V g)) * Real.exp (-(s * (H g - c))))
              * Real.exp (-(s * t)) :=
          Finset.sum_le_sum (fun g hg => hPt g hg)
      _ = (∑ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
            (fun g : ((Fin 4 → ZMod M) → ZMod M) => H g - c ≤ -t),
            Real.exp (-(β * V g)) * Real.exp (-(s * (H g - c))))
          * Real.exp (-(s * t)) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ g : ((Fin 4 → ZMod M) → ZMod M),
            Real.exp (-(β * V g)) * Real.exp (-(s * (H g - c))))
          * Real.exp (-(s * t)) :=
          mul_le_mul_of_nonneg_right
            (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset _ _)
              (fun _ _ _ => mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)))
            (Real.exp_nonneg _)
  exact (div_le_div_iff₀ hZ hZ).mpr (mul_le_mul_of_nonneg_right hPair hZ.le)

/-! ### 3. The Chernoff absolute -/

theorem r386_chernoff_absolute {M : ℕ} [NeZero M]
    (H V : ((Fin 4 → ZMod M) → ZMod M) → ℝ)
    (β : ℝ) (c t s : ℝ) (hs : 0 ≤ s) :
    (∑ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
        (fun g : ((Fin 4 → ZMod M) → ZMod M) => t ≤ |H g - c|),
        Real.exp (-(β * V g)))
      / ∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g))
    ≤ ((∑ g : ((Fin 4 → ZMod M) → ZMod M),
          Real.exp (-(β * V g)) * Real.exp (s * |H g - c|))
        * Real.exp (-(s * t)))
      / ∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g)) := by
  have hZ := r385_partition_positive V β
  have hPt : ∀ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
      (fun g : ((Fin 4 → ZMod M) → ZMod M) => t ≤ |H g - c|),
      Real.exp (-(β * V g))
        ≤ (Real.exp (-(β * V g)) * Real.exp (s * |H g - c|))
          * Real.exp (-(s * t)) := by
    intro g hg
    have hmem : t ≤ |H g - c| := (Finset.mem_filter.mp hg).2
    have hst : s * t ≤ s * |H g - c| := mul_le_mul_of_nonneg_left hmem hs
    have h1 : (1 : ℝ) ≤ Real.exp (s * |H g - c|) * Real.exp (-(s * t)) := by
      rw [← Real.exp_add, ← sub_eq_add_neg]
      exact Real.one_le_exp_iff.mpr (sub_nonneg.mpr hst)
    have hw : 0 ≤ Real.exp (-(β * V g)) := Real.exp_nonneg _
    calc Real.exp (-(β * V g)) = Real.exp (-(β * V g)) * 1 := by ring
      _ ≤ Real.exp (-(β * V g))
          * (Real.exp (s * |H g - c|) * Real.exp (-(s * t))) :=
          mul_le_mul_of_nonneg_left h1 hw
      _ = (Real.exp (-(β * V g)) * Real.exp (s * |H g - c|))
          * Real.exp (-(s * t)) := by ring
  have hPair : (∑ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
        (fun g : ((Fin 4 → ZMod M) → ZMod M) => t ≤ |H g - c|),
        Real.exp (-(β * V g)))
      ≤ (∑ g : ((Fin 4 → ZMod M) → ZMod M),
          Real.exp (-(β * V g)) * Real.exp (s * |H g - c|))
        * Real.exp (-(s * t)) := by
    calc (∑ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
            (fun g : ((Fin 4 → ZMod M) → ZMod M) => t ≤ |H g - c|),
            Real.exp (-(β * V g)))
        ≤ ∑ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
            (fun g : ((Fin 4 → ZMod M) → ZMod M) => t ≤ |H g - c|),
            (Real.exp (-(β * V g)) * Real.exp (s * |H g - c|))
              * Real.exp (-(s * t)) :=
          Finset.sum_le_sum (fun g hg => hPt g hg)
      _ = (∑ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
            (fun g : ((Fin 4 → ZMod M) → ZMod M) => t ≤ |H g - c|),
            Real.exp (-(β * V g)) * Real.exp (s * |H g - c|))
          * Real.exp (-(s * t)) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ g : ((Fin 4 → ZMod M) → ZMod M),
            Real.exp (-(β * V g)) * Real.exp (s * |H g - c|))
          * Real.exp (-(s * t)) :=
          mul_le_mul_of_nonneg_right
            (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset _ _)
              (fun _ _ _ => mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)))
            (Real.exp_nonneg _)
  exact (div_le_div_iff₀ hZ hZ).mpr (mul_le_mul_of_nonneg_right hPair hZ.le)

/-! ### 4. The Chernoff two-sided -/

theorem r386_chernoff_two_sided {M : ℕ} [NeZero M]
    (H V : ((Fin 4 → ZMod M) → ZMod M) → ℝ)
    (β : ℝ) (c t s : ℝ) (hs : 0 ≤ s) :
    (∑ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
        (fun g : ((Fin 4 → ZMod M) → ZMod M) => t ≤ |H g - c|),
        Real.exp (-(β * V g)))
      / ∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g))
    ≤ (((∑ g : ((Fin 4 → ZMod M) → ZMod M),
            Real.exp (-(β * V g)) * Real.exp (s * (H g - c)))
        + ∑ g : ((Fin 4 → ZMod M) → ZMod M),
            Real.exp (-(β * V g)) * Real.exp (-(s * (H g - c))))
        * Real.exp (-(s * t)))
      / ∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g)) := by
  have hZ := r385_partition_positive V β
  have h3 := r386_chernoff_absolute H V β c t s hs
  have hpt : ∀ g : ((Fin 4 → ZMod M) → ZMod M),
      Real.exp (s * |H g - c|)
        ≤ Real.exp (s * (H g - c)) + Real.exp (-(s * (H g - c))) := by
    intro g
    rcases abs_cases (H g - c) with ⟨hc, _⟩ | ⟨hc, _⟩
    · rw [hc]
      exact le_add_of_nonneg_right (Real.exp_nonneg _)
    · rw [hc, mul_neg]
      exact le_add_of_nonneg_left (Real.exp_nonneg _)
  have hw : ∀ g : ((Fin 4 → ZMod M) → ZMod M),
      0 ≤ Real.exp (-(β * V g)) := fun _ => Real.exp_nonneg _
  have hW : (∑ g : ((Fin 4 → ZMod M) → ZMod M),
        Real.exp (-(β * V g)) * Real.exp (s * |H g - c|))
      ≤ (∑ g : ((Fin 4 → ZMod M) → ZMod M),
          Real.exp (-(β * V g)) * Real.exp (s * (H g - c)))
        + ∑ g : ((Fin 4 → ZMod M) → ZMod M),
            Real.exp (-(β * V g)) * Real.exp (-(s * (H g - c))) := by
    calc (∑ g : ((Fin 4 → ZMod M) → ZMod M),
            Real.exp (-(β * V g)) * Real.exp (s * |H g - c|))
        ≤ ∑ g : ((Fin 4 → ZMod M) → ZMod M),
            Real.exp (-(β * V g))
              * (Real.exp (s * (H g - c)) + Real.exp (-(s * (H g - c)))) :=
          Finset.sum_le_sum (fun g _ => mul_le_mul_of_nonneg_left (hpt g) (hw g))
      _ = ∑ g : ((Fin 4 → ZMod M) → ZMod M),
            (Real.exp (-(β * V g)) * Real.exp (s * (H g - c))
              + Real.exp (-(β * V g)) * Real.exp (-(s * (H g - c)))) :=
          Finset.sum_congr rfl (fun g _ => by rw [mul_add])
      _ = (∑ g : ((Fin 4 → ZMod M) → ZMod M),
            Real.exp (-(β * V g)) * Real.exp (s * (H g - c)))
          + ∑ g : ((Fin 4 → ZMod M) → ZMod M),
              Real.exp (-(β * V g)) * Real.exp (-(s * (H g - c))) :=
          by rw [Finset.sum_add_distrib]
  refine h3.trans ?_
  refine (div_le_div_iff₀ hZ hZ).mpr ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hW (Real.exp_nonneg _)) hZ.le

end GaugeGibbsChernoff
end
