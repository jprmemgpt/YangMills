/-
  R387 — THE Z-FREE RATE STONE
  (THE FIFTY-SIXTH INFINITE-VOLUME STONE; 202ND MODULE).

  1. Z-FREE UPPER (§1): `r387_zfree_upper`.
  2. Z-FREE LOWER (§2): `r387_zfree_lower`.
  3. Z-FREE ABSOLUTE (§3): `r387_zfree_absolute`.
  4. Z-FREE TWO-SIDED (§4): `r387_zfree_two_sided`.

  Baseline: 455ea02 (R386 GaugeGibbsChernoff green, 201/201, 0 warnings,
  4/4 notary clean). Target: 202/202.
-/

import YangMills.DualBook.GaugeGibbsChernoff

noncomputable section
open scoped Classical
namespace GaugeGibbsZFree
open GaugeGibbsChernoff
open GaugeGibbsConditional

/-! ### 1. The Z-free upper -/

theorem r387_zfree_upper {M : ℕ} [NeZero M]
    (H V : ((Fin 4 → ZMod M) → ZMod M) → ℝ)
    (β : ℝ) (c t s B : ℝ) (hs : 0 ≤ s)
    (hB : ∀ g : ((Fin 4 → ZMod M) → ZMod M), |H g - c| ≤ B) :
    (∑ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
        (fun g : ((Fin 4 → ZMod M) → ZMod M) => t ≤ H g - c),
        Real.exp (-(β * V g)))
      / ∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g))
    ≤ Real.exp (-(s * (t - B))) := by
  have hZ := r385_partition_positive V β
  have hu : ∀ g : ((Fin 4 → ZMod M) → ZMod M),
      s * (H g - c) ≤ s * B :=
    fun g => mul_le_mul_of_nonneg_left (abs_le.mp (hB g)).2 hs
  have hpt : ∀ g : ((Fin 4 → ZMod M) → ZMod M),
      Real.exp (-(β * V g)) * Real.exp (s * (H g - c))
        ≤ Real.exp (-(β * V g)) * Real.exp (s * B) :=
    fun g => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hu g))
      (Real.exp_nonneg _)
  have hM : (∑ g : ((Fin 4 → ZMod M) → ZMod M),
        Real.exp (-(β * V g)) * Real.exp (s * (H g - c)))
      ≤ Real.exp (s * B)
        * ∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g)) := by
    calc (∑ g : ((Fin 4 → ZMod M) → ZMod M),
          Real.exp (-(β * V g)) * Real.exp (s * (H g - c)))
        ≤ ∑ g : ((Fin 4 → ZMod M) → ZMod M),
            Real.exp (-(β * V g)) * Real.exp (s * B) :=
          Finset.sum_le_sum (fun g _ => hpt g)
      _ = (∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g)))
          * Real.exp (s * B) := (Finset.sum_mul _ _ _).symm
      _ = Real.exp (s * B)
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g)) :=
          mul_comm _ _
  have h1 := r386_chernoff_upper H V β c t s hs
  have h2 : (∑ g : ((Fin 4 → ZMod M) → ZMod M),
        Real.exp (-(β * V g)) * Real.exp (s * (H g - c)))
      * Real.exp (-(s * t))
      ≤ (Real.exp (s * B)
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g)))
        * Real.exp (-(s * t)) :=
    mul_le_mul_of_nonneg_right hM (Real.exp_nonneg _)
  have hC : ((Real.exp (s * B)
        * ∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g)))
        * Real.exp (-(s * t)))
      / ∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g))
      = Real.exp (s * B) * Real.exp (-(s * t)) := by
    have hEq : ((Real.exp (s * B)
        * ∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g)))
        * Real.exp (-(s * t)))
        = (Real.exp (s * B) * Real.exp (-(s * t)))
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g)) := by
      ring
    rw [hEq, mul_div_cancel_right₀ _ (ne_of_gt hZ)]
  calc (∑ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
        (fun g : ((Fin 4 → ZMod M) → ZMod M) => t ≤ H g - c),
        Real.exp (-(β * V g)))
      / ∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g))
      ≤ ((Real.exp (s * B)
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g)))
          * Real.exp (-(s * t)))
        / ∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g)) :=
        h1.trans ((div_le_div_iff₀ hZ hZ).mpr
          (mul_le_mul_of_nonneg_right h2 hZ.le))
    _ = Real.exp (s * B) * Real.exp (-(s * t)) := hC
    _ = Real.exp (-(s * (t - B))) := by
        rw [← Real.exp_add]
        congr 1
        ring

/-! ### 2. The Z-free lower -/

theorem r387_zfree_lower {M : ℕ} [NeZero M]
    (H V : ((Fin 4 → ZMod M) → ZMod M) → ℝ)
    (β : ℝ) (c t s B : ℝ) (hs : 0 ≤ s)
    (hB : ∀ g : ((Fin 4 → ZMod M) → ZMod M), |H g - c| ≤ B) :
    (∑ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
        (fun g : ((Fin 4 → ZMod M) → ZMod M) => H g - c ≤ -t),
        Real.exp (-(β * V g)))
      / ∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g))
    ≤ Real.exp (-(s * (t - B))) := by
  have hZ := r385_partition_positive V β
  have hn : ∀ g : ((Fin 4 → ZMod M) → ZMod M), -(H g - c) ≤ B :=
    fun g => (neg_le_neg (abs_le.mp (hB g)).1).trans_eq (neg_neg B)
  have hu' : ∀ g : ((Fin 4 → ZMod M) → ZMod M),
      -(s * (H g - c)) ≤ s * B := by
    intro g
    have h := mul_le_mul_of_nonneg_left (hn g) hs
    rw [← mul_neg]
    exact h
  have hpt : ∀ g : ((Fin 4 → ZMod M) → ZMod M),
      Real.exp (-(β * V g)) * Real.exp (-(s * (H g - c)))
        ≤ Real.exp (-(β * V g)) * Real.exp (s * B) :=
    fun g => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hu' g))
      (Real.exp_nonneg _)
  have hM : (∑ g : ((Fin 4 → ZMod M) → ZMod M),
        Real.exp (-(β * V g)) * Real.exp (-(s * (H g - c))))
      ≤ Real.exp (s * B)
        * ∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g)) := by
    calc (∑ g : ((Fin 4 → ZMod M) → ZMod M),
          Real.exp (-(β * V g)) * Real.exp (-(s * (H g - c))))
        ≤ ∑ g : ((Fin 4 → ZMod M) → ZMod M),
            Real.exp (-(β * V g)) * Real.exp (s * B) :=
          Finset.sum_le_sum (fun g _ => hpt g)
      _ = (∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g)))
          * Real.exp (s * B) := (Finset.sum_mul _ _ _).symm
      _ = Real.exp (s * B)
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g)) :=
          mul_comm _ _
  have h1 := r386_chernoff_lower H V β c t s hs
  have h2 : (∑ g : ((Fin 4 → ZMod M) → ZMod M),
        Real.exp (-(β * V g)) * Real.exp (-(s * (H g - c))))
      * Real.exp (-(s * t))
      ≤ (Real.exp (s * B)
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g)))
        * Real.exp (-(s * t)) :=
    mul_le_mul_of_nonneg_right hM (Real.exp_nonneg _)
  have hC : ((Real.exp (s * B)
        * ∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g)))
        * Real.exp (-(s * t)))
      / ∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g))
      = Real.exp (s * B) * Real.exp (-(s * t)) := by
    have hEq : ((Real.exp (s * B)
        * ∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g)))
        * Real.exp (-(s * t)))
        = (Real.exp (s * B) * Real.exp (-(s * t)))
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g)) := by
      ring
    rw [hEq, mul_div_cancel_right₀ _ (ne_of_gt hZ)]
  calc (∑ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
        (fun g : ((Fin 4 → ZMod M) → ZMod M) => H g - c ≤ -t),
        Real.exp (-(β * V g)))
      / ∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g))
      ≤ ((Real.exp (s * B)
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g)))
          * Real.exp (-(s * t)))
        / ∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g)) :=
        h1.trans ((div_le_div_iff₀ hZ hZ).mpr
          (mul_le_mul_of_nonneg_right h2 hZ.le))
    _ = Real.exp (s * B) * Real.exp (-(s * t)) := hC
    _ = Real.exp (-(s * (t - B))) := by
        rw [← Real.exp_add]
        congr 1
        ring

/-! ### 3. The Z-free absolute -/

theorem r387_zfree_absolute {M : ℕ} [NeZero M]
    (H V : ((Fin 4 → ZMod M) → ZMod M) → ℝ)
    (β : ℝ) (c t s B : ℝ) (hs : 0 ≤ s)
    (hB : ∀ g : ((Fin 4 → ZMod M) → ZMod M), |H g - c| ≤ B) :
    (∑ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
        (fun g : ((Fin 4 → ZMod M) → ZMod M) => t ≤ |H g - c|),
        Real.exp (-(β * V g)))
      / ∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g))
    ≤ Real.exp (-(s * (t - B))) := by
  have hZ := r385_partition_positive V β
  have hu : ∀ g : ((Fin 4 → ZMod M) → ZMod M),
      s * |H g - c| ≤ s * B :=
    fun g => mul_le_mul_of_nonneg_left (hB g) hs
  have hpt : ∀ g : ((Fin 4 → ZMod M) → ZMod M),
      Real.exp (-(β * V g)) * Real.exp (s * |H g - c|)
        ≤ Real.exp (-(β * V g)) * Real.exp (s * B) :=
    fun g => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hu g))
      (Real.exp_nonneg _)
  have hM : (∑ g : ((Fin 4 → ZMod M) → ZMod M),
        Real.exp (-(β * V g)) * Real.exp (s * |H g - c|))
      ≤ Real.exp (s * B)
        * ∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g)) := by
    calc (∑ g : ((Fin 4 → ZMod M) → ZMod M),
          Real.exp (-(β * V g)) * Real.exp (s * |H g - c|))
        ≤ ∑ g : ((Fin 4 → ZMod M) → ZMod M),
            Real.exp (-(β * V g)) * Real.exp (s * B) :=
          Finset.sum_le_sum (fun g _ => hpt g)
      _ = (∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g)))
          * Real.exp (s * B) := (Finset.sum_mul _ _ _).symm
      _ = Real.exp (s * B)
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g)) :=
          mul_comm _ _
  have h1 := r386_chernoff_absolute H V β c t s hs
  have h2 : (∑ g : ((Fin 4 → ZMod M) → ZMod M),
        Real.exp (-(β * V g)) * Real.exp (s * |H g - c|))
      * Real.exp (-(s * t))
      ≤ (Real.exp (s * B)
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g)))
        * Real.exp (-(s * t)) :=
    mul_le_mul_of_nonneg_right hM (Real.exp_nonneg _)
  have hC : ((Real.exp (s * B)
        * ∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g)))
        * Real.exp (-(s * t)))
      / ∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g))
      = Real.exp (s * B) * Real.exp (-(s * t)) := by
    have hEq : ((Real.exp (s * B)
        * ∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g)))
        * Real.exp (-(s * t)))
        = (Real.exp (s * B) * Real.exp (-(s * t)))
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g)) := by
      ring
    rw [hEq, mul_div_cancel_right₀ _ (ne_of_gt hZ)]
  calc (∑ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
        (fun g : ((Fin 4 → ZMod M) → ZMod M) => t ≤ |H g - c|),
        Real.exp (-(β * V g)))
      / ∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g))
      ≤ ((Real.exp (s * B)
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g)))
          * Real.exp (-(s * t)))
        / ∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g)) :=
        h1.trans ((div_le_div_iff₀ hZ hZ).mpr
          (mul_le_mul_of_nonneg_right h2 hZ.le))
    _ = Real.exp (s * B) * Real.exp (-(s * t)) := hC
    _ = Real.exp (-(s * (t - B))) := by
        rw [← Real.exp_add]
        congr 1
        ring

/-! ### 4. The Z-free two-sided -/

theorem r387_zfree_two_sided {M : ℕ} [NeZero M]
    (H V : ((Fin 4 → ZMod M) → ZMod M) → ℝ)
    (β : ℝ) (c t s B : ℝ) (hs : 0 ≤ s)
    (hB : ∀ g : ((Fin 4 → ZMod M) → ZMod M), |H g - c| ≤ B) :
    (∑ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
        (fun g : ((Fin 4 → ZMod M) → ZMod M) => t ≤ |H g - c|),
        Real.exp (-(β * V g)))
      / ∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g))
    ≤ 2 * Real.exp (-(s * (t - B))) := by
  have hZ := r385_partition_positive V β
  have hn : ∀ g : ((Fin 4 → ZMod M) → ZMod M), -(H g - c) ≤ B :=
    fun g => (neg_le_neg (abs_le.mp (hB g)).1).trans_eq (neg_neg B)
  have hu : ∀ g : ((Fin 4 → ZMod M) → ZMod M),
      s * (H g - c) ≤ s * B :=
    fun g => mul_le_mul_of_nonneg_left (abs_le.mp (hB g)).2 hs
  have hu' : ∀ g : ((Fin 4 → ZMod M) → ZMod M),
      -(s * (H g - c)) ≤ s * B := by
    intro g
    have h := mul_le_mul_of_nonneg_left (hn g) hs
    rw [← mul_neg]
    exact h
  have hptU : ∀ g : ((Fin 4 → ZMod M) → ZMod M),
      Real.exp (-(β * V g)) * Real.exp (s * (H g - c))
        ≤ Real.exp (-(β * V g)) * Real.exp (s * B) :=
    fun g => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hu g))
      (Real.exp_nonneg _)
  have hptL : ∀ g : ((Fin 4 → ZMod M) → ZMod M),
      Real.exp (-(β * V g)) * Real.exp (-(s * (H g - c)))
        ≤ Real.exp (-(β * V g)) * Real.exp (s * B) :=
    fun g => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hu' g))
      (Real.exp_nonneg _)
  have hMU : (∑ g : ((Fin 4 → ZMod M) → ZMod M),
        Real.exp (-(β * V g)) * Real.exp (s * (H g - c)))
      ≤ Real.exp (s * B)
        * ∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g)) := by
    calc (∑ g : ((Fin 4 → ZMod M) → ZMod M),
          Real.exp (-(β * V g)) * Real.exp (s * (H g - c)))
        ≤ ∑ g : ((Fin 4 → ZMod M) → ZMod M),
            Real.exp (-(β * V g)) * Real.exp (s * B) :=
          Finset.sum_le_sum (fun g _ => hptU g)
      _ = (∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g)))
          * Real.exp (s * B) := (Finset.sum_mul _ _ _).symm
      _ = Real.exp (s * B)
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g)) :=
          mul_comm _ _
  have hML : (∑ g : ((Fin 4 → ZMod M) → ZMod M),
        Real.exp (-(β * V g)) * Real.exp (-(s * (H g - c))))
      ≤ Real.exp (s * B)
        * ∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g)) := by
    calc (∑ g : ((Fin 4 → ZMod M) → ZMod M),
          Real.exp (-(β * V g)) * Real.exp (-(s * (H g - c))))
        ≤ ∑ g : ((Fin 4 → ZMod M) → ZMod M),
            Real.exp (-(β * V g)) * Real.exp (s * B) :=
          Finset.sum_le_sum (fun g _ => hptL g)
      _ = (∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g)))
          * Real.exp (s * B) := (Finset.sum_mul _ _ _).symm
      _ = Real.exp (s * B)
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g)) :=
          mul_comm _ _
  have hSum : ((∑ g : ((Fin 4 → ZMod M) → ZMod M),
        Real.exp (-(β * V g)) * Real.exp (s * (H g - c)))
      + ∑ g : ((Fin 4 → ZMod M) → ZMod M),
          Real.exp (-(β * V g)) * Real.exp (-(s * (H g - c))))
      ≤ (2 * Real.exp (s * B))
        * ∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g)) := by
    calc (∑ g : ((Fin 4 → ZMod M) → ZMod M),
          Real.exp (-(β * V g)) * Real.exp (s * (H g - c)))
        + ∑ g : ((Fin 4 → ZMod M) → ZMod M),
            Real.exp (-(β * V g)) * Real.exp (-(s * (H g - c)))
        ≤ (Real.exp (s * B)
            * ∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g)))
          + (Real.exp (s * B)
            * ∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g))) :=
          add_le_add hMU hML
      _ = (2 * Real.exp (s * B))
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g)) := by
          ring
  have h1 := r386_chernoff_two_sided H V β c t s hs
  have h2 : ((∑ g : ((Fin 4 → ZMod M) → ZMod M),
        Real.exp (-(β * V g)) * Real.exp (s * (H g - c)))
      + ∑ g : ((Fin 4 → ZMod M) → ZMod M),
          Real.exp (-(β * V g)) * Real.exp (-(s * (H g - c))))
      * Real.exp (-(s * t))
      ≤ ((2 * Real.exp (s * B))
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g)))
        * Real.exp (-(s * t)) :=
    mul_le_mul_of_nonneg_right hSum (Real.exp_nonneg _)
  have hC : (((2 * Real.exp (s * B))
        * ∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g)))
        * Real.exp (-(s * t)))
      / ∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g))
      = 2 * (Real.exp (s * B) * Real.exp (-(s * t))) := by
    have hEq : (((2 * Real.exp (s * B))
        * ∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g)))
        * Real.exp (-(s * t)))
        = (2 * (Real.exp (s * B) * Real.exp (-(s * t))))
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g)) := by
      ring
    rw [hEq, mul_div_cancel_right₀ _ (ne_of_gt hZ)]
  calc (∑ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
        (fun g : ((Fin 4 → ZMod M) → ZMod M) => t ≤ |H g - c|),
        Real.exp (-(β * V g)))
      / ∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g))
      ≤ (((2 * Real.exp (s * B))
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g)))
          * Real.exp (-(s * t)))
        / ∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g)) :=
        h1.trans ((div_le_div_iff₀ hZ hZ).mpr
          (mul_le_mul_of_nonneg_right h2 hZ.le))
    _ = 2 * (Real.exp (s * B) * Real.exp (-(s * t))) := hC
    _ = 2 * Real.exp (-(s * (t - B))) := by
        rw [← Real.exp_add]
        congr 2
        ring

end GaugeGibbsZFree
end
