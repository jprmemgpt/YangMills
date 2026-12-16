/-
  R384 — THE EXPONENTIAL FALLOFF
  (THE FIFTY-THIRD INFINITE-VOLUME STONE).

  1. GIBBS UPPER BOUND (§1): `r384_gibbs_upper_bound`.
  2. PARTITION FLOOR (§2): `r384_partition_floor`.
  3. EXPONENTIAL FALLOFF (§3): `r384_exponential_falloff`.
  4. GIBBS ENTERS THE TAIL (§4): `r384_gibbs_enters_the_tail`.

  Baseline: 72a5a22 (R383 GaugeWeightedTail green, 198/198, 0 warnings,
  4/4 notary clean). Target: 199/199.
-/

import YangMills.DualBook.GaugeWeightedTail

noncomputable section
open scoped Classical
namespace GaugeGibbsFalloff
open GaugeWeightedTail

/-! ### 1. The upper bound -/

theorem r384_gibbs_upper_bound {M : ℕ} [NeZero M]
    (V : ((Fin 4 → ZMod M) → ZMod M) → ℝ)
    (β : ℝ) (hβ : 0 ≤ β)
    (c : ℝ) :
    ∑ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
        (fun g : ((Fin 4 → ZMod M) → ZMod M) => c ≤ V g),
        Real.exp (-(β * V g))
    ≤ (((Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
          (fun g : ((Fin 4 → ZMod M) → ZMod M) => c ≤ V g)).card : ℝ)
      * Real.exp (-(β * c)) := by
  have hper : ∀ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
      (fun g : ((Fin 4 → ZMod M) → ZMod M) => c ≤ V g),
      Real.exp (-(β * V g)) ≤ Real.exp (-(β * c)) := by
    intro g hg
    have hq := (Finset.mem_filter.mp hg).2
    have hmul : β * c ≤ β * V g := mul_le_mul_of_nonneg_left hq hβ
    exact Real.exp_le_exp.mpr (neg_le_neg hmul)
  have hsum : ∑ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
      (fun g : ((Fin 4 → ZMod M) → ZMod M) => c ≤ V g),
      Real.exp (-(β * V g))
      ≤ ∑ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
          (fun g : ((Fin 4 → ZMod M) → ZMod M) => c ≤ V g),
          Real.exp (-(β * c)) :=
    Finset.sum_le_sum hper
  have hconst : ∑ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
      (fun g : ((Fin 4 → ZMod M) → ZMod M) => c ≤ V g),
      Real.exp (-(β * c))
    = (((Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
          (fun g : ((Fin 4 → ZMod M) → ZMod M) => c ≤ V g)).card : ℝ)
        * Real.exp (-(β * c)) := by
    rw [Finset.sum_const, nsmul_eq_mul]
  exact hsum.trans_eq hconst

/-! ### 2. The partition floor -/

theorem r384_partition_floor {M : ℕ} [NeZero M]
    (V : ((Fin 4 → ZMod M) → ZMod M) → ℝ)
    (β : ℝ) (hβ : 0 ≤ β)
    (c₀ : ℝ) :
    (((Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
        (fun g : ((Fin 4 → ZMod M) → ZMod M) => V g ≤ c₀)).card : ℝ)
      * Real.exp (-(β * c₀))
    ≤ ∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g)) := by
  have hper : ∀ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
      (fun g : ((Fin 4 → ZMod M) → ZMod M) => V g ≤ c₀),
      Real.exp (-(β * c₀)) ≤ Real.exp (-(β * V g)) := by
    intro g hg
    have hq := (Finset.mem_filter.mp hg).2
    have hmul : β * V g ≤ β * c₀ := mul_le_mul_of_nonneg_left hq hβ
    exact Real.exp_le_exp.mpr (neg_le_neg hmul)
  have hsum : ∑ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
      (fun g : ((Fin 4 → ZMod M) → ZMod M) => V g ≤ c₀),
      Real.exp (-(β * c₀))
      ≤ ∑ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
          (fun g : ((Fin 4 → ZMod M) → ZMod M) => V g ≤ c₀),
          Real.exp (-(β * V g)) :=
    Finset.sum_le_sum hper
  have hconst : ∑ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
      (fun g : ((Fin 4 → ZMod M) → ZMod M) => V g ≤ c₀),
      Real.exp (-(β * c₀))
    = (((Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
          (fun g : ((Fin 4 → ZMod M) → ZMod M) => V g ≤ c₀)).card : ℝ)
        * Real.exp (-(β * c₀)) := by
    rw [Finset.sum_const, nsmul_eq_mul]
  have htot : ∑ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
      (fun g : ((Fin 4 → ZMod M) → ZMod M) => V g ≤ c₀),
      Real.exp (-(β * V g))
      ≤ ∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g)) :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _)
      (fun g _ _ => Real.exp_nonneg _)
  exact (hconst.symm.le.trans hsum).trans htot

/-! ### 3. The falloff pair -/

theorem r384_exponential_falloff {M : ℕ} [NeZero M]
    (V : ((Fin 4 → ZMod M) → ZMod M) → ℝ)
    (β : ℝ) (hβ : 0 ≤ β)
    (c c₀ : ℝ) :
    (∑ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
        (fun g : ((Fin 4 → ZMod M) → ZMod M) => c ≤ V g),
        Real.exp (-(β * V g)))
      * (((Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
          (fun g : ((Fin 4 → ZMod M) → ZMod M) => V g ≤ c₀)).card : ℝ)
    ≤ ((((Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
          (fun g : ((Fin 4 → ZMod M) → ZMod M) => c ≤ V g)).card : ℝ)
        * Real.exp (-(β * (c - c₀))))
      * ∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g)) := by
  have h1 := r384_gibbs_upper_bound V β hβ c
  have h2 := r384_partition_floor V β hβ c₀
  have hNpos : (0 : ℝ) ≤ (((Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
      (fun g : ((Fin 4 → ZMod M) → ZMod M) => c ≤ V g)).card : ℝ) :=
    Nat.cast_nonneg _
  have hN₀ : (0 : ℝ) ≤ (((Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
      (fun g : ((Fin 4 → ZMod M) → ZMod M) => V g ≤ c₀)).card : ℝ) :=
    Nat.cast_nonneg _
  have hecc : (0 : ℝ) ≤ Real.exp (-(β * (c - c₀))) := Real.exp_nonneg _
  have hL : (∑ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
        (fun g : ((Fin 4 → ZMod M) → ZMod M) => c ≤ V g),
        Real.exp (-(β * V g)))
      * (((Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
          (fun g : ((Fin 4 → ZMod M) → ZMod M) => V g ≤ c₀)).card : ℝ)
    ≤ ((((Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
          (fun g : ((Fin 4 → ZMod M) → ZMod M) => c ≤ V g)).card : ℝ)
        * Real.exp (-(β * c)))
      * (((Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
          (fun g : ((Fin 4 → ZMod M) → ZMod M) => V g ≤ c₀)).card : ℝ) :=
    mul_le_mul_of_nonneg_right h1 hN₀
  have hR : ((((Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
          (fun g : ((Fin 4 → ZMod M) → ZMod M) => c ≤ V g)).card : ℝ)
        * Real.exp (-(β * (c - c₀))))
      * ((((Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
          (fun g : ((Fin 4 → ZMod M) → ZMod M) => V g ≤ c₀)).card : ℝ)
        * Real.exp (-(β * c₀)))
    ≤ ((((Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
          (fun g : ((Fin 4 → ZMod M) → ZMod M) => c ≤ V g)).card : ℝ)
        * Real.exp (-(β * (c - c₀))))
      * ∑ g : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * V g)) :=
    mul_le_mul_of_nonneg_left h2 (mul_nonneg hNpos hecc)
  have he : Real.exp (-(β * c))
      = Real.exp (-(β * (c - c₀))) * Real.exp (-(β * c₀)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hEq : ((((Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
          (fun g : ((Fin 4 → ZMod M) → ZMod M) => c ≤ V g)).card : ℝ)
        * Real.exp (-(β * c)))
      * (((Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
          (fun g : ((Fin 4 → ZMod M) → ZMod M) => V g ≤ c₀)).card : ℝ)
    = ((((Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
          (fun g : ((Fin 4 → ZMod M) → ZMod M) => c ≤ V g)).card : ℝ)
        * Real.exp (-(β * (c - c₀))))
      * ((((Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
          (fun g : ((Fin 4 → ZMod M) → ZMod M) => V g ≤ c₀)).card : ℝ)
        * Real.exp (-(β * c₀))) := by
    rw [he]
    ring
  exact hL.trans (hEq.le.trans hR)

/-! ### 4. The ancestor handoff -/

theorem r384_gibbs_enters_the_tail {M : ℕ} [NeZero M]
    (H V : ((Fin 4 → ZMod M) → ZMod M) → ℝ)
    (β : ℝ) (c t : ℝ) (ht : 0 ≤ t) :
    t ^ 2 * ∑ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
        (fun g : ((Fin 4 → ZMod M) → ZMod M) => t ≤ |H g - c|),
        Real.exp (-(β * V g))
    ≤ ∑ g : ((Fin 4 → ZMod M) → ZMod M),
        Real.exp (-(β * V g)) * (H g - c) ^ 2 :=
  r383_markov_tail (M := M) H
    (fun g : ((Fin 4 → ZMod M) → ZMod M) => Real.exp (-(β * V g)))
    (fun _ : ((Fin 4 → ZMod M) → ZMod M) => Real.exp_nonneg _) c t ht

end GaugeGibbsFalloff
end
