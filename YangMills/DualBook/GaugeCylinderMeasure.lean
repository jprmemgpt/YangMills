/-
  R393 — THE CYLINDER MEASURE STONE
  (THE SIXTY-SECOND INFINITE-VOLUME STONE; 208TH MODULE).

  0. CARRIER (§0): `r393_pmf`.
  1. PROBABILITY LAW (§1): `r393_cyl_isProbability`.
  2. CENTERED BOX, MEASURE FORM (§2): `r393_cyl_box_centered_full`.
  3. UNCENTERED BOX, MEASURE FORM (§3): `r393_cyl_box_uncentered_full`.

  Baseline: 35c5d34 (R392 CylinderBox green, 207/207, 0 warnings,
  3/3 notary clean). Target: 208/208.
-/

import YangMills.DualBook.CylinderBox
import Mathlib.Probability.ProbabilityMassFunction.Basic

noncomputable section
open scoped Classical
namespace GaugeCylinderMeasure
open GaugeCylinderBox
open GaugeCylinderCap
open MeasureTheory

/-! ### 0. The carrier -/

def r393_pmf
    (famV : (M : ℕ) → (((Fin 4 → ZMod M) → ZMod M) → ℝ))
    (β : ℝ) (M : ℕ) [NeZero M] :
    PMF ((Fin 4 → ZMod M) → ZMod M) :=
  PMF.ofFintype
    (fun g => ENNReal.ofReal
      (Real.exp (-(β * famV M g)) /
        ∑ g' : ((Fin 4 → ZMod M) → ZMod M), Real.exp (-(β * famV M g'))))
    (by
      have hS := r392_normalizer_pos famV β M
      rw [← ENNReal.ofReal_sum_of_nonneg
        (fun g _ => div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt hS))]
      rw [← Finset.sum_div, div_self (ne_of_gt hS), ENNReal.ofReal_one])

/-! ### 1. The probability law -/

theorem r393_cyl_isProbability
    (famV : (M : ℕ) → (((Fin 4 → ZMod M) → ZMod M) → ℝ))
    (β : ℝ) (M : ℕ) [NeZero M]
    [MeasurableSpace ((Fin 4 → ZMod M) → ZMod M)] :
    MeasureTheory.IsProbabilityMeasure ((r393_pmf famV β M).toMeasure) :=
  inferInstance

/-! ### 2. The centered box, measure form -/

theorem r393_cyl_box_centered_full
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (famH : (M : ℕ) → (ι → (((Fin 4 → ZMod M) → ZMod M) → ℝ)))
    (famV : (M : ℕ) → (((Fin 4 → ZMod M) → ZMod M) → ℝ))
    (famC : (M : ℕ) → ι → ℝ)
    (β : ℝ) (Bb : ι → ℝ)
    (hB : ∀ (M : ℕ) [NeZero M],
      ∀ (i : ι), ∀ g : ((Fin 4 → ZMod M) → ZMod M),
        |famH M i g - famC M i| ≤ Bb i) :
    ∃ R : ℝ, ∀ (M : ℕ) [NeZero M]
      [MeasurableSpace ((Fin 4 → ZMod M) → ZMod M)],
      (r393_pmf famV β M).toMeasure
        {g : ((Fin 4 → ZMod M) → ZMod M) |
          ∀ i : ι, |famH M i g - famC M i| ≤ R} = 1 := by
  obtain ⟨Bhat, hBhat⟩ := r391_finite_cap Bb
  refine ⟨Bhat, fun M _ _ => ?_⟩
  have hF : {g : ((Fin 4 → ZMod M) → ZMod M) |
      ∀ i : ι, |famH M i g - famC M i| ≤ Bhat} = Set.univ := by
    ext g
    constructor
    · intro _
      exact Set.mem_univ g
    · intro _
      exact fun i => (hB M i g).trans (hBhat i)
  have := r393_cyl_isProbability famV β M
  rw [hF, measure_univ]

/-! ### 3. The uncentered box, measure form -/

theorem r393_cyl_box_uncentered_full
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (famH : (M : ℕ) → (ι → (((Fin 4 → ZMod M) → ZMod M) → ℝ)))
    (famV : (M : ℕ) → (((Fin 4 → ZMod M) → ZMod M) → ℝ))
    (famC : (M : ℕ) → ι → ℝ)
    (β : ℝ) (Bb Cc : ι → ℝ)
    (hB : ∀ (M : ℕ) [NeZero M],
      ∀ (i : ι), ∀ g : ((Fin 4 → ZMod M) → ZMod M),
        |famH M i g - famC M i| ≤ Bb i)
    (hC : ∀ (M : ℕ) [NeZero M],
      ∀ (i : ι), |famC M i| ≤ Cc i) :
    ∃ R : ℝ, ∀ (M : ℕ) [NeZero M]
      [MeasurableSpace ((Fin 4 → ZMod M) → ZMod M)],
      (r393_pmf famV β M).toMeasure
        {g : ((Fin 4 → ZMod M) → ZMod M) |
          ∀ i : ι, |famH M i g| ≤ R} = 1 := by
  obtain ⟨Bhat, hBhat⟩ := r391_finite_cap Bb
  obtain ⟨Chat, hChat⟩ := r391_finite_cap Cc
  refine ⟨Bhat + Chat, fun M _ _ => ?_⟩
  have hAB : ∀ (i : ι), ∀ g : ((Fin 4 → ZMod M) → ZMod M),
      |famH M i g| ≤ Bb i + Cc i := by
    intro i g
    have h1 : famH M i g - famC M i + famC M i = famH M i g := by ring
    calc |famH M i g|
        = |famH M i g - famC M i + famC M i| := by rw [h1]
      _ ≤ |famH M i g - famC M i| + |famC M i| := abs_add_le _ _
      _ ≤ Bb i + Cc i := add_le_add (hB M i g) (hC M i)
  have hF : {g : ((Fin 4 → ZMod M) → ZMod M) |
      ∀ i : ι, |famH M i g| ≤ Bhat + Chat} = Set.univ := by
    ext g
    constructor
    · intro _
      exact Set.mem_univ g
    · intro _
      exact fun i => (hAB i g).trans (add_le_add (hBhat i) (hChat i))
  have := r393_cyl_isProbability famV β M
  rw [hF, measure_univ]

end GaugeCylinderMeasure
end
