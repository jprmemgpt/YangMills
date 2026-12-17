/-
  R389 — THE VOLUME-UNIFORM TIGHTNESS STONE
  (THE FIFTY-EIGHTH INFINITE-VOLUME STONE; 204TH MODULE).

  1. UNIFORM ABSOLUTE ZERO (§1): `r389_uniform_absolute_zero`.
  2. UNIFORM WITHIN ONE (§2): `r389_uniform_within_one`.
  3. UNIFORM TIGHT (§3): `r389_uniform_tight`.
  4. UNIFORM LAW ZERO (§4): `r389_uniform_law_zero`.

  Baseline: 6029c3d (R388 GaugeGibbsSharp green, 203/203, 0 warnings,
  4/4 notary clean). Target: 204/204.
-/

import YangMills.DualBook.GaugeGibbsSharp

noncomputable section
open scoped Classical
namespace GaugeUniformTight
open GaugeGibbsSharp

/-! ### 1. The uniform absolute zero -/

theorem r389_uniform_absolute_zero
    (famH famV : (M : ℕ) → (((Fin 4 → ZMod M) → ZMod M) → ℝ))
    (famC : (M : ℕ) → ℝ)
    (β : ℝ) (t B : ℝ)
    (hB : ∀ (M : ℕ) [NeZero M],
      ∀ g : ((Fin 4 → ZMod M) → ZMod M), |famH M g - famC M| ≤ B)
    (hBt : B < t) :
    ∀ (M : ℕ) [NeZero M],
    (∑ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
        (fun g : ((Fin 4 → ZMod M) → ZMod M) =>
          t ≤ |famH M g - famC M|),
        Real.exp (-(β * famV M g)))
      / ∑ g : ((Fin 4 → ZMod M) → ZMod M),
        Real.exp (-(β * famV M g))
    = 0 := by
  intro M _
  exact r388_sharp_absolute_zero (famH M) (famV M) β
    (famC M) t B (hB M) hBt

/-! ### 2. The uniform within-one -/

theorem r389_uniform_within_one
    (famH famV : (M : ℕ) → (((Fin 4 → ZMod M) → ZMod M) → ℝ))
    (famC : (M : ℕ) → ℝ)
    (β : ℝ) (B : ℝ)
    (hB : ∀ (M : ℕ) [NeZero M],
      ∀ g : ((Fin 4 → ZMod M) → ZMod M), |famH M g - famC M| ≤ B) :
    ∀ (M : ℕ) [NeZero M],
    (∑ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
        (fun g : ((Fin 4 → ZMod M) → ZMod M) =>
          |famH M g - famC M| ≤ B),
        Real.exp (-(β * famV M g)))
      / ∑ g : ((Fin 4 → ZMod M) → ZMod M),
        Real.exp (-(β * famV M g))
    = 1 := by
  intro M _
  exact r388_sharp_within_one (famH M) (famV M) β
    (famC M) B (hB M)

/-! ### 3. The tightness (the ε-form) -/

theorem r389_uniform_tight
    (famH famV : (M : ℕ) → (((Fin 4 → ZMod M) → ZMod M) → ℝ))
    (famC : (M : ℕ) → ℝ)
    (β : ℝ) (B : ℝ)
    (hB : ∀ (M : ℕ) [NeZero M],
      ∀ g : ((Fin 4 → ZMod M) → ZMod M), |famH M g - famC M| ≤ B)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, ∀ (M : ℕ) [NeZero M],
    (∑ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
        (fun g : ((Fin 4 → ZMod M) → ZMod M) =>
          R ≤ |famH M g - famC M|),
        Real.exp (-(β * famV M g)))
      / ∑ g : ((Fin 4 → ZMod M) → ZMod M),
        Real.exp (-(β * famV M g))
    ≤ ε := by
  refine ⟨B + 1, fun M _ => ?_⟩
  have h0 := r389_uniform_absolute_zero famH famV famC β (B + 1) B hB
    (by linarith) M
  exact h0.le.trans hε.le

/-! ### 4. The uniform law zero (the observable's own law) -/

theorem r389_uniform_law_zero
    (famH famV : (M : ℕ) → (((Fin 4 → ZMod M) → ZMod M) → ℝ))
    (famC : (M : ℕ) → ℝ)
    (β : ℝ) (t B C : ℝ)
    (hB : ∀ (M : ℕ) [NeZero M],
      ∀ g : ((Fin 4 → ZMod M) → ZMod M), |famH M g - famC M| ≤ B)
    (hC : ∀ (M : ℕ) [NeZero M], |famC M| ≤ C)
    (hBt : B + C < t) :
    ∀ (M : ℕ) [NeZero M],
    (∑ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
        (fun g : ((Fin 4 → ZMod M) → ZMod M) => t ≤ |famH M g|),
        Real.exp (-(β * famV M g)))
      / ∑ g : ((Fin 4 → ZMod M) → ZMod M),
        Real.exp (-(β * famV M g))
    = 0 := by
  intro M _
  have hB' : ∀ g : ((Fin 4 → ZMod M) → ZMod M),
      |famH M g| ≤ B + C := by
    intro g
    have h1 : famH M g - famC M + famC M = famH M g := by ring
    calc |famH M g|
        = |famH M g - famC M + famC M| := by rw [h1]
      _ ≤ |famH M g - famC M| + |famC M| := abs_add_le _ _
      _ ≤ B + C := add_le_add (hB M g) (hC M)
  have hE : (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
      (fun g : ((Fin 4 → ZMod M) → ZMod M) => t ≤ |famH M g|)
      = ∅ := by
    refine Finset.filter_eq_empty_iff.mpr (fun g _ hg => ?_)
    exact (not_le.mpr hBt) (hg.trans (hB' g))
  rw [hE, Finset.sum_empty, zero_div]

end GaugeUniformTight
end
