/-
  R392 — THE CYLINDER BOX STONE
  (THE SIXTY-FIRST INFINITE-VOLUME STONE; 207TH MODULE).

  1. NORMALIZER POS (§1): `r392_normalizer_pos`.
  2. CENTERED BOX (§2): `r392_box_centered`.
  3. UNCENTERED BOX (§3): `r392_box_all_mass`.

  Baseline: 2cb9138 (R391 GaugeCylinderCap green, 206/206, 0 warnings,
  3/3 notary clean). Target: 207/207.
-/

import YangMills.DualBook.GaugeCylinderCap

noncomputable section
open scoped Classical
namespace GaugeCylinderBox
open GaugeCylinderCap
open GaugeUniformTight

/-! ### 1. The normalizer -/

theorem r392_normalizer_pos
    (famV : (M : ℕ) → (((Fin 4 → ZMod M) → ZMod M) → ℝ))
    (β : ℝ) :
    ∀ (M : ℕ) [NeZero M],
    0 < ∑ g : ((Fin 4 → ZMod M) → ZMod M),
      Real.exp (-(β * famV M g)) := by
  intro M _
  have hB0 : ∀ (M : ℕ) [NeZero M],
      ∀ g : ((Fin 4 → ZMod M) → ZMod M),
        |(fun (M : ℕ) (_ : ((Fin 4 → ZMod M) → ZMod M)) => (0 : ℝ)) M g
            - (fun (_ : ℕ) => (0 : ℝ)) M| ≤ 0 := by
    intro _ _ _
    show |(0 : ℝ) - (0 : ℝ)| ≤ 0
    rw [sub_self, abs_zero]
  have h1 := r389_uniform_within_one
    (fun (M : ℕ) (_ : ((Fin 4 → ZMod M) → ZMod M)) => (0 : ℝ))
    famV (fun (_ : ℕ) => (0 : ℝ)) β 0 hB0 M
  have hden : (∑ g : ((Fin 4 → ZMod M) → ZMod M),
      Real.exp (-(β * famV M g))) ≠ 0 := by
    intro h0
    rw [h0, div_zero] at h1
    exact zero_ne_one h1
  have hnn : 0 ≤ ∑ g : ((Fin 4 → ZMod M) → ZMod M),
      Real.exp (-(β * famV M g)) :=
    Finset.sum_nonneg (fun _ _ => le_of_lt (Real.exp_pos _))
  exact lt_of_le_of_ne hnn hden.symm

/-! ### 2. The centered box -/

theorem r392_box_centered
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (famH : (M : ℕ) → (ι → (((Fin 4 → ZMod M) → ZMod M) → ℝ)))
    (famV : (M : ℕ) → (((Fin 4 → ZMod M) → ZMod M) → ℝ))
    (famC : (M : ℕ) → ι → ℝ)
    (β : ℝ) (Bb : ι → ℝ)
    (hB : ∀ (M : ℕ) [NeZero M],
      ∀ (i : ι), ∀ g : ((Fin 4 → ZMod M) → ZMod M),
        |famH M i g - famC M i| ≤ Bb i)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, ∀ (M : ℕ) [NeZero M],
    1 - ε ≤ (∑ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
        (fun g : ((Fin 4 → ZMod M) → ZMod M) =>
          ∀ i : ι, |famH M i g - famC M i| ≤ R),
        Real.exp (-(β * famV M g)))
      / ∑ g : ((Fin 4 → ZMod M) → ZMod M),
        Real.exp (-(β * famV M g)) := by
  obtain ⟨Bhat, hBhat⟩ := r391_finite_cap Bb
  refine ⟨Bhat, fun M _ => ?_⟩
  have hden : (∑ g : ((Fin 4 → ZMod M) → ZMod M),
      Real.exp (-(β * famV M g))) ≠ 0 :=
    ne_of_gt (r392_normalizer_pos famV β M)
  have hF : (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
      (fun g : ((Fin 4 → ZMod M) → ZMod M) =>
        ∀ i : ι, |famH M i g - famC M i| ≤ Bhat)
      = Finset.univ := by
    ext g
    constructor
    · intro _
      exact Finset.mem_univ g
    · intro _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ g, fun i => ?_⟩
      exact (hB M i g).trans (hBhat i)
  rw [hF, div_self hden]
  linarith

/-! ### 3. The uncentered box -/

theorem r392_box_all_mass
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (famH : (M : ℕ) → (ι → (((Fin 4 → ZMod M) → ZMod M) → ℝ)))
    (famV : (M : ℕ) → (((Fin 4 → ZMod M) → ZMod M) → ℝ))
    (famC : (M : ℕ) → ι → ℝ)
    (β : ℝ) (Bb Cc : ι → ℝ)
    (hB : ∀ (M : ℕ) [NeZero M],
      ∀ (i : ι), ∀ g : ((Fin 4 → ZMod M) → ZMod M),
        |famH M i g - famC M i| ≤ Bb i)
    (hC : ∀ (M : ℕ) [NeZero M],
      ∀ (i : ι), |famC M i| ≤ Cc i)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, ∀ (M : ℕ) [NeZero M],
    1 - ε ≤ (∑ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
        (fun g : ((Fin 4 → ZMod M) → ZMod M) =>
          ∀ i : ι, |famH M i g| ≤ R),
        Real.exp (-(β * famV M g)))
      / ∑ g : ((Fin 4 → ZMod M) → ZMod M),
        Real.exp (-(β * famV M g)) := by
  obtain ⟨Bhat, hBhat⟩ := r391_finite_cap Bb
  obtain ⟨Chat, hChat⟩ := r391_finite_cap Cc
  refine ⟨Bhat + Chat, fun M _ => ?_⟩
  have hden : (∑ g : ((Fin 4 → ZMod M) → ZMod M),
      Real.exp (-(β * famV M g))) ≠ 0 :=
    ne_of_gt (r392_normalizer_pos famV β M)
  have hAB : ∀ (i : ι), ∀ g : ((Fin 4 → ZMod M) → ZMod M),
      |famH M i g| ≤ Bhat + Chat := by
    intro i g
    have h1 : famH M i g - famC M i + famC M i = famH M i g := by ring
    calc |famH M i g|
        = |famH M i g - famC M i + famC M i| := by rw [h1]
      _ ≤ |famH M i g - famC M i| + |famC M i| := abs_add_le _ _
      _ ≤ Bb i + Cc i := add_le_add (hB M i g) (hC M i)
      _ ≤ Bhat + Chat := add_le_add (hBhat i) (hChat i)
  have hF : (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
      (fun g : ((Fin 4 → ZMod M) → ZMod M) =>
        ∀ i : ι, |famH M i g| ≤ Bhat + Chat)
      = Finset.univ := by
    ext g
    constructor
    · intro _
      exact Finset.mem_univ g
    · intro _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ g, fun i => hAB i g⟩
  rw [hF, div_self hden]
  linarith

end GaugeCylinderBox
end
