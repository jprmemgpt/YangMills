/-
  R391 — THE CYLINDER CAP STONE
  (THE SIXTIETH INFINITE-VOLUME STONE; 206TH MODULE).

  1. FINITE CAP (§1): `r391_finite_cap`.
  2. UNCONDITIONAL JOINT TIGHTNESS (§2): `r391_joint_tight_finite`.
  3. UNCONDITIONAL UNCENTERED TIGHTNESS (§3): `r391_joint_law_tight`.

  Baseline: 319a289 (R390 GaugeCylinderTight green, 205/205, 0 warnings,
  4/4 notary clean). Target: 206/206.
-/

import YangMills.DualBook.GaugeCylinderTight

noncomputable section
open scoped Classical
namespace GaugeCylinderCap
open GaugeCylinderTight

/-! ### 1. The finite cap -/

theorem r391_finite_cap {ι : Type*} [Fintype ι] [Nonempty ι]
    (Bb : ι → ℝ) :
    ∃ Bhat : ℝ, ∀ i : ι, Bb i ≤ Bhat := by
  refine ⟨Finset.univ.sup' Finset.univ_nonempty Bb, fun i => ?_⟩
  exact Finset.le_sup' Bb (Finset.mem_univ i)

/-! ### 2. The unconditional joint tightness -/

theorem r391_joint_tight_finite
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
    (∑ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
        (fun g : ((Fin 4 → ZMod M) → ZMod M) =>
          ∃ i : ι, R ≤ |famH M i g - famC M i|),
        Real.exp (-(β * famV M g)))
      / ∑ g : ((Fin 4 → ZMod M) → ZMod M),
        Real.exp (-(β * famV M g))
    ≤ ε := by
  obtain ⟨Bhat, hBhat⟩ := r391_finite_cap Bb
  convert r390_joint_tight famH famV famC β Bb Bhat hB hBhat ε hε

/-! ### 3. The unconditional uncentered tightness -/

theorem r391_joint_law_tight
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
    (∑ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
        (fun g : ((Fin 4 → ZMod M) → ZMod M) =>
          ∃ i : ι, R ≤ |famH M i g|),
        Real.exp (-(β * famV M g)))
      / ∑ g : ((Fin 4 → ZMod M) → ZMod M),
        Real.exp (-(β * famV M g))
    ≤ ε := by
  obtain ⟨Bhat, hBhat⟩ := r391_finite_cap Bb
  obtain ⟨Chat, hChat⟩ := r391_finite_cap Cc
  refine ⟨Bhat + Chat + 1, fun M _ => ?_⟩
  have hAB : ∀ (i : ι), ∀ g : ((Fin 4 → ZMod M) → ZMod M),
      |famH M i g| ≤ Bb i + Cc i := by
    intro i g
    have h1 : famH M i g - famC M i + famC M i = famH M i g := by ring
    calc |famH M i g|
        = |famH M i g - famC M i + famC M i| := by rw [h1]
      _ ≤ |famH M i g - famC M i| + |famC M i| := abs_add_le _ _
      _ ≤ Bb i + Cc i := add_le_add (hB M i g) (hC M i)
  have hE : (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
      (fun g : ((Fin 4 → ZMod M) → ZMod M) =>
        ∃ i : ι, Bhat + Chat + 1 ≤ |famH M i g|)
      = ∅ := by
    refine Finset.filter_eq_empty_iff.mpr (fun g _ hg => ?_)
    obtain ⟨i, hgi⟩ := hg
    have h1 := hAB i g
    have h2 := add_le_add (hBhat i) (hChat i)
    have hlt : Bhat + Chat < Bhat + Chat + 1 := by linarith
    exact (not_le.mpr hlt) (hgi.trans (h1.trans h2))
  rw [hE, Finset.sum_empty, zero_div]
  exact hε.le

end GaugeCylinderCap
end
