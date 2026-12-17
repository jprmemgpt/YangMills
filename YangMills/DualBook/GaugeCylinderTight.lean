/-
  R390 — THE CYLINDER-WINDOW TIGHTNESS STONE
  (THE FIFTY-NINTH INFINITE-VOLUME STONE; 205TH MODULE).

  1. JOINT WITHIN ONE (§1): `r390_joint_within_one`.
  2. JOINT ABSOLUTE ZERO (§2): `r390_joint_absolute_zero`.
  3. JOINT TIGHT (§3): `r390_joint_tight`.
  4. JOINT LAW ZERO (§4): `r390_joint_law_zero`.

  Baseline: b877354 (R389 GaugeUniformTight green, 204/204, 0 warnings,
  4/4 notary clean). Target: 205/205.
-/

import YangMills.DualBook.GaugeUniformTight

noncomputable section
open scoped Classical
namespace GaugeCylinderTight
open GaugeUniformTight

/-! ### 1. The joint within-one -/

theorem r390_joint_within_one
    {ι : Type*}
    (famH : (M : ℕ) → (ι → (((Fin 4 → ZMod M) → ZMod M) → ℝ)))
    (famV : (M : ℕ) → (((Fin 4 → ZMod M) → ZMod M) → ℝ))
    (famC : (M : ℕ) → ι → ℝ)
    (β : ℝ) (Bb : ι → ℝ)
    (hB : ∀ (M : ℕ) [NeZero M],
      ∀ (i : ι), ∀ g : ((Fin 4 → ZMod M) → ZMod M),
        |famH M i g - famC M i| ≤ Bb i) :
    ∀ (M : ℕ) [NeZero M],
    (∑ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
        (fun g : ((Fin 4 → ZMod M) → ZMod M) =>
          ∀ i : ι, |famH M i g - famC M i| ≤ Bb i),
        Real.exp (-(β * famV M g)))
      / ∑ g : ((Fin 4 → ZMod M) → ZMod M),
        Real.exp (-(β * famV M g))
    = 1 := by
  intro M _
  have hF : (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
      (fun g : ((Fin 4 → ZMod M) → ZMod M) =>
        ∀ i : ι, |famH M i g - famC M i| ≤ Bb i)
      = Finset.univ := by
    ext g
    constructor
    · intro _
      exact Finset.mem_univ g
    · intro _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ g, fun i => hB M i g⟩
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
  rw [hF]
  exact div_self hden

/-! ### 2. The joint absolute zero -/

theorem r390_joint_absolute_zero
    {ι : Type*}
    (famH : (M : ℕ) → (ι → (((Fin 4 → ZMod M) → ZMod M) → ℝ)))
    (famV : (M : ℕ) → (((Fin 4 → ZMod M) → ZMod M) → ℝ))
    (famC : (M : ℕ) → ι → ℝ)
    (β : ℝ) (t Bb : ι → ℝ)
    (hB : ∀ (M : ℕ) [NeZero M],
      ∀ (i : ι), ∀ g : ((Fin 4 → ZMod M) → ZMod M),
        |famH M i g - famC M i| ≤ Bb i)
    (hBt : ∀ i : ι, Bb i < t i) :
    ∀ (M : ℕ) [NeZero M],
    (∑ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
        (fun g : ((Fin 4 → ZMod M) → ZMod M) =>
          ∃ i : ι, t i ≤ |famH M i g - famC M i|),
        Real.exp (-(β * famV M g)))
      / ∑ g : ((Fin 4 → ZMod M) → ZMod M),
        Real.exp (-(β * famV M g))
    = 0 := by
  intro M _
  have hE : (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
      (fun g : ((Fin 4 → ZMod M) → ZMod M) =>
        ∃ i : ι, t i ≤ |famH M i g - famC M i|)
      = ∅ := by
    refine Finset.filter_eq_empty_iff.mpr (fun g _ hg => ?_)
    obtain ⟨i, hgi⟩ := hg
    exact not_le.mpr (hBt i) (hgi.trans (hB M i g))
  rw [hE, Finset.sum_empty, zero_div]

/-! ### 3. The joint tightness (the ε-form) -/

theorem r390_joint_tight
    {ι : Type*}
    (famH : (M : ℕ) → (ι → (((Fin 4 → ZMod M) → ZMod M) → ℝ)))
    (famV : (M : ℕ) → (((Fin 4 → ZMod M) → ZMod M) → ℝ))
    (famC : (M : ℕ) → ι → ℝ)
    (β : ℝ) (Bb : ι → ℝ) (Bhat : ℝ)
    (hB : ∀ (M : ℕ) [NeZero M],
      ∀ (i : ι), ∀ g : ((Fin 4 → ZMod M) → ZMod M),
        |famH M i g - famC M i| ≤ Bb i)
    (hBhat : ∀ i : ι, Bb i ≤ Bhat)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, ∀ (M : ℕ) [NeZero M],
    (∑ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
        (fun g : ((Fin 4 → ZMod M) → ZMod M) =>
          ∃ i : ι, R ≤ |famH M i g - famC M i|),
        Real.exp (-(β * famV M g)))
      / ∑ g : ((Fin 4 → ZMod M) → ZMod M),
        Real.exp (-(β * famV M g))
    ≤ ε := by
  refine ⟨Bhat + 1, fun M _ => ?_⟩
  have hE : (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
      (fun g : ((Fin 4 → ZMod M) → ZMod M) =>
        ∃ i : ι, Bhat + 1 ≤ |famH M i g - famC M i|)
      = ∅ := by
    refine Finset.filter_eq_empty_iff.mpr (fun g _ hg => ?_)
    obtain ⟨i, hgi⟩ := hg
    have h1 := hB M i g
    have h2 := hBhat i
    have hlt : Bhat < Bhat + 1 := by linarith
    exact (not_le.mpr hlt) (hgi.trans (h1.trans h2))
  rw [hE, Finset.sum_empty, zero_div]
  exact hε.le

/-! ### 4. The joint law zero (the cylinder's own uncentered law) -/

theorem r390_joint_law_zero
    {ι : Type*}
    (famH : (M : ℕ) → (ι → (((Fin 4 → ZMod M) → ZMod M) → ℝ)))
    (famV : (M : ℕ) → (((Fin 4 → ZMod M) → ZMod M) → ℝ))
    (famC : (M : ℕ) → ι → ℝ)
    (β : ℝ) (t Bb Cc : ι → ℝ)
    (hB : ∀ (M : ℕ) [NeZero M],
      ∀ (i : ι), ∀ g : ((Fin 4 → ZMod M) → ZMod M),
        |famH M i g - famC M i| ≤ Bb i)
    (hC : ∀ (M : ℕ) [NeZero M],
      ∀ (i : ι), |famC M i| ≤ Cc i)
    (hBt : ∀ i : ι, Bb i + Cc i < t i) :
    ∀ (M : ℕ) [NeZero M],
    (∑ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
        (fun g : ((Fin 4 → ZMod M) → ZMod M) =>
          ∃ i : ι, t i ≤ |famH M i g|),
        Real.exp (-(β * famV M g)))
      / ∑ g : ((Fin 4 → ZMod M) → ZMod M),
        Real.exp (-(β * famV M g))
    = 0 := by
  intro M _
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
        ∃ i : ι, t i ≤ |famH M i g|)
      = ∅ := by
    refine Finset.filter_eq_empty_iff.mpr (fun g _ hg => ?_)
    obtain ⟨i, hgi⟩ := hg
    exact not_le.mpr (hBt i) (hgi.trans (hAB i g))
  rw [hE, Finset.sum_empty, zero_div]

end GaugeCylinderTight
end
