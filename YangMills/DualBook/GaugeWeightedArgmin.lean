/-
  R382 — THE WEIGHTED ARGMIN
  (THE FIFTY-FIRST INFINITE-VOLUME STONE).

  1. WEIGHTED MEAN MINIMIZES (§1): `r382_weighted_mean_minimizes`.
  2. WEIGHTED ARGMIN UNIQUE (§2): `r382_weighted_argmin_unique`.
  3. WEIGHTED STRICT DESCENT (§3): `r382_weighted_strict_descent`.
  4. UNIT WEIGHT REDUCTION (§4): `r382_unit_weight_reduction`.

  Baseline: e0f9b97 (R381 GaugeArgmin green, 196/196, 0 warnings,
  4/4 notary clean). Target: 197/197.
-/

import YangMills.DualBook.GaugeArgmin

noncomputable section
open scoped Classical
namespace GaugeWeightedArgmin

/-! ### 0. Private supports -/

private theorem r382_gauge_card_pos {M : ℕ} [NeZero M] :
    (0 : ℝ) < (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ) :=
  Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨fun _ => 1⟩)

private theorem r382_weighted_hearth_centered {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ)
    (w : ((Fin 4 → ZMod M) → ZMod M) → ℝ)
    (hw : 0 < ∑ g : ((Fin 4 → ZMod M) → ZMod M), w g) :
    ∑ g : ((Fin 4 → ZMod M) → ZMod M),
      w g * (H g - (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g * H g)
        / (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g)) = 0 := by
  have hsplit : ∑ g : ((Fin 4 → ZMod M) → ZMod M),
      w g * (H g - (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g * H g)
        / (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g))
      = ∑ g : ((Fin 4 → ZMod M) → ZMod M),
        (w g * H g - w g * ((∑ g : ((Fin 4 → ZMod M) → ZMod M), w g * H g)
          / (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g))) :=
    Finset.sum_congr rfl (fun g _ => by ring)
  have hW : (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g) ≠ 0 := ne_of_gt hw
  rw [hsplit, Finset.sum_sub_distrib, ← Finset.sum_mul]
  field_simp [hW]
  ring

private theorem r382_weighted_offcenter_book {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ)
    (w : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (c : ℝ) :
    ∑ g : ((Fin 4 → ZMod M) → ZMod M), w g * (H g - c)
      = (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g * H g)
        - (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g) * c := by
  have hsplit : ∑ g : ((Fin 4 → ZMod M) → ZMod M), w g * (H g - c)
      = ∑ g : ((Fin 4 → ZMod M) → ZMod M), (w g * H g - w g * c) :=
    Finset.sum_congr rfl (fun g _ => by ring)
  rw [hsplit, Finset.sum_sub_distrib, ← Finset.sum_mul]

private theorem r382_weighted_axis {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ)
    (w : ((Fin 4 → ZMod M) → ZMod M) → ℝ)
    (hw : 0 < ∑ g : ((Fin 4 → ZMod M) → ZMod M), w g) (c : ℝ) :
    ∑ g : ((Fin 4 → ZMod M) → ZMod M), w g * (H g - c)^2
      = (∑ g : ((Fin 4 → ZMod M) → ZMod M),
          w g * (H g - (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g * H g)
            / (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g))^2)
      + (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g)
        * ((∑ g : ((Fin 4 → ZMod M) → ZMod M), w g * H g)
          / (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g) - c)^2 := by
  have h1 : (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g * (H g - c)^2)
      - (∑ g : ((Fin 4 → ZMod M) → ZMod M),
          w g * (H g - (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g * H g)
            / (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g))^2)
      = ∑ g : ((Fin 4 → ZMod M) → ZMod M),
        (w g * (H g - c)^2 - w g * (H g
          - (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g * H g)
            / (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g))^2) :=
    (Finset.sum_sub_distrib _ _).symm
  have h2 : ∑ g : ((Fin 4 → ZMod M) → ZMod M),
        (w g * (H g - c)^2 - w g * (H g
          - (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g * H g)
            / (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g))^2)
      = ∑ g : ((Fin 4 → ZMod M) → ZMod M),
        (((∑ g : ((Fin 4 → ZMod M) → ZMod M), w g * H g)
            / (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g) - c)
          * (w g * (2 * H g - c - (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g * H g)
            / (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g)))) :=
    Finset.sum_congr rfl (fun g _ => by ring)
  have h3 : ((∑ g : ((Fin 4 → ZMod M) → ZMod M), w g * H g)
        / (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g) - c)
      * ∑ g : ((Fin 4 → ZMod M) → ZMod M),
        (w g * (2 * H g - c - (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g * H g)
          / (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g)))
      = ∑ g : ((Fin 4 → ZMod M) → ZMod M),
        (((∑ g : ((Fin 4 → ZMod M) → ZMod M), w g * H g)
            / (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g) - c)
          * (w g * (2 * H g - c - (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g * H g)
            / (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g)))) := by
    rw [Finset.mul_sum]
  have h4 : ∑ g : ((Fin 4 → ZMod M) → ZMod M),
        (w g * (2 * H g - c - (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g * H g)
          / (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g)))
      = (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g)
        * ((∑ g : ((Fin 4 → ZMod M) → ZMod M), w g * H g)
          / (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g) - c) := by
    have h4p : ∑ g : ((Fin 4 → ZMod M) → ZMod M),
        (w g * (2 * H g - c - (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g * H g)
          / (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g)))
        = ∑ g : ((Fin 4 → ZMod M) → ZMod M),
        (w g * (H g - c) + w g * (H g
          - (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g * H g)
            / (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g))) :=
      Finset.sum_congr rfl (fun g _ => by ring)
    have h4q : ∑ g : ((Fin 4 → ZMod M) → ZMod M),
        (w g * (H g - c) + w g * (H g
          - (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g * H g)
            / (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g)))
      = (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g * (H g - c))
        + (∑ g : ((Fin 4 → ZMod M) → ZMod M),
            w g * (H g - (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g * H g)
              / (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g))) :=
      by rw [Finset.sum_add_distrib]
    have h4r := r382_weighted_offcenter_book (M := M) H w c
    have h4s := r382_weighted_hearth_centered (M := M) H w hw
    rw [h4p, h4q, h4r, h4s, add_zero]
    have hW : (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g) ≠ 0 := ne_of_gt hw
    field_simp [hW]
  have hD : (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g * (H g - c)^2)
      - (∑ g : ((Fin 4 → ZMod M) → ZMod M),
          w g * (H g - (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g * H g)
            / (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g))^2)
      = (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g)
        * ((∑ g : ((Fin 4 → ZMod M) → ZMod M), w g * H g)
          / (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g) - c)^2 := by
    rw [h1, h2, ← h3, h4]
    ring
  linarith [hD]

/-! ### 1. Weighted argmin law -/

theorem r382_weighted_mean_minimizes {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ)
    (w : ((Fin 4 → ZMod M) → ZMod M) → ℝ)
    (hw : 0 < ∑ g : ((Fin 4 → ZMod M) → ZMod M), w g) (c : ℝ) :
    (∑ g : ((Fin 4 → ZMod M) → ZMod M),
        w g * (H g - (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g * H g)
          / (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g))^2)
    ≤ (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g * (H g - c)^2) := by
  have hD := r382_weighted_axis (M := M) H w hw c
  have hnn : (0 : ℝ)
      ≤ (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g)
        * ((∑ g : ((Fin 4 → ZMod M) → ZMod M), w g * H g)
          / (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g) - c)^2 :=
    mul_nonneg (le_of_lt hw) (sq_nonneg _)
  linarith [hD, hnn]

/-! ### 2. Weighted argmin uniqueness -/

theorem r382_weighted_argmin_unique {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ)
    (w : ((Fin 4 → ZMod M) → ZMod M) → ℝ)
    (hw : 0 < ∑ g : ((Fin 4 → ZMod M) → ZMod M), w g) (c : ℝ)
    (heq : (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g * (H g - c)^2)
      = (∑ g : ((Fin 4 → ZMod M) → ZMod M),
          w g * (H g - (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g * H g)
            / (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g))^2)) :
    c = (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g * H g)
      / (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g) := by
  have hD := r382_weighted_axis (M := M) H w hw c
  have hW : (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g)
      * ((∑ g : ((Fin 4 → ZMod M) → ZMod M), w g * H g)
        / (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g) - c)^2 = 0 := by
    linarith [hD, heq]
  rcases mul_eq_zero.mp hW with h0 | h0
  · exact absurd h0 (ne_of_gt hw)
  · exact (sub_eq_zero.mp (sq_eq_zero_iff.mp h0)).symm

/-! ### 3. Weighted strict descent -/

theorem r382_weighted_strict_descent {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ)
    (w : ((Fin 4 → ZMod M) → ZMod M) → ℝ)
    (hw : 0 < ∑ g : ((Fin 4 → ZMod M) → ZMod M), w g) (c : ℝ)
    (hc : c ≠ (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g * H g)
      / (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g)) :
    (∑ g : ((Fin 4 → ZMod M) → ZMod M),
        w g * (H g - (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g * H g)
          / (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g))^2)
    < (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g * (H g - c)^2) := by
  exact lt_of_le_of_ne (r382_weighted_mean_minimizes (M := M) H w hw c)
    (fun heq => hc (r382_weighted_argmin_unique (M := M) H w hw c heq.symm))

/-! ### 4. Ancestor reduction -/

theorem r382_unit_weight_reduction {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (c : ℝ) :
    (∑ g : ((Fin 4 → ZMod M) → ZMod M),
        (H g - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g')^2)
    ≤ (∑ g : ((Fin 4 → ZMod M) → ZMod M), (H g - c)^2) := by
  have hw : (0 : ℝ) < ∑ g : ((Fin 4 → ZMod M) → ZMod M), (1 : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact r382_gauge_card_pos (M := M)
  have hmean : (∑ g : ((Fin 4 → ZMod M) → ZMod M), H g)
      / (∑ g : ((Fin 4 → ZMod M) → ZMod M), (1 : ℝ))
      = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
        * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    ring
  have h := r382_weighted_mean_minimizes (M := M) H (fun _ => (1 : ℝ)) hw c
  simp only [one_mul] at h
  rw [hmean] at h
  exact h

end GaugeWeightedArgmin
end
