/-
  R383 — THE FALLOFF TAILS
  (THE FIFTY-SECOND INFINITE-VOLUME STONE).

  1. MARKOV TAIL (§1): `r383_markov_tail`.
  2. HEARTH TAIL (§2): `r383_hearth_tail`.
  3. ZERO-VARIANCE COLLAPSE (§3): `r383_zero_variance_collapse`.
  4. UNIT-WEIGHT REDUCTION (§4): `r383_unit_weight_reduction`.

  Baseline: b9ea807 (R382 GaugeWeightedArgmin green, 197/197, 0 warnings,
  4/4 notary clean). Target: 198/198.
-/

import YangMills.DualBook.GaugeWeightedArgmin

noncomputable section
open scoped Classical
namespace GaugeWeightedTail

/-! ### 1. The universal tail -/

theorem r383_markov_tail {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ)
    (w : ((Fin 4 → ZMod M) → ZMod M) → ℝ)
    (hw : ∀ g : ((Fin 4 → ZMod M) → ZMod M), 0 ≤ w g)
    (c : ℝ) (t : ℝ) (ht : 0 ≤ t) :
    t ^ 2 * ∑ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
        (fun g : ((Fin 4 → ZMod M) → ZMod M) =>
          t ≤ |H g - c|), w g
    ≤ ∑ g : ((Fin 4 → ZMod M) → ZMod M), w g * (H g - c) ^ 2 := by
  have hcompl : (0 : ℝ)
      ≤ ∑ g ∈ ((Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
          (fun g : ((Fin 4 → ZMod M) → ZMod M) =>
            t ≤ |H g - c|))ᶜ, w g * (H g - c) ^ 2 :=
    Finset.sum_nonneg (fun g _ => mul_nonneg (hw g) (sq_nonneg _))
  have hsplit : ∑ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
        (fun g : ((Fin 4 → ZMod M) → ZMod M) =>
          t ≤ |H g - c|), w g * (H g - c) ^ 2
      + ∑ g ∈ ((Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
          (fun g : ((Fin 4 → ZMod M) → ZMod M) =>
            t ≤ |H g - c|))ᶜ, w g * (H g - c) ^ 2
      = ∑ g : ((Fin 4 → ZMod M) → ZMod M), w g * (H g - c) ^ 2 :=
    Finset.sum_add_sum_compl _ _
  have hpull : t ^ 2 * ∑ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
        (fun g : ((Fin 4 → ZMod M) → ZMod M) =>
          t ≤ |H g - c|), w g
      = ∑ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
          (fun g : ((Fin 4 → ZMod M) → ZMod M) =>
            t ≤ |H g - c|), w g * t ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun g _ => mul_comm _ _)
  have hper : ∀ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
      (fun g : ((Fin 4 → ZMod M) → ZMod M) =>
        t ≤ |H g - c|),
      w g * t ^ 2 ≤ w g * (H g - c) ^ 2 := by
    intro g hg
    have hq := (Finset.mem_filter.mp hg).2
    have hsq : t ^ 2 ≤ (H g - c) ^ 2 := by
      have habs : t ^ 2 ≤ |H g - c| ^ 2 := by nlinarith
      rwa [sq_abs] at habs
    exact mul_le_mul_of_nonneg_left hsq (hw g)
  have htail : t ^ 2 * ∑ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
        (fun g : ((Fin 4 → ZMod M) → ZMod M) =>
          t ≤ |H g - c|), w g
      ≤ ∑ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
          (fun g : ((Fin 4 → ZMod M) → ZMod M) =>
            t ≤ |H g - c|), w g * (H g - c) ^ 2 := by
    rw [hpull]
    exact Finset.sum_le_sum hper
  linarith [htail, hcompl, hsplit]

/-! ### 2. The falloff at the argmin -/

theorem r383_hearth_tail {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ)
    (w : ((Fin 4 → ZMod M) → ZMod M) → ℝ)
    (hw : ∀ g : ((Fin 4 → ZMod M) → ZMod M), 0 ≤ w g)
    (_hW : 0 < ∑ g : ((Fin 4 → ZMod M) → ZMod M), w g)
    (t : ℝ) (ht : 0 < t) :
    ∑ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
        (fun g : ((Fin 4 → ZMod M) → ZMod M) =>
          t ≤ |H g - (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g * H g)
            / (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g)|), w g
    ≤ (∑ g : ((Fin 4 → ZMod M) → ZMod M),
        w g * (H g - (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g * H g)
          / (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g)) ^ 2) / t ^ 2 := by
  have h1 := r383_markov_tail (M := M) H w hw
    ((∑ g : ((Fin 4 → ZMod M) → ZMod M), w g * H g)
      / (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g)) t ht.le
  have h2t : (0 : ℝ) < t ^ 2 := sq_pos_iff.mpr (ne_of_gt ht)
  have hkey : (∑ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
        (fun g : ((Fin 4 → ZMod M) → ZMod M) =>
          t ≤ |H g - (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g * H g)
            / (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g)|), w g) * t ^ 2
      ≤ ∑ g : ((Fin 4 → ZMod M) → ZMod M),
          w g * (H g - (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g * H g)
            / (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g)) ^ 2 := by
    rw [mul_comm]
    exact h1
  exact (le_div_iff₀ h2t).mpr hkey

/-! ### 3. The collapse -/

theorem r383_zero_variance_collapse {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ)
    (w : ((Fin 4 → ZMod M) → ZMod M) → ℝ)
    (hw : ∀ g : ((Fin 4 → ZMod M) → ZMod M), 0 ≤ w g)
    (_hW : 0 < ∑ g : ((Fin 4 → ZMod M) → ZMod M), w g)
    (hV : ∑ g : ((Fin 4 → ZMod M) → ZMod M),
        w g * (H g - (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g * H g)
          / (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g)) ^ 2 = 0)
    (t : ℝ) (ht : 0 < t) :
    ∑ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
        (fun g : ((Fin 4 → ZMod M) → ZMod M) =>
          t ≤ |H g - (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g * H g)
            / (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g)|), w g = 0 := by
  have h1 := r383_markov_tail (M := M) H w hw
    ((∑ g : ((Fin 4 → ZMod M) → ZMod M), w g * H g)
      / (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g)) t ht.le
  have hTnn : (0 : ℝ) ≤ ∑ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
      (fun g : ((Fin 4 → ZMod M) → ZMod M) =>
        t ≤ |H g - (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g * H g)
            / (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g)|), w g :=
    Finset.sum_nonneg (fun g _ => hw g)
  have h0 : t ^ 2 * ∑ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
      (fun g : ((Fin 4 → ZMod M) → ZMod M) =>
        t ≤ |H g - (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g * H g)
            / (∑ g : ((Fin 4 → ZMod M) → ZMod M), w g)|), w g = 0 :=
    le_antisymm (by linarith [h1, hV]) (mul_nonneg (sq_nonneg t) hTnn)
  rcases mul_eq_zero.mp h0 with hz | hz
  · exact absurd (sq_eq_zero_iff.mp hz) (ne_of_gt ht)
  · exact hz

/-! ### 4. The ancestor reduction -/

theorem r383_unit_weight_reduction {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (t : ℝ) (ht : 0 ≤ t) :
    t ^ 2 * (((Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
        (fun g : ((Fin 4 → ZMod M) → ZMod M) =>
          t ≤ |H g - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
            * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g'|)).card : ℝ)
    ≤ ∑ g : ((Fin 4 → ZMod M) → ZMod M),
        (H g - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g') ^ 2 := by
  have hw : ∀ g : ((Fin 4 → ZMod M) → ZMod M), (0 : ℝ) ≤ (1 : ℝ) :=
    fun _ => zero_le_one
  have h := r383_markov_tail (M := M) H (fun _ => (1 : ℝ)) hw
    ((1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
      * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g') t ht
  simp only [one_mul] at h
  have hcard : ∑ g ∈ (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
      (fun g : ((Fin 4 → ZMod M) → ZMod M) =>
        t ≤ |H g - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g'|), (1 : ℝ)
      = (((Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)).filter
          (fun g : ((Fin 4 → ZMod M) → ZMod M) =>
            t ≤ |H g - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
              * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g'|)).card : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [← hcard]
  exact h

end GaugeWeightedTail
end
