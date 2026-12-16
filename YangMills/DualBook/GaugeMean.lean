/-
  R369 — THE MEAN COUPLING BOOK
  (THE THIRTY-EIGHTH INFINITE-VOLUME STONE).

  1. SUM RECTANGLE (§1): `r369_sum_rectangle`.
  2. MEAN COUPLING (§2): `r369_mean_coupling`.
  3. CENTERED CLASS-MEAN SUM (§3): `r369_centered_means_sum`.
  4. BETWEEN FLOOR (§4): `r369_between_floor`.
  5. COUPLED MEAN WITNESS (§5): `r369_coupled_mean_witness`.

  Baseline: badc770 (R368 GaugeCoupling green, 183/183, 0 warnings,
  6/6 notary clean). Target: 184/184.
-/

import YangMills.DualBook.GaugeCoupling

noncomputable section
open scoped Classical
namespace GaugeMean
open NonabelianWilson TimeReflection WilsonChannel OSAssembly MixedPlane VolumeUniform
open CylinderConsistency CylinderZMod CylinderFraction CylinderPushforward CylinderState
open CylinderFamily CylinderWeight CylinderFlow CylinderSemigroup PlaquetteFlow PlaquetteAction
open PlaquetteStabilizer ConnectivityCut GaugeQuotient GaugeMeasure GaugeProb GaugeLaplace
open GaugeGibbs GaugeFree GaugeUniform GaugeWhole GaugeConditional GaugeKernel GaugeFluctuation
open GaugeVariance GaugeChebyshev GaugeTightness GaugeCardinality GaugeNear GaugeCertainty
open GaugeWitness GaugePair GaugeFamily GaugeFiber GaugeCoupling

/-! ### 0. Private supports: widths are positive -/

private theorem r369_M_pos {M : ℕ} [NeZero M] :
    (0 : ℝ) < (M : ℝ) :=
  Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))

private theorem r369_cardQ_pos {M : ℕ} [NeZero M] :
    (0 : ℝ) < (Fintype.card (r346_classes M) : ℝ) :=
  Nat.cast_pos.mpr
    (Fintype.card_pos_iff.mpr ⟨Quotient.mk (r346_setoid M) (fun _ => 1)⟩)

/-! ### 1. Sum rectangle -/

theorem r369_sum_rectangle {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) :
    ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g
      = (M : ℝ) * ∑ q : r346_classes M, r354_conditional H q := by
  have hM : (0 : ℝ) < (M : ℝ) := r369_M_pos (M := M)
  have hSH : ∀ q : r346_classes M,
      (M : ℝ) * r354_conditional H q
      = ∑ g ∈ r354_fiber q, H g := by
    intro q
    simp only [r354_conditional]
    rw [one_div, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hM), one_mul]
  have h1 := r368_fiber_partition H
  have h2 : ∑ q : r346_classes M, ∑ g ∈ r354_fiber q, H g
      = ∑ q : r346_classes M,
          (M : ℝ) * r354_conditional H q :=
    Finset.sum_congr rfl (fun q _ => (hSH q).symm)
  rw [← h1, h2, Finset.mul_sum]

/-! ### 2. Mean coupling -/

theorem r369_mean_coupling {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) :
    (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
      * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g
      = (1 / (Fintype.card (r346_classes M) : ℝ))
        * ∑ q : r346_classes M, r354_conditional H q := by
  have hM : (0 : ℝ) < (M : ℝ) := r369_M_pos (M := M)
  have hQ : (0 : ℝ) < (Fintype.card (r346_classes M) : ℝ) :=
    r369_cardQ_pos (M := M)
  have hMne : (M : ℝ) ≠ 0 := ne_of_gt hM
  have hQne : (Fintype.card (r346_classes M) : ℝ) ≠ 0 :=
    ne_of_gt hQ
  have hC : (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ)
      = (Fintype.card (r346_classes M) : ℝ) * (M : ℝ) := by
    have h := r346_quotient_card (M := M)
    rw [← h, Nat.cast_mul]
  rw [r369_sum_rectangle H, hC]
  field_simp

/-! ### 3. Centered class-mean sum -/

theorem r369_centered_means_sum {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) :
    ∑ q : r346_classes M,
      (r354_conditional H q
        - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g)
      = 0 := by
  have hQ : (0 : ℝ) < (Fintype.card (r346_classes M) : ℝ) :=
    r369_cardQ_pos (M := M)
  have hQne : (Fintype.card (r346_classes M) : ℝ) ≠ 0 :=
    ne_of_gt hQ
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, r369_mean_coupling H, one_div, ← mul_assoc,
    mul_inv_cancel₀ hQne, one_mul, sub_self]

/-! ### 4. Between floor -/

theorem r369_between_floor {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (c : ℝ) :
    (M : ℝ) * ∑ q : r346_classes M,
        (r354_conditional H q - c) ^ 2
      ≤ ∑ g : ((Fin 4 → ZMod M) → ZMod M), (H g - c) ^ 2 := by
  have hnn : (0 : ℝ) ≤ ∑ q : r346_classes M,
      ∑ g ∈ r354_fiber q, (H g - r354_conditional H q) ^ 2 :=
    Finset.sum_nonneg (fun q _ =>
      Finset.sum_nonneg (fun g _ => sq_nonneg _))
  rw [r368_two_level_centered H c]
  linarith

/-! ### 5. Coupled mean witness -/

theorem r369_coupled_mean_witness {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (c δ : ℝ)
    (hδ : 0 < δ)
    (hT : ∑ g : ((Fin 4 → ZMod M) → ZMod M), (H g - c) ^ 2
      < (M : ℝ) * δ ^ 2)
    (q : r346_classes M) :
    |r354_conditional H q - c| < δ := by
  have hM : (0 : ℝ) < (M : ℝ) := r369_M_pos (M := M)
  have hsing : (r354_conditional H q - c) ^ 2
      ≤ ∑ q' : r346_classes M, (r354_conditional H q' - c) ^ 2 :=
    Finset.single_le_sum
      (f := fun q' => (r354_conditional H q' - c) ^ 2)
      (fun q' _ => sq_nonneg _)
      (Finset.mem_univ q)
  have hbt := r369_between_floor H c
  have hscale : (M : ℝ) * (r354_conditional H q - c) ^ 2
      ≤ (M : ℝ) * ∑ q' : r346_classes M,
          (r354_conditional H q' - c) ^ 2 :=
    mul_le_mul_of_nonneg_left hsing (le_of_lt hM)
  have hfin : (M : ℝ) * (r354_conditional H q - c) ^ 2
      < (M : ℝ) * δ ^ 2 := by
    linarith
  have hsq : (r354_conditional H q - c) ^ 2 < δ ^ 2 :=
    lt_of_mul_lt_mul_left hfin (le_of_lt hM)
  by_contra hnc
  have hle : δ ≤ |r354_conditional H q - c| := le_of_not_gt hnc
  have hge : δ ^ 2 ≤ (r354_conditional H q - c) ^ 2 := by
    calc δ ^ 2 = δ * δ := (pow_two δ)
      _ ≤ |r354_conditional H q - c|
          * |r354_conditional H q - c| :=
        mul_le_mul hle hle (le_of_lt hδ) (abs_nonneg _)
      _ = (r354_conditional H q - c) ^ 2 := by
        rw [abs_mul_abs_self, pow_two]
  exact absurd hsq (not_lt.2 hge)

end GaugeMean
end
