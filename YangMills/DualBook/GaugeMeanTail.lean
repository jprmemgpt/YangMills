/-
  R370 — THE MEAN TAIL BOOK
  (THE THIRTY-NINTH INFINITE-VOLUME STONE).

  1. TAIL SUM (§1): `r370_tail_sum`.
  2. MEAN TAIL (§2): `r370_mean_tail`.
  3. FILTER TAIL (§3): `r370_filter_tail`.
  4. TAIL COUNT WITNESS (§4): `r370_tail_count_witness`.
  5. DEVIATING SET EMPTY (§5): `r370_deviating_set_empty`.

  Baseline: cbc9d38 (R369 GaugeMean green, 184/184, 0 warnings,
  5/5 notary clean). Target: 185/185.
-/

import YangMills.DualBook.GaugeMean

noncomputable section
open scoped Classical
namespace GaugeMeanTail
open NonabelianWilson TimeReflection WilsonChannel OSAssembly MixedPlane VolumeUniform
open CylinderConsistency CylinderZMod CylinderFraction CylinderPushforward CylinderState
open CylinderFamily CylinderWeight CylinderFlow CylinderSemigroup PlaquetteFlow PlaquetteAction
open PlaquetteStabilizer ConnectivityCut GaugeQuotient GaugeMeasure GaugeProb GaugeLaplace
open GaugeGibbs GaugeFree GaugeUniform GaugeWhole GaugeConditional GaugeKernel GaugeFluctuation
open GaugeVariance GaugeChebyshev GaugeTightness GaugeCardinality GaugeNear GaugeCertainty
open GaugeWitness GaugePair GaugeFamily GaugeFiber GaugeCoupling GaugeMean

/-! ### 0. Private supports -/

private theorem r370_M_pos {M : ℕ} [NeZero M] :
    (0 : ℝ) < (M : ℝ) :=
  Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))

private theorem r370_abs_floor {ε x : ℝ} (hε : 0 < ε)
    (hx : ε ≤ |x|) :
    ε ^ 2 ≤ x ^ 2 :=
  calc ε ^ 2 = ε * ε := (pow_two ε)
    _ ≤ |x| * |x| := mul_le_mul hx hx (le_of_lt hε) (abs_nonneg x)
    _ = x ^ 2 := by rw [abs_mul_abs_self, pow_two]

/-! ### 1. Tail sum -/

theorem r370_tail_sum {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (c ε : ℝ)
    (hε : 0 < ε)
    (S : Finset (r346_classes M))
    (hS : ∀ q ∈ S, ε ≤ |r354_conditional H q - c|) :
    (S.card : ℝ) * ε ^ 2
      ≤ ∑ q ∈ S, (r354_conditional H q - c) ^ 2 := by
  have h1 : ∑ q ∈ S, ε ^ 2
      ≤ ∑ q ∈ S, (r354_conditional H q - c) ^ 2 :=
    Finset.sum_le_sum
      (fun q hq => r370_abs_floor hε (hS q hq))
  rw [Finset.sum_const, nsmul_eq_mul] at h1
  exact h1

/-! ### 2. Mean tail -/

theorem r370_mean_tail {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (c ε : ℝ)
    (hε : 0 < ε)
    (S : Finset (r346_classes M))
    (hS : ∀ q ∈ S, ε ≤ |r354_conditional H q - c|) :
    (S.card : ℝ) * ((M : ℝ) * ε ^ 2)
      ≤ ∑ g : ((Fin 4 → ZMod M) → ZMod M), (H g - c) ^ 2 := by
  have hM : (0 : ℝ) < (M : ℝ) := r370_M_pos (M := M)
  have h1 := r370_tail_sum H c ε hε S hS
  have hsub : ∑ q ∈ S, (r354_conditional H q - c) ^ 2
      ≤ ∑ q : r346_classes M, (r354_conditional H q - c) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ S) (fun q _ _ => sq_nonneg _)
  have h2 : (M : ℝ) * ((S.card : ℝ) * ε ^ 2)
      ≤ (M : ℝ) * ∑ q : r346_classes M,
          (r354_conditional H q - c) ^ 2 :=
    mul_le_mul_of_nonneg_left (le_trans h1 hsub) (le_of_lt hM)
  have h3 := r369_between_floor H c
  calc (S.card : ℝ) * ((M : ℝ) * ε ^ 2)
      = (M : ℝ) * ((S.card : ℝ) * ε ^ 2) := by ring
    _ ≤ (M : ℝ) * ∑ q : r346_classes M,
        (r354_conditional H q - c) ^ 2 := h2
    _ ≤ ∑ g : ((Fin 4 → ZMod M) → ZMod M), (H g - c) ^ 2 := h3

/-! ### 3. Filter tail -/

theorem r370_filter_tail {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (c ε : ℝ)
    (hε : 0 < ε) :
    (Finset.filter
        (fun q => ε ≤ |r354_conditional H q - c|)
        (Finset.univ : Finset (r346_classes M))).card
      * ((M : ℝ) * ε ^ 2)
      ≤ ∑ g : ((Fin 4 → ZMod M) → ZMod M), (H g - c) ^ 2 := by
  exact r370_mean_tail H c ε hε
    (Finset.filter
        (fun q => ε ≤ |r354_conditional H q - c|)
        (Finset.univ : Finset (r346_classes M)))
    (fun q hq => (Finset.mem_filter.mp hq).2)

/-! ### 4. Tail count witness -/

theorem r370_tail_count_witness {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (c ε : ℝ)
    (hε : 0 < ε) (k : ℕ)
    (hb : ∑ g : ((Fin 4 → ZMod M) → ZMod M), (H g - c) ^ 2
      < (k : ℝ) * ((M : ℝ) * ε ^ 2))
    (S : Finset (r346_classes M))
    (hS : ∀ q ∈ S, ε ≤ |r354_conditional H q - c|) :
    S.card < k := by
  have hM : (0 : ℝ) < (M : ℝ) := r370_M_pos (M := M)
  have hW : (0 : ℝ) ≤ (M : ℝ) * ε ^ 2 :=
    mul_nonneg (le_of_lt hM) (sq_nonneg ε)
  by_contra hnc
  have hle : k ≤ S.card := Nat.le_of_not_lt hnc
  have hk : (k : ℝ) ≤ (S.card : ℝ) := Nat.cast_le.mpr hle
  have hscale : (k : ℝ) * ((M : ℝ) * ε ^ 2)
      ≤ (S.card : ℝ) * ((M : ℝ) * ε ^ 2) :=
    mul_le_mul_of_nonneg_right hk hW
  have htail := r370_mean_tail H c ε hε S hS
  exact absurd
    (lt_of_le_of_lt (le_trans hscale htail) hb)
    (lt_irrefl _)

/-! ### 5. Deviating set empty -/

theorem r370_deviating_set_empty {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (c δ : ℝ)
    (hδ : 0 < δ)
    (hT : ∑ g : ((Fin 4 → ZMod M) → ZMod M), (H g - c) ^ 2
      < (M : ℝ) * δ ^ 2) :
    (Finset.filter
        (fun q => δ ≤ |r354_conditional H q - c|)
        (Finset.univ : Finset (r346_classes M))).card
      = 0 := by
  have hb : ∑ g : ((Fin 4 → ZMod M) → ZMod M), (H g - c) ^ 2
      < ((1 : ℕ) : ℝ) * ((M : ℝ) * δ ^ 2) := by
    simpa using hT
  exact Nat.lt_one_iff.mp
    (r370_tail_count_witness H c δ hδ 1 hb
      (Finset.filter
          (fun q => δ ≤ |r354_conditional H q - c|)
          (Finset.univ : Finset (r346_classes M)))
      (fun q hq => (Finset.mem_filter.mp hq).2))

end GaugeMeanTail
end
