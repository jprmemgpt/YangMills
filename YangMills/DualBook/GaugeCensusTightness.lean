/-
  R377 — THE CENSUS TIGHTNESS BOOK
  (THE FORTY-SIXTH INFINITE-VOLUME STONE).

  1. CENSUS TIGHT (§1): `r377_census_tight`.
  2. QUIET EMPTY (§2): `r377_quiet_empty`.
  3. BOUND ATTAINED (§3): `r377_bound_attained`.

  Baseline: ff65978 (R376 GaugeDeviationCensus green, 191/191, 0 warnings,
  4/4 notary clean). Target: 192/192.
-/

import YangMills.DualBook.GaugeDeviationCensus

noncomputable section
open scoped Classical
namespace GaugeCensusTightness
open NonabelianWilson TimeReflection WilsonChannel OSAssembly MixedPlane VolumeUniform
open CylinderConsistency CylinderZMod CylinderFraction CylinderPushforward CylinderState
open CylinderFamily CylinderWeight CylinderFlow CylinderSemigroup PlaquetteFlow PlaquetteAction
open PlaquetteStabilizer ConnectivityCut GaugeQuotient GaugeMeasure GaugeProb GaugeLaplace
open GaugeGibbs GaugeFree GaugeUniform GaugeWhole GaugeConditional GaugeKernel GaugeFluctuation
open GaugeVariance GaugeChebyshev GaugeTightness GaugeCardinality GaugeNear GaugeCertainty
open GaugeWitness GaugePair GaugeFamily GaugeFiber GaugeCoupling GaugeMean GaugeMeanTail
open GaugeCompensation GaugeCompSquares GaugeShortRiser GaugeFilteredRiser GaugeCountBound
open GaugeDeviationCensus

/-! ### 0. Private supports -/

private theorem r377_M_pos {M : ℕ} [NeZero M] :
    (0 : ℝ) < (M : ℝ) :=
  Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))

private theorem r377_cardQ_pos {M : ℕ} [NeZero M] :
    (0 : ℝ) < (Fintype.card (r346_classes M) : ℝ) :=
  Nat.cast_pos.mpr
    (Fintype.card_pos_iff.mpr ⟨Quotient.mk (r346_setoid M) (fun _ => 1)⟩)

private theorem r377_cond_mul {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (q : r346_classes M) :
    (M : ℝ) * r354_conditional H q
      = ∑ g ∈ r354_fiber q, H g := by
  have hM : (0 : ℝ) < (M : ℝ) := r377_M_pos (M := M)
  simp only [r354_conditional]
  rw [one_div, mul_inv_cancel_left₀ (ne_of_gt hM)]

private theorem r377_witness_book {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (ε : ℝ)
    (hsplit : ∀ q : r346_classes M,
      (∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' + ε)
      ∨ (∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - ε)) :
    ∑ g : ((Fin 4 → ZMod M) → ZMod M),
      (H g - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
        * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g') ^ 2
    = (M : ℝ) * (Fintype.card (r346_classes M) : ℝ) * ε ^ 2 := by
  have h1 : ∑ g : ((Fin 4 → ZMod M) → ZMod M),
      (H g - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
        * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g') ^ 2
      = ∑ q : r346_classes M, ∑ g ∈ r354_fiber q,
          (H g - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
            * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g') ^ 2 :=
    (r368_fiber_partition (fun g => (H g - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
      * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g') ^ 2)).symm
  have h2 : ∀ q : r346_classes M,
      ∑ g ∈ r354_fiber q,
        (H g - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g') ^ 2
      = (M : ℝ) * ε ^ 2 := by
    intro q
    rcases hsplit q with hc | hc
    · have hc' : ∑ g ∈ r354_fiber q,
          (H g - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
            * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g') ^ 2
          = ∑ g ∈ r354_fiber q, ε ^ 2 :=
        Finset.sum_congr rfl (fun g hg => by rw [hc g hg]; ring)
      rw [hc', Finset.sum_const, r354_fiber_card q, nsmul_eq_mul]
    · have hc' : ∑ g ∈ r354_fiber q,
          (H g - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
            * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g') ^ 2
          = ∑ g ∈ r354_fiber q, ε ^ 2 :=
        Finset.sum_congr rfl (fun g hg => by rw [hc g hg]; ring)
      rw [hc', Finset.sum_const, r354_fiber_card q, nsmul_eq_mul]
  have h3 : ∑ q : r346_classes M, ∑ g ∈ r354_fiber q,
      (H g - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
        * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g') ^ 2
      = ∑ q : r346_classes M, (M : ℝ) * ε ^ 2 :=
    Finset.sum_congr rfl (fun q _ => h2 q)
  rw [h1, h3, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

private theorem r377_conditional_off {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (ε : ℝ)
    (hsplit : ∀ q : r346_classes M,
      (∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' + ε)
      ∨ (∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - ε))
    (q : r346_classes M) :
    r354_conditional H q
        - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g'
      = ε
      ∨ r354_conditional H q
        - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g'
        = -ε := by
  have hM : (0 : ℝ) < (M : ℝ) := r377_M_pos (M := M)
  have hmul := r377_cond_mul H q
  rcases hsplit q with hc | hc
  · have hc' : ∑ g ∈ r354_fiber q, H g
        = ∑ g ∈ r354_fiber q, ((1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
            * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' + ε) :=
      Finset.sum_congr rfl (fun g hg => hc g hg)
    rw [hc', Finset.sum_const, r354_fiber_card q, nsmul_eq_mul] at hmul
    have hq : r354_conditional H q
        = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' + ε :=
      mul_left_cancel₀ (ne_of_gt hM) hmul
    left
    rw [hq]
    ring
  · have hc' : ∑ g ∈ r354_fiber q, H g
        = ∑ g ∈ r354_fiber q, ((1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
            * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - ε) :=
      Finset.sum_congr rfl (fun g hg => hc g hg)
    rw [hc', Finset.sum_const, r354_fiber_card q, nsmul_eq_mul] at hmul
    have hq : r354_conditional H q
        = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - ε :=
      mul_left_cancel₀ (ne_of_gt hM) hmul
    right
    rw [hq]
    ring

/-! ### 1. Census tight -/

theorem r377_census_tight {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hsplit : ∀ q : r346_classes M,
      (∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' + ε)
      ∨ (∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - ε)) :
    ((Finset.filter (fun q => ε ≤ |r354_conditional H q
        - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g|)
      (Finset.univ : Finset (r346_classes M))).card : ℝ)
      = 2 * (Fintype.card (r346_classes M) : ℝ)
        * (∑ g : ((Fin 4 → ZMod M) → ZMod M),
          (H g - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
            * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g') ^ 2)
        / ((∑ g : ((Fin 4 → ZMod M) → ZMod M),
          (H g - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
            * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g') ^ 2)
          + (M : ℝ) * (Fintype.card (r346_classes M) : ℝ) * ε ^ 2) := by
  have hM : (0 : ℝ) < (M : ℝ) := r377_M_pos (M := M)
  have hQ : (0 : ℝ) < (Fintype.card (r346_classes M) : ℝ) :=
    r377_cardQ_pos (M := M)
  have hbook := r377_witness_book H ε hsplit
  have hoff := r377_conditional_off H ε hsplit
  have hsub : (Finset.univ : Finset (r346_classes M))
      ⊆ (Finset.filter (fun q => ε ≤ |r354_conditional H q
        - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g|)
      (Finset.univ : Finset (r346_classes M))) := by
    intro q _
    rcases hoff q with h | h
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ q, by
        rw [h, abs_of_pos hε]⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ q, by
        rw [h, abs_neg, abs_of_pos hε]⟩
  have hfilter : (Finset.filter (fun q => ε ≤ |r354_conditional H q
        - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g|)
      (Finset.univ : Finset (r346_classes M))) = Finset.univ :=
    Finset.Subset.antisymm (Finset.subset_univ _) hsub
  have hX : (0 : ℝ) < (M : ℝ) * (Fintype.card (r346_classes M) : ℝ) * ε ^ 2 :=
    mul_pos (mul_pos hM hQ) (pow_pos hε 2)
  have hne : ((M : ℝ) * (Fintype.card (r346_classes M) : ℝ) * ε ^ 2)
      + (M : ℝ) * (Fintype.card (r346_classes M) : ℝ) * ε ^ 2 ≠ 0 :=
    ne_of_gt (by linarith)
  have hfin : (Fintype.card (r346_classes M) : ℝ)
      = 2 * (Fintype.card (r346_classes M) : ℝ)
      * ((M : ℝ) * (Fintype.card (r346_classes M) : ℝ) * ε ^ 2)
      / (((M : ℝ) * (Fintype.card (r346_classes M) : ℝ) * ε ^ 2)
        + (M : ℝ) * (Fintype.card (r346_classes M) : ℝ) * ε ^ 2) := by
    field_simp [hne]
    ring
  rw [hfilter, Finset.card_univ, hbook]
  exact hfin

/-! ### 2. Quiet empty -/

theorem r377_quiet_empty {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hsplit : ∀ q : r346_classes M,
      (∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' + ε)
      ∨ (∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - ε)) :
    (Finset.filter (fun q => |r354_conditional H q
        - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g| < ε)
      (Finset.univ : Finset (r346_classes M))) = ∅ := by
  have hoff := r377_conditional_off H ε hsplit
  refine Finset.filter_eq_empty_iff.mpr (fun q _ hq' => ?_)
  rcases hoff q with h | h
  · rw [h, abs_of_pos hε] at hq'
    exact lt_irrefl ε hq'
  · rw [h, abs_neg, abs_of_pos hε] at hq'
    exact lt_irrefl ε hq'

/-! ### 3. Bound attained -/

theorem r377_bound_attained {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hsplit : ∀ q : r346_classes M,
      (∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' + ε)
      ∨ (∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - ε))
    (B : ℝ)
    (hB : ∑ g : ((Fin 4 → ZMod M) → ZMod M),
          (H g - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
            * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g') ^ 2 = B) :
    ((Finset.filter (fun q => ε ≤ |r354_conditional H q
        - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g|)
      (Finset.univ : Finset (r346_classes M))).card : ℝ)
      = 2 * (Fintype.card (r346_classes M) : ℝ) * B
        / (B + (M : ℝ) * (Fintype.card (r346_classes M) : ℝ) * ε ^ 2) := by
  rw [← hB]
  exact r377_census_tight H ε hε hsplit

end GaugeCensusTightness
end
