/-
  R376 — THE DEVIATION CENSUS BOOK
  (THE FORTY-FIFTH INFINITE-VOLUME STONE).

  1. FALLER COUNT BOUND (§1): `r376_faller_count_bound`.
  2. FALLER COUNT SOLVED (§2): `r376_faller_count_solved`.
  3. DEVIATION CENSUS (§3): `r376_deviation_census`.
  4. QUIET GUARANTEE (§4): `r376_quiet_guarantee`.

  Baseline: afcab92 (R375 GaugeCountBound green, 190/190, 0 warnings,
  4/4 notary clean). Target: 191/191.
-/

import YangMills.DualBook.GaugeCountBound

noncomputable section
open scoped Classical
namespace GaugeDeviationCensus
open NonabelianWilson TimeReflection WilsonChannel OSAssembly MixedPlane VolumeUniform
open CylinderConsistency CylinderZMod CylinderFraction CylinderPushforward CylinderState
open CylinderFamily CylinderWeight CylinderFlow CylinderSemigroup PlaquetteFlow PlaquetteAction
open PlaquetteStabilizer ConnectivityCut GaugeQuotient GaugeMeasure GaugeProb GaugeLaplace
open GaugeGibbs GaugeFree GaugeUniform GaugeWhole GaugeConditional GaugeKernel GaugeFluctuation
open GaugeVariance GaugeChebyshev GaugeTightness GaugeCardinality GaugeNear GaugeCertainty
open GaugeWitness GaugePair GaugeFamily GaugeFiber GaugeCoupling GaugeMean GaugeMeanTail
open GaugeCompensation GaugeCompSquares GaugeShortRiser GaugeFilteredRiser GaugeCountBound

/-! ### 0. Private supports: the mirror laws -/

private theorem r376_conditional_neg {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (q : r346_classes M) :
    r354_conditional (fun g => -H g) q = -(r354_conditional H q) := by
  simp only [r354_conditional, Finset.sum_neg_distrib, mul_neg]

private theorem r376_hearth_neg {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) :
    (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
      * ∑ g : ((Fin 4 → ZMod M) → ZMod M), -H g
      = -((1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
        * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g) := by
  rw [Finset.sum_neg_distrib, mul_neg]

private theorem r376_book_neg {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) :
    ∑ g : ((Fin 4 → ZMod M) → ZMod M),
      (-H g - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
        * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), -H g') ^ 2
    = ∑ g : ((Fin 4 → ZMod M) → ZMod M),
      (H g - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
        * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g') ^ 2 := by
  refine Finset.sum_congr rfl (fun g _ => ?_)
  rw [r376_hearth_neg H]
  ring

private theorem r376_faller_filter {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (ε : ℝ) :
    Finset.filter (fun q => ε ≤ r354_conditional (fun g => -H g) q
        - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), -H g)
      (Finset.univ : Finset (r346_classes M))
    = Finset.filter (fun q => ε ≤ (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g
        - r354_conditional H q)
      (Finset.univ : Finset (r346_classes M)) := by
  ext q
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [r376_conditional_neg, r376_hearth_neg H]
  constructor <;> intro h <;> linarith

/-! ### 1. Faller count bound -/

theorem r376_faller_count_bound {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (ε : ℝ) (hε : 0 < ε) :
    (M : ℝ) * (Fintype.card (r346_classes M) : ℝ)
      * ((Finset.filter (fun q => ε ≤ (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g
          - r354_conditional H q)
        (Finset.univ : Finset (r346_classes M))).card : ℝ) * ε ^ 2
    ≤ (((Finset.filter (fun q => ε ≤ (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g
          - r354_conditional H q)
        (Finset.univ : Finset (r346_classes M)))ᶜ).card : ℝ)
      * ∑ g : ((Fin 4 → ZMod M) → ZMod M),
        (H g - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g') ^ 2 := by
  rw [← r376_faller_filter H ε, ← r376_book_neg H]
  exact r375_filtered_count_bound (fun g => -H g) ε hε

/-! ### 2. Faller count bound solved -/

theorem r376_faller_count_solved {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (ε : ℝ) (hε : 0 < ε)
    (B : ℝ)
    (hB : ∑ g : ((Fin 4 → ZMod M) → ZMod M),
          (H g - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
            * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g') ^ 2 ≤ B) :
    ((Finset.filter (fun q => ε ≤ (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
        * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g
        - r354_conditional H q)
      (Finset.univ : Finset (r346_classes M))).card : ℝ)
      ≤ (Fintype.card (r346_classes M) : ℝ) * B
        / (B + (M : ℝ) * (Fintype.card (r346_classes M) : ℝ) * ε ^ 2) := by
  rw [← r376_faller_filter H ε]
  have hB' := hB
  rw [← r376_book_neg H] at hB'
  exact r375_filtered_count_solved (fun g => -H g) ε hε B hB'

/-! ### 3. Deviation census -/

theorem r376_deviation_census {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (ε : ℝ) (hε : 0 < ε)
    (B : ℝ)
    (hB : ∑ g : ((Fin 4 → ZMod M) → ZMod M),
          (H g - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
            * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g') ^ 2 ≤ B) :
    ((Finset.filter (fun q => ε ≤ |r354_conditional H q
        - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g|)
      (Finset.univ : Finset (r346_classes M))).card : ℝ)
      ≤ 2 * (Fintype.card (r346_classes M) : ℝ) * B
        / (B + (M : ℝ) * (Fintype.card (r346_classes M) : ℝ) * ε ^ 2) := by
  have hriser := r375_filtered_count_solved H ε hε B hB
  have hfaller := r376_faller_count_solved H ε hε B hB
  have hsub : (Finset.filter (fun q => ε ≤ |r354_conditional H q
        - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g|)
      (Finset.univ : Finset (r346_classes M)))
      ⊆ (Finset.filter (fun q => ε ≤ r354_conditional H q
          - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
            * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g)
        (Finset.univ : Finset (r346_classes M)))
        ∪ (Finset.filter (fun q => ε ≤ (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
            * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g
          - r354_conditional H q)
        (Finset.univ : Finset (r346_classes M))) := by
    intro q hq
    have hq' := (Finset.mem_filter.mp hq).2
    rcases le_or_gt ε (r354_conditional H q
        - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g) with hcase | hcase
    · exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hcase⟩)
    · have hfall : ε ≤ (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g
          - r354_conditional H q := by
        by_contra h2
        have h2' := lt_of_not_ge h2
        have h1 : -ε < r354_conditional H q
            - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
              * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g := by linarith
        exact absurd (abs_lt.mpr ⟨h1, hcase⟩) (not_lt.mpr hq')
      exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hfall⟩)
  have hcard : (Finset.filter (fun q => ε ≤ |r354_conditional H q
        - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g|)
      (Finset.univ : Finset (r346_classes M))).card
      ≤ (Finset.filter (fun q => ε ≤ r354_conditional H q
          - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
            * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g)
        (Finset.univ : Finset (r346_classes M))).card
        + (Finset.filter (fun q => ε ≤ (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
            * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g
          - r354_conditional H q)
        (Finset.univ : Finset (r346_classes M))).card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hcast : ((Finset.filter (fun q => ε ≤ |r354_conditional H q
        - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g|)
      (Finset.univ : Finset (r346_classes M))).card : ℝ)
      ≤ ((Finset.filter (fun q => ε ≤ r354_conditional H q
          - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
            * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g)
        (Finset.univ : Finset (r346_classes M))).card : ℝ)
        + ((Finset.filter (fun q => ε ≤ (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
            * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g
          - r354_conditional H q)
        (Finset.univ : Finset (r346_classes M))).card : ℝ) := by
    exact_mod_cast hcard
  have htwo : (Fintype.card (r346_classes M) : ℝ) * B
        / (B + (M : ℝ) * (Fintype.card (r346_classes M) : ℝ) * ε ^ 2)
      + (Fintype.card (r346_classes M) : ℝ) * B
        / (B + (M : ℝ) * (Fintype.card (r346_classes M) : ℝ) * ε ^ 2)
      = 2 * (Fintype.card (r346_classes M) : ℝ) * B
        / (B + (M : ℝ) * (Fintype.card (r346_classes M) : ℝ) * ε ^ 2) := by
    ring
  linarith

/-! ### 4. Quiet guarantee -/

theorem r376_quiet_guarantee {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (ε : ℝ) (hε : 0 < ε)
    (B : ℝ)
    (hB : ∑ g : ((Fin 4 → ZMod M) → ZMod M),
          (H g - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
            * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g') ^ 2 ≤ B) :
    (Fintype.card (r346_classes M) : ℝ)
      - 2 * (Fintype.card (r346_classes M) : ℝ) * B
        / (B + (M : ℝ) * (Fintype.card (r346_classes M) : ℝ) * ε ^ 2)
      ≤ (((Finset.filter (fun q => ε ≤ |r354_conditional H q
          - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
            * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g|)
        (Finset.univ : Finset (r346_classes M)))ᶜ).card : ℝ) := by
  have hcensus := r376_deviation_census H ε hε B hB
  have hcast : ((Finset.filter (fun q => ε ≤ |r354_conditional H q
        - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g|)
      (Finset.univ : Finset (r346_classes M))).card : ℝ)
      + (((Finset.filter (fun q => ε ≤ |r354_conditional H q
          - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
            * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g|)
        (Finset.univ : Finset (r346_classes M)))ᶜ).card : ℝ)
      = (Fintype.card (r346_classes M) : ℝ) := by
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ]
      using Finset.sum_add_sum_compl
        (Finset.filter (fun q => ε ≤ |r354_conditional H q
            - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
              * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g|)
          (Finset.univ : Finset (r346_classes M)))
        (fun _ => (1 : ℝ))
  linarith

end GaugeDeviationCensus
end
