/-
  R375 — THE COUNT BOUND BOOK
  (THE FORTY-FOURTH INFINITE-VOLUME STONE).

  1. CLAIMED COUNT BOUND (§1): `r375_claimed_count_bound`.
  2. COUNT BOUND SOLVED (§2): `r375_count_bound_solved`.
  3. FILTERED COUNT BOUND (§3): `r375_filtered_count_bound`.
  4. FILTERED COUNT SOLVED (§4): `r375_filtered_count_solved`.

  Baseline: e11044c (R374 GaugeFilteredRiser green, 189/189, 0 warnings,
  4/4 notary clean). Target: 190/190.
-/

import YangMills.DualBook.GaugeFilteredRiser

noncomputable section
open scoped Classical
namespace GaugeCountBound
open NonabelianWilson TimeReflection WilsonChannel OSAssembly MixedPlane VolumeUniform
open CylinderConsistency CylinderZMod CylinderFraction CylinderPushforward CylinderState
open CylinderFamily CylinderWeight CylinderFlow CylinderSemigroup PlaquetteFlow PlaquetteAction
open PlaquetteStabilizer ConnectivityCut GaugeQuotient GaugeMeasure GaugeProb GaugeLaplace
open GaugeGibbs GaugeFree GaugeUniform GaugeWhole GaugeConditional GaugeKernel GaugeFluctuation
open GaugeVariance GaugeChebyshev GaugeTightness GaugeCardinality GaugeNear GaugeCertainty
open GaugeWitness GaugePair GaugeFamily GaugeFiber GaugeCoupling GaugeMean GaugeMeanTail
open GaugeCompensation GaugeCompSquares GaugeShortRiser GaugeFilteredRiser

/-! ### 0. Private supports -/

private theorem r375_cardQ_pos {M : ℕ} [NeZero M] :
    (0 : ℝ) < (Fintype.card (r346_classes M) : ℝ) :=
  Nat.cast_pos.mpr
    (Fintype.card_pos_iff.mpr ⟨Quotient.mk (r346_setoid M) (fun _ => 1)⟩)

/-! ### 1. Claimed count bound -/

theorem r375_claimed_count_bound {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (ε : ℝ) (hε : 0 < ε)
    (S : Finset (r346_classes M))
    (hT : Sᶜ.Nonempty)
    (hS : ∀ q ∈ S, ε ≤ r354_conditional H q
        - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g) :
    (M : ℝ) * (Fintype.card (r346_classes M) : ℝ) * (S.card : ℝ) * ε ^ 2
      ≤ (Sᶜ.card : ℝ)
        * ∑ g : ((Fin 4 → ZMod M) → ZMod M),
          (H g - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
            * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g') ^ 2 := by
  have hslice := r372_squares_slice H ε hε S hT hS
  have hunion : (S.card : ℝ) + (Sᶜ.card : ℝ)
      = (Fintype.card (r346_classes M) : ℝ) := by
    have h := Finset.sum_add_sum_compl S (fun _ => (1 : ℝ))
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] using h
  have hkey : (M : ℝ) * (Fintype.card (r346_classes M) : ℝ)
      * (S.card : ℝ) * ε ^ 2
      = (Sᶜ.card : ℝ) * ((M : ℝ) * ((S.card : ℝ) * ε ^ 2))
        + (M : ℝ) * ((S.card : ℝ) * ε) ^ 2 := by
    rw [← hunion]; ring
  rw [hkey]
  exact hslice

/-! ### 2. Count bound solved -/

theorem r375_count_bound_solved {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (ε : ℝ) (hε : 0 < ε)
    (S : Finset (r346_classes M))
    (hT : Sᶜ.Nonempty)
    (hS : ∀ q ∈ S, ε ≤ r354_conditional H q
        - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g)
    (B : ℝ)
    (hB : ∑ g : ((Fin 4 → ZMod M) → ZMod M),
          (H g - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
            * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g') ^ 2 ≤ B) :
    (S.card : ℝ)
      ≤ (Fintype.card (r346_classes M) : ℝ) * B
        / (B + (M : ℝ) * (Fintype.card (r346_classes M) : ℝ) * ε ^ 2) := by
  have hcb := r375_claimed_count_bound H ε hε S hT hS
  have hn' : (0 : ℝ) ≤ (Sᶜ.card : ℝ) := Nat.cast_nonneg _
  have hstep1 : (M : ℝ) * (Fintype.card (r346_classes M) : ℝ)
      * (S.card : ℝ) * ε ^ 2 ≤ (Sᶜ.card : ℝ) * B := by
    calc (M : ℝ) * (Fintype.card (r346_classes M) : ℝ)
        * (S.card : ℝ) * ε ^ 2
        ≤ (Sᶜ.card : ℝ)
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M),
            (H g - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
              * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g') ^ 2 := hcb
      _ ≤ (Sᶜ.card : ℝ) * B := mul_le_mul_of_nonneg_left hB hn'
  have hunion : (S.card : ℝ) + (Sᶜ.card : ℝ)
      = (Fintype.card (r346_classes M) : ℝ) := by
    have h := Finset.sum_add_sum_compl S (fun _ => (1 : ℝ))
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] using h
  have hstep2 : (S.card : ℝ)
      * ((M : ℝ) * (Fintype.card (r346_classes M) : ℝ) * ε ^ 2)
      + (S.card : ℝ) * B
      ≤ (Fintype.card (r346_classes M) : ℝ) * B := by
    have hexp : (Sᶜ.card : ℝ) * B
        = ((S.card : ℝ) + (Sᶜ.card : ℝ)) * B - (S.card : ℝ) * B := by
      ring
    rw [hunion] at hexp
    have hgoalexp : (S.card : ℝ)
        * ((M : ℝ) * (Fintype.card (r346_classes M) : ℝ) * ε ^ 2)
        = (M : ℝ) * (Fintype.card (r346_classes M) : ℝ)
          * (S.card : ℝ) * ε ^ 2 := by
      ring
    rw [hgoalexp]
    linarith [hstep1, hexp]
  have hM : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
  have hQ : (0 : ℝ) < (Fintype.card (r346_classes M) : ℝ) :=
    r375_cardQ_pos (M := M)
  have hε2 : (0 : ℝ) < ε ^ 2 := by positivity
  have hflat0 : (0 : ℝ)
      ≤ ∑ g : ((Fin 4 → ZMod M) → ZMod M),
        (H g - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g') ^ 2 :=
    Finset.sum_nonneg (fun g _ => sq_nonneg _)
  have hB0 : (0 : ℝ) ≤ B := le_trans hflat0 hB
  have hprod : (0 : ℝ)
      < (M : ℝ) * (Fintype.card (r346_classes M) : ℝ) * ε ^ 2 :=
    mul_pos (mul_pos hM hQ) hε2
  have hpos : (0 : ℝ)
      < B + (M : ℝ) * (Fintype.card (r346_classes M) : ℝ) * ε ^ 2 :=
    by linarith
  have hfinal : (S.card : ℝ)
      * (B + (M : ℝ) * (Fintype.card (r346_classes M) : ℝ) * ε ^ 2)
      ≤ (Fintype.card (r346_classes M) : ℝ) * B := by
    have halign : (S.card : ℝ)
        * (B + (M : ℝ) * (Fintype.card (r346_classes M) : ℝ) * ε ^ 2)
        = (S.card : ℝ)
            * ((M : ℝ) * (Fintype.card (r346_classes M) : ℝ) * ε ^ 2)
          + (S.card : ℝ) * B := by
      ring
    rw [halign]
    linarith [hstep2]
  exact (le_div_iff₀ hpos).mpr hfinal

/-! ### 3. Filtered count bound -/

theorem r375_filtered_count_bound {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (ε : ℝ) (hε : 0 < ε) :
    (M : ℝ) * (Fintype.card (r346_classes M) : ℝ)
      * ((Finset.filter (fun q => ε ≤ r354_conditional H q
        - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g)
        (Finset.univ : Finset (r346_classes M))).card : ℝ) * ε ^ 2
    ≤ (((Finset.filter (fun q => ε ≤ r354_conditional H q
        - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g)
        (Finset.univ : Finset (r346_classes M)))ᶜ).card : ℝ)
      * ∑ g : ((Fin 4 → ZMod M) → ZMod M),
        (H g - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g') ^ 2 := by
  have hT := r374_riser_complement_nonempty H ε hε
  exact r375_claimed_count_bound H ε hε _ hT
    (fun q hq => (Finset.mem_filter.mp hq).2)

/-! ### 4. Filtered count bound solved -/

theorem r375_filtered_count_solved {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (ε : ℝ) (hε : 0 < ε)
    (B : ℝ)
    (hB : ∑ g : ((Fin 4 → ZMod M) → ZMod M),
          (H g - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
            * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g') ^ 2 ≤ B) :
    ((Finset.filter (fun q => ε ≤ r354_conditional H q
        - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g)
        (Finset.univ : Finset (r346_classes M))).card : ℝ)
      ≤ (Fintype.card (r346_classes M) : ℝ) * B
        / (B + (M : ℝ) * (Fintype.card (r346_classes M) : ℝ) * ε ^ 2) := by
  have hT := r374_riser_complement_nonempty H ε hε
  exact r375_count_bound_solved H ε hε _ hT
    (fun q hq => (Finset.mem_filter.mp hq).2) B hB

end GaugeCountBound
end
