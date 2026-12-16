/-
  R374 — THE FILTERED RISER BOOK
  (THE FORTY-THIRD INFINITE-VOLUME STONE).

  1. RISER COMPLEMENT NONEMPTY (§1): `r374_riser_complement_nonempty`.
  2. FILTERED RISER PRICE (§2): `r374_filtered_riser_price`.
  3. FILTERED RISER SLICE (§3): `r374_filtered_riser_slice`.
  4. SHORT FILTER MEETS CLAIM (§4): `r374_short_filter_meets_claim`.

  Baseline: 08dc64d (R373 GaugeShortRiser green, 188/188, 0 warnings,
  2/2 notary clean). Target: 189/189.
-/

import YangMills.DualBook.GaugeShortRiser

noncomputable section
open scoped Classical
namespace GaugeFilteredRiser
open NonabelianWilson TimeReflection WilsonChannel OSAssembly MixedPlane VolumeUniform
open CylinderConsistency CylinderZMod CylinderFraction CylinderPushforward CylinderState
open CylinderFamily CylinderWeight CylinderFlow CylinderSemigroup PlaquetteFlow PlaquetteAction
open PlaquetteStabilizer ConnectivityCut GaugeQuotient GaugeMeasure GaugeProb GaugeLaplace
open GaugeGibbs GaugeFree GaugeUniform GaugeWhole GaugeConditional GaugeKernel GaugeFluctuation
open GaugeVariance GaugeChebyshev GaugeTightness GaugeCardinality GaugeNear GaugeCertainty
open GaugeWitness GaugePair GaugeFamily GaugeFiber GaugeCoupling GaugeMean GaugeMeanTail
open GaugeCompensation GaugeCompSquares GaugeShortRiser

/-! ### 0. Private supports -/

private theorem r374_cardQ_pos {M : ℕ} [NeZero M] :
    (0 : ℝ) < (Fintype.card (r346_classes M) : ℝ) :=
  Nat.cast_pos.mpr
    (Fintype.card_pos_iff.mpr ⟨Quotient.mk (r346_setoid M) (fun _ => 1)⟩)

/-! ### 1. Riser complement nonempty -/

theorem r374_riser_complement_nonempty {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (ε : ℝ)
    (hε : 0 < ε) :
    (Finset.filter (fun q => ε ≤ r354_conditional H q
        - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g)
        (Finset.univ : Finset (r346_classes M)))ᶜ.Nonempty := by
  by_contra hnot
  have hall : ∀ q : r346_classes M, ε ≤ r354_conditional H q
      - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
        * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g := by
    intro q
    by_contra hq
    exact hnot ⟨q, Finset.mem_compl.mpr
      (fun hmem => hq ((Finset.mem_filter.mp hmem).2))⟩
  have hsum : (Fintype.card (r346_classes M) : ℝ) * ε
      ≤ ∑ q : r346_classes M, (r354_conditional H q
        - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g) := by
    have h2 : ∑ q : r346_classes M, ε
        ≤ ∑ q : r346_classes M, (r354_conditional H q
          - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
            * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g) :=
      Finset.sum_le_sum (fun q _ => hall q)
    have h3 : ∑ q : r346_classes M, ε
        = (Fintype.card (r346_classes M) : ℝ) * ε := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    linarith
  have hzero := r369_centered_means_sum H
  have hN : (0 : ℝ) < (Fintype.card (r346_classes M) : ℝ) :=
    r374_cardQ_pos (M := M)
  have hpos : (0 : ℝ) < (Fintype.card (r346_classes M) : ℝ) * ε :=
    mul_pos hN hε
  linarith

/-! ### 2. Filtered riser price -/

theorem r374_filtered_riser_price {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (ε : ℝ)
    (hε : 0 < ε) :
    (M : ℝ) * (((Finset.filter (fun q => ε ≤ r354_conditional H q
        - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g)
        (Finset.univ : Finset (r346_classes M))).card : ℝ) * ε) ^ 2
      ≤ ((Finset.filter (fun q => ε ≤ r354_conditional H q
        - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g)
        (Finset.univ : Finset (r346_classes M)))ᶜ.card : ℝ)
        * ∑ g : ((Fin 4 → ZMod M) → ZMod M),
          (H g - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
            * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g') ^ 2 := by
  have hT := r374_riser_complement_nonempty H ε hε
  exact r373_riser_price H ε hε _ hT
    (fun q hq => (Finset.mem_filter.mp hq).2)

/-! ### 3. Filtered riser slice -/

theorem r374_filtered_riser_slice {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (ε : ℝ)
    (hε : 0 < ε) :
    ((Finset.filter (fun q => ε ≤ r354_conditional H q
        - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g)
        (Finset.univ : Finset (r346_classes M)))ᶜ.card : ℝ)
        * ((M : ℝ) * (((Finset.filter (fun q => ε ≤ r354_conditional H q
        - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g)
        (Finset.univ : Finset (r346_classes M))).card : ℝ) * ε ^ 2))
      + (M : ℝ) * (((Finset.filter (fun q => ε ≤ r354_conditional H q
        - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g)
        (Finset.univ : Finset (r346_classes M))).card : ℝ) * ε) ^ 2
      ≤ ((Finset.filter (fun q => ε ≤ r354_conditional H q
        - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g)
        (Finset.univ : Finset (r346_classes M)))ᶜ.card : ℝ)
        * ∑ g : ((Fin 4 → ZMod M) → ZMod M),
          (H g - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
            * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g') ^ 2 := by
  have hT := r374_riser_complement_nonempty H ε hε
  exact r372_squares_slice H ε hε _ hT
    (fun q hq => (Finset.mem_filter.mp hq).2)

/-! ### 4. Short filter meets claim -/

theorem r374_short_filter_meets_claim {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (ε : ℝ)
    (hε : 0 < ε)
    (S : Finset (r346_classes M))
    (hT : Sᶜ.Nonempty)
    (B : ℝ)
    (hB : ∑ g : ((Fin 4 → ZMod M) → ZMod M),
          (H g - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
            * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g') ^ 2 ≤ B)
    (hstrict : (Sᶜ.card : ℝ) * B
      < (Sᶜ.card : ℝ) * ((M : ℝ) * ((S.card : ℝ) * ε ^ 2))
        + (M : ℝ) * ((S.card : ℝ) * ε) ^ 2) :
    (S ∩ (Finset.filter (fun q => r354_conditional H q
        - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g < ε)
        (Finset.univ : Finset (r346_classes M)))).Nonempty := by
  obtain ⟨q, hqS, hqshort⟩ := r373_short_riser H ε hε S hT B hB hstrict
  exact ⟨q, Finset.mem_inter.mpr
    ⟨hqS, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hqshort⟩⟩⟩

end GaugeFilteredRiser
end
