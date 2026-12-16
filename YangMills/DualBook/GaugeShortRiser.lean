/-
  R373 — THE SHORT RISER BOOK
  (THE FORTY-SECOND INFINITE-VOLUME STONE).

  1. RISER PRICE (§1): `r373_riser_price`.
  2. SHORT RISER (§2): `r373_short_riser`.

  Baseline: ae26096 (R372 GaugeCompSquares green, 187/187, 0 warnings,
  3/3 notary clean). Target: 188/188.
-/

import YangMills.DualBook.GaugeCompSquares

noncomputable section
open scoped Classical
namespace GaugeShortRiser
open NonabelianWilson TimeReflection WilsonChannel OSAssembly MixedPlane VolumeUniform
open CylinderConsistency CylinderZMod CylinderFraction CylinderPushforward CylinderState
open CylinderFamily CylinderWeight CylinderFlow CylinderSemigroup PlaquetteFlow PlaquetteAction
open PlaquetteStabilizer ConnectivityCut GaugeQuotient GaugeMeasure GaugeProb GaugeLaplace
open GaugeGibbs GaugeFree GaugeUniform GaugeWhole GaugeConditional GaugeKernel GaugeFluctuation
open GaugeVariance GaugeChebyshev GaugeTightness GaugeCardinality GaugeNear GaugeCertainty
open GaugeWitness GaugePair GaugeFamily GaugeFiber GaugeCoupling GaugeMean GaugeMeanTail
open GaugeCompensation GaugeCompSquares

/-! ### 0. Private supports -/

private theorem r373_M_pos {M : ℕ} [NeZero M] :
    (0 : ℝ) < (M : ℝ) :=
  Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))

/-! ### 1. Riser price -/

theorem r373_riser_price {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (ε : ℝ)
    (hε : 0 < ε)
    (S : Finset (r346_classes M))
    (hT : Sᶜ.Nonempty)
    (hS : ∀ q ∈ S, ε ≤ r354_conditional H q
        - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g) :
    (M : ℝ) * ((S.card : ℝ) * ε) ^ 2
      ≤ (Sᶜ.card : ℝ) * ∑ g : ((Fin 4 → ZMod M) → ZMod M),
          (H g - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
            * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g') ^ 2 := by
  have hM : (0 : ℝ) < (M : ℝ) := r373_M_pos (M := M)
  have hn' : (0 : ℝ) ≤ (Sᶜ.card : ℝ) := Nat.cast_nonneg _
  have hcf := r372_complement_floor H ε hε S hT hS
  have hneg : ∀ q ∈ Sᶜ,
      ((1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
        * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g
        - r354_conditional H q) ^ 2
      = (r354_conditional H q
        - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g) ^ 2 :=
    fun _ _ => by ring
  have hcomp : ∑ q ∈ Sᶜ,
      ((1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
        * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g
        - r354_conditional H q) ^ 2
      = ∑ q ∈ Sᶜ, (r354_conditional H q
        - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g) ^ 2 :=
    Finset.sum_congr rfl (fun q hq => hneg q hq)
  rw [hcomp] at hcf
  have hsplit := r372_squares_split H S
  have hSnn : (0 : ℝ) ≤ ∑ q ∈ S, (r354_conditional H q
      - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
        * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g) ^ 2 :=
    Finset.sum_nonneg (fun q _ => sq_nonneg _)
  have hsub : ∑ q ∈ Sᶜ, (r354_conditional H q
      - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
        * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g) ^ 2
      ≤ ∑ q : r346_classes M, (r354_conditional H q
      - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g) ^ 2 := by
    linarith
  have hbf := r369_between_floor H
    ((1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
      * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g)
  calc (M : ℝ) * ((S.card : ℝ) * ε) ^ 2
      ≤ (M : ℝ) * ((Sᶜ.card : ℝ) * ∑ q ∈ Sᶜ, (r354_conditional H q
          - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
            * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g) ^ 2) :=
        mul_le_mul_of_nonneg_left hcf (le_of_lt hM)
    _ = (Sᶜ.card : ℝ) * ((M : ℝ) * ∑ q ∈ Sᶜ, (r354_conditional H q
          - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
            * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g) ^ 2) := by
        ring
    _ ≤ (Sᶜ.card : ℝ) * ((M : ℝ) * ∑ q : r346_classes M,
          (r354_conditional H q
            - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
              * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g) ^ 2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsub (le_of_lt hM)) hn'
    _ ≤ (Sᶜ.card : ℝ) * ∑ g : ((Fin 4 → ZMod M) → ZMod M),
          (H g - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
            * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g') ^ 2 :=
        mul_le_mul_of_nonneg_left hbf hn'

/-! ### 2. Short riser -/

theorem r373_short_riser {M : ℕ} [NeZero M]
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
    ∃ q ∈ S, r354_conditional H q
      - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
        * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g < ε := by
  by_contra hnot
  have hS : ∀ q ∈ S, ε ≤ r354_conditional H q
      - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
        * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g :=
    fun q hq => le_of_not_gt (fun hlt => hnot ⟨q, hq, hlt⟩)
  have hslice := r372_squares_slice H ε hε S hT hS
  have hn' : (0 : ℝ) ≤ (Sᶜ.card : ℝ) := Nat.cast_nonneg _
  have hscaled : (Sᶜ.card : ℝ) * ∑ g : ((Fin 4 → ZMod M) → ZMod M),
      (H g - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
        * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g') ^ 2
      ≤ (Sᶜ.card : ℝ) * B :=
    mul_le_mul_of_nonneg_left hB hn'
  linarith

end GaugeShortRiser
end
