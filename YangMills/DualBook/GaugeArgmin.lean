/-
  R381 — THE ARGMIN
  (THE FIFTIETH INFINITE-VOLUME STONE).

  1. MEAN MINIMIZES (§1): `r381_mean_minimizes`.
  2. ARGMIN UNIQUE (§2): `r381_argmin_unique`.
  3. STRICT DESCENT (§3): `r381_strict_descent`.
  4. HOUSE ARGMIN PRICE (§4): `r381_house_argmin_price`.

  Baseline: 1ea2b32 (R380 GaugeAxisVariance green, 195/195, 0 warnings,
  4/4 notary clean). Target: 196/196.
-/

import YangMills.DualBook.GaugeAxisVariance

noncomputable section
open scoped Classical
namespace GaugeArgmin
open NonabelianWilson TimeReflection WilsonChannel OSAssembly MixedPlane VolumeUniform
open CylinderConsistency CylinderZMod CylinderFraction CylinderPushforward CylinderState
open CylinderFamily CylinderWeight CylinderFlow CylinderSemigroup PlaquetteFlow PlaquetteAction
open PlaquetteStabilizer ConnectivityCut GaugeQuotient GaugeMeasure GaugeProb GaugeLaplace
open GaugeGibbs GaugeFree GaugeUniform GaugeWhole GaugeConditional GaugeKernel GaugeFluctuation
open GaugeVariance GaugeChebyshev GaugeTightness GaugeCardinality GaugeNear GaugeCertainty
open GaugeWitness GaugePair GaugeFamily GaugeFiber GaugeCoupling GaugeMean GaugeMeanTail
open GaugeCompensation GaugeCompSquares GaugeShortRiser GaugeFilteredRiser GaugeCountBound
open GaugeDeviationCensus GaugeCensusTightness GaugeSplitBalance GaugeCenterFreeBalance
open GaugeAxisVariance

/-! ### 0. Private support -/

private theorem r381_gauge_card_pos {M : ℕ} [NeZero M] :
    (0 : ℝ) < (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ) :=
  Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨fun _ => 1⟩)

/-! ### 1. Argmin law -/

theorem r381_mean_minimizes {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (c : ℝ) :
    (∑ g : ((Fin 4 → ZMod M) → ZMod M),
        (H g - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g')^2)
    ≤ (∑ g : ((Fin 4 → ZMod M) → ZMod M), (H g - c)^2) := by
  have hD := r380_offcenter_squares (M := M) H c
  have hN := r381_gauge_card_pos (M := M)
  have hnn : (0 : ℝ)
      ≤ (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ)
        * ((1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - c)^2 :=
    mul_nonneg (le_of_lt hN) (sq_nonneg _)
  linarith [hD, hnn]

/-! ### 2. Argmin uniqueness -/

theorem r381_argmin_unique {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (c : ℝ)
    (heq : (∑ g : ((Fin 4 → ZMod M) → ZMod M), (H g - c)^2)
      = (∑ g : ((Fin 4 → ZMod M) → ZMod M),
          (H g - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
            * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g')^2)) :
    c = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
      * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' := by
  have hD := r380_offcenter_squares (M := M) H c
  have hN := r381_gauge_card_pos (M := M)
  have hW : (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ)
      * ((1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
        * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - c)^2 = 0 := by
    linarith [hD, heq]
  rcases mul_eq_zero.mp hW with h0 | h0
  · exact absurd h0 (ne_of_gt hN)
  · exact (sub_eq_zero.mp (sq_eq_zero_iff.mp h0)).symm

/-! ### 3. Strict descent -/

theorem r381_strict_descent {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (c : ℝ)
    (hc : c ≠ (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
      * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g') :
    (∑ g : ((Fin 4 → ZMod M) → ZMod M),
        (H g - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g')^2)
    < (∑ g : ((Fin 4 → ZMod M) → ZMod M), (H g - c)^2) := by
  exact lt_of_le_of_ne (r381_mean_minimizes (M := M) H c)
    (fun heq => hc (r381_argmin_unique (M := M) H c heq.symm))

/-! ### 4. House argmin price -/

theorem r381_house_argmin_price {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hsplit : ∀ q : r346_classes M,
      (∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' + ε)
      ∨ (∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - ε))
    (c : ℝ)
    (hc : c ≠ (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
      * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g') :
    (Fintype.card (r346_classes M) : ℝ) * ((M : ℝ) * ε^2)
    < ((Finset.filter (fun q : r346_classes M =>
        ∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' + ε)
      (Finset.univ : Finset (r346_classes M))).card : ℝ)
      * ((M : ℝ) * ((1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
        * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' + ε - c)^2)
    + ((Finset.filter (fun q : r346_classes M =>
        ∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - ε)
      (Finset.univ : Finset (r346_classes M))).card : ℝ)
      * ((M : ℝ) * ((1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
        * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - ε - c)^2) := by
  have hV := r380_house_variance (M := M) H ε hsplit
  have hP := r380_offcenter_sq_price (M := M) H ε hε hsplit c
  have hS := r381_strict_descent (M := M) H c hc
  rw [← hV, hP]
  exact hS

end GaugeArgmin
end
