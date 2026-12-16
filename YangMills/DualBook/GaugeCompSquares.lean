/-
  R372 — THE COMPENSATION SQUARES BOOK
  (THE FORTY-FIRST INFINITE-VOLUME STONE).

  1. SQUARES SPLIT (§1): `r372_squares_split`.
  2. COMPLEMENT FLOOR (§2): `r372_complement_floor`.
  3. SQUARES SLICE (§3): `r372_squares_slice`.

  Baseline: 7589234 (R371 GaugeCompensation green, 186/186, 0 warnings,
  6/6 notary clean). Target: 187/187.
-/

import YangMills.DualBook.GaugeCompensation

noncomputable section
open scoped Classical
namespace GaugeCompSquares
open NonabelianWilson TimeReflection WilsonChannel OSAssembly MixedPlane VolumeUniform
open CylinderConsistency CylinderZMod CylinderFraction CylinderPushforward CylinderState
open CylinderFamily CylinderWeight CylinderFlow CylinderSemigroup PlaquetteFlow PlaquetteAction
open PlaquetteStabilizer ConnectivityCut GaugeQuotient GaugeMeasure GaugeProb GaugeLaplace
open GaugeGibbs GaugeFree GaugeUniform GaugeWhole GaugeConditional GaugeKernel GaugeFluctuation
open GaugeVariance GaugeChebyshev GaugeTightness GaugeCardinality GaugeNear GaugeCertainty
open GaugeWitness GaugePair GaugeFamily GaugeFiber GaugeCoupling GaugeMean GaugeMeanTail
open GaugeCompensation

/-! ### 0. Private supports -/

private theorem r372_M_pos {M : ℕ} [NeZero M] :
    (0 : ℝ) < (M : ℝ) :=
  Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))

private theorem r372_term_cap {ε x : ℝ} (hε : 0 < ε)
    (hx : ε ≤ x) :
    ε * x ≤ x ^ 2 := by
  have hx0 : (0 : ℝ) ≤ x := le_trans hε.le hx
  have hprod : (0 : ℝ) ≤ x * (x - ε) :=
    mul_nonneg hx0 (sub_nonneg.mpr hx)
  have hrx : x * (x - ε) = x ^ 2 - ε * x := by ring
  linarith

private theorem r372_sum_sq_floor {α : Type*}
    (T : Finset α) (y : α → ℝ) (hT : T.Nonempty) :
    (∑ q ∈ T, y q) ^ 2
      ≤ (T.card : ℝ) * ∑ q ∈ T, (y q) ^ 2 := by
  have hn : (0 : ℝ) < (T.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr hT)
  have h1 : ∀ q ∈ T,
      ((T.card : ℝ) * y q - ∑ q' ∈ T, y q') ^ 2
        = ((T.card : ℝ) ^ 2 * y q ^ 2
            - 2 * (T.card : ℝ) * (∑ q' ∈ T, y q') * y q)
          + (∑ q' ∈ T, y q') ^ 2 := by
    intro q _
    ring
  have h2 : ∑ q ∈ T, ((T.card : ℝ) * y q - ∑ q' ∈ T, y q') ^ 2
      = ∑ q ∈ T, ((T.card : ℝ) ^ 2 * y q ^ 2
          - 2 * (T.card : ℝ) * (∑ q' ∈ T, y q') * y q)
        + ∑ q ∈ T, (∑ q' ∈ T, y q') ^ 2 := by
    rw [Finset.sum_congr rfl (fun q hq => h1 q hq),
      Finset.sum_add_distrib]
  have h3a : ∑ q ∈ T, (T.card : ℝ) ^ 2 * y q ^ 2
      = (T.card : ℝ) ^ 2 * ∑ q ∈ T, y q ^ 2 := by
    rw [Finset.mul_sum]
  have h3b : ∑ q ∈ T, 2 * (T.card : ℝ) * (∑ q' ∈ T, y q') * y q
      = 2 * (T.card : ℝ) * (∑ q' ∈ T, y q')
          * ∑ q ∈ T, y q :=
    (Finset.mul_sum T y (2 * (T.card : ℝ) * ∑ q' ∈ T, y q')).symm
  have h4 : ∑ q ∈ T, (∑ q' ∈ T, y q') ^ 2
      = (T.card : ℝ) * (∑ q' ∈ T, y q') ^ 2 := by
    rw [Finset.sum_const, nsmul_eq_mul]
  have h5 : ∑ q ∈ T, ((T.card : ℝ) * y q - ∑ q' ∈ T, y q') ^ 2
      = (T.card : ℝ) * ((T.card : ℝ) * ∑ q ∈ T, y q ^ 2
          - (∑ q ∈ T, y q) ^ 2) := by
    rw [h2, Finset.sum_sub_distrib, h3a, h3b, h4]
    ring
  have h6 : (0 : ℝ) ≤ ∑ q ∈ T,
      ((T.card : ℝ) * y q - ∑ q' ∈ T, y q') ^ 2 :=
    Finset.sum_nonneg (fun q _ => sq_nonneg _)
  have h7 : (0 : ℝ) ≤ (T.card : ℝ)
      * ((T.card : ℝ) * ∑ q ∈ T, y q ^ 2
          - (∑ q ∈ T, y q) ^ 2) := by
    linarith
  nlinarith

/-! ### 1. Squares split -/

theorem r372_squares_split {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ)
    (S : Finset (r346_classes M)) :
    ∑ q ∈ S, (r354_conditional H q
        - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g) ^ 2
      + ∑ q ∈ Sᶜ, (r354_conditional H q
        - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g) ^ 2
      = ∑ q : r346_classes M, (r354_conditional H q
        - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g) ^ 2 :=
  Finset.sum_add_sum_compl S
    (fun q => (r354_conditional H q
      - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
        * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g) ^ 2)

/-! ### 2. Complement floor -/

theorem r372_complement_floor {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (ε : ℝ)
    (hε : 0 < ε)
    (S : Finset (r346_classes M))
    (hT : Sᶜ.Nonempty)
    (hS : ∀ q ∈ S, ε ≤ r354_conditional H q
        - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g) :
    ((S.card : ℝ) * ε) ^ 2
      ≤ (Sᶜ.card : ℝ) * ∑ q ∈ Sᶜ,
          ((1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
            * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g
            - r354_conditional H q) ^ 2 := by
  have hpair := r371_paid_pairing H ε S hS
  have hnn : (0 : ℝ) ≤ (S.card : ℝ) * ε :=
    mul_nonneg (Nat.cast_nonneg _) (le_of_lt hε)
  have hnn2 : (0 : ℝ) ≤ ∑ q ∈ Sᶜ,
      ((1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
        * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g
        - r354_conditional H q) :=
    le_trans hnn hpair
  have hsq : ((S.card : ℝ) * ε) ^ 2
      ≤ (∑ q ∈ Sᶜ,
          ((1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
            * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g
            - r354_conditional H q)) ^ 2 := by
    rw [pow_two, pow_two]
    exact mul_le_mul hpair hpair hnn hnn2
  have hcs := r372_sum_sq_floor (Sᶜ)
    (fun q => (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
      * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g
      - r354_conditional H q) hT
  exact le_trans hsq hcs

/-! ### 3. Squares slice -/

theorem r372_squares_slice {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (ε : ℝ)
    (hε : 0 < ε)
    (S : Finset (r346_classes M))
    (hT : Sᶜ.Nonempty)
    (hS : ∀ q ∈ S, ε ≤ r354_conditional H q
        - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g) :
    (Sᶜ.card : ℝ) * ((M : ℝ) * ((S.card : ℝ) * ε ^ 2))
      + (M : ℝ) * ((S.card : ℝ) * ε) ^ 2
      ≤ (Sᶜ.card : ℝ) * ∑ g : ((Fin 4 → ZMod M) → ZMod M),
          (H g - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
            * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g') ^ 2 := by
  have hM : (0 : ℝ) < (M : ℝ) := r372_M_pos (M := M)
  have hn' : (0 : ℝ) ≤ (Sᶜ.card : ℝ) := Nat.cast_nonneg _
  have hcap : ∀ q ∈ S,
      ε * (r354_conditional H q
        - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g)
      ≤ (r354_conditional H q
        - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g) ^ 2 :=
    fun q hq => r372_term_cap hε (hS q hq)
  have h1 := r371_upper_floor H ε S hS
  have hS2 : ε * ∑ q ∈ S, (r354_conditional H q
        - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g)
      ≤ ∑ q ∈ S, (r354_conditional H q
        - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun q hq => hcap q hq)
  have hS3 : (S.card : ℝ) * ε ^ 2
      ≤ ∑ q ∈ S, (r354_conditional H q
        - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g) ^ 2 := by
    have hw : ε * ((S.card : ℝ) * ε)
        ≤ ε * ∑ q ∈ S, (r354_conditional H q
          - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
            * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g) :=
      mul_le_mul_of_nonneg_left h1 (le_of_lt hε)
    calc (S.card : ℝ) * ε ^ 2
        = ε * ((S.card : ℝ) * ε) := by ring
      _ ≤ ε * ∑ q ∈ S, (r354_conditional H q
          - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
            * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g) := hw
      _ ≤ ∑ q ∈ S, (r354_conditional H q
          - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
            * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g) ^ 2 := hS2
  have hneg : ∀ q ∈ Sᶜ,
      ((1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
        * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g
        - r354_conditional H q) ^ 2
      = (r354_conditional H q
        - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g) ^ 2 := by
    intro q _
    ring
  have hcomp2 : ∑ q ∈ Sᶜ,
      ((1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
        * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g
        - r354_conditional H q) ^ 2
      = ∑ q ∈ Sᶜ, (r354_conditional H q
        - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g) ^ 2 :=
    Finset.sum_congr rfl (fun q hq => hneg q hq)
  have h2 := r372_complement_floor H ε hε S hT hS
  rw [hcomp2] at h2
  have hsplit := r372_squares_split H S
  have hbf := r369_between_floor H
    ((1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
      * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g)
  have ha : (Sᶜ.card : ℝ)
      * ((M : ℝ) * ((S.card : ℝ) * ε ^ 2))
      ≤ (Sᶜ.card : ℝ) * ((M : ℝ) * ∑ q ∈ S, (r354_conditional H q
        - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g) ^ 2) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hS3 (le_of_lt hM)) hn'
  have hb : (M : ℝ) * ((S.card : ℝ) * ε) ^ 2
      ≤ (M : ℝ) * ((Sᶜ.card : ℝ) * ∑ q ∈ Sᶜ, (r354_conditional H q
        - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g) ^ 2) :=
    mul_le_mul_of_nonneg_left h2 (le_of_lt hM)
  calc (Sᶜ.card : ℝ) * ((M : ℝ) * ((S.card : ℝ) * ε ^ 2))
      + (M : ℝ) * ((S.card : ℝ) * ε) ^ 2
      ≤ (Sᶜ.card : ℝ) * ((M : ℝ) * ∑ q ∈ S, (r354_conditional H q
          - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
            * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g) ^ 2)
        + (M : ℝ) * ((Sᶜ.card : ℝ) * ∑ q ∈ Sᶜ, (r354_conditional H q
          - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
            * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g) ^ 2) := by
        linarith
    _ = (Sᶜ.card : ℝ) * ((M : ℝ) * (∑ q ∈ S, (r354_conditional H q
          - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
            * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g) ^ 2
        + ∑ q ∈ Sᶜ, (r354_conditional H q
          - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
            * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g) ^ 2)) := by
        ring
    _ = (Sᶜ.card : ℝ) * ((M : ℝ) * ∑ q : r346_classes M, (r354_conditional H q
          - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
            * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g) ^ 2) := by
        rw [hsplit]
    _ ≤ (Sᶜ.card : ℝ) * ∑ g : ((Fin 4 → ZMod M) → ZMod M),
          (H g - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
            * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g') ^ 2 :=
        mul_le_mul_of_nonneg_left hbf hn'

end GaugeCompSquares
end
