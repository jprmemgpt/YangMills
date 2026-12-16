/-
  R371 — THE SIGNED TAIL BOOK
  (THE FORTIETH INFINITE-VOLUME STONE).

  1. SPLIT ZERO (§1): `r371_split_zero`.
  2. COMPENSATION IDENTITY (§2): `r371_compensation_identity`.
  3. UPPER FLOOR (§3): `r371_upper_floor`.
  4. PAID PAIRING (§4): `r371_paid_pairing`.
  5. SIGNED TAIL (§5): `r371_signed_tail`.
  6. UPPER COUNT WITNESS (§6): `r371_upper_count_witness`.

  Baseline: aedec95 (R370 GaugeMeanTail green, 185/185, 0 warnings,
  5/5 notary clean). Target: 186/186.
-/

import YangMills.DualBook.GaugeMeanTail

noncomputable section
open scoped Classical
namespace GaugeCompensation
open NonabelianWilson TimeReflection WilsonChannel OSAssembly MixedPlane VolumeUniform
open CylinderConsistency CylinderZMod CylinderFraction CylinderPushforward CylinderState
open CylinderFamily CylinderWeight CylinderFlow CylinderSemigroup PlaquetteFlow PlaquetteAction
open PlaquetteStabilizer ConnectivityCut GaugeQuotient GaugeMeasure GaugeProb GaugeLaplace
open GaugeGibbs GaugeFree GaugeUniform GaugeWhole GaugeConditional GaugeKernel GaugeFluctuation
open GaugeVariance GaugeChebyshev GaugeTightness GaugeCardinality GaugeNear GaugeCertainty
open GaugeWitness GaugePair GaugeFamily GaugeFiber GaugeCoupling GaugeMean GaugeMeanTail

/-! ### 0. Private supports -/

private theorem r371_M_pos {M : ℕ} [NeZero M] :
    (0 : ℝ) < (M : ℝ) :=
  Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))

private theorem r371_term_cap {ε x : ℝ} (hε : 0 < ε)
    (hx : ε ≤ x) :
    ε * x ≤ x ^ 2 := by
  have hx0 : (0 : ℝ) ≤ x := le_trans hε.le hx
  have hprod : (0 : ℝ) ≤ x * (x - ε) :=
    mul_nonneg hx0 (sub_nonneg.mpr hx)
  have hrx : x * (x - ε) = x ^ 2 - ε * x := by ring
  linarith

/-! ### 1. Split zero -/

theorem r371_split_zero {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ)
    (S : Finset (r346_classes M)) :
    ∑ q ∈ S, (r354_conditional H q
        - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g)
      + ∑ q ∈ Sᶜ, (r354_conditional H q
        - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g)
      = 0 := by
  rw [Finset.sum_add_sum_compl S
    (fun q => r354_conditional H q
      - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
        * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g)]
  exact r369_centered_means_sum H

/-! ### 2. Compensation identity -/

theorem r371_compensation_identity {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ)
    (S : Finset (r346_classes M)) :
    ∑ q ∈ S, (r354_conditional H q
        - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g)
      = ∑ q ∈ Sᶜ,
          ((1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
            * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g
            - r354_conditional H q) := by
  have h1 := r371_split_zero H S
  have hneg : ∀ q : r346_classes M,
      ((1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g
          - r354_conditional H q)
        = -(r354_conditional H q
            - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
              * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g) := by
    intro q
    ring
  rw [Finset.sum_congr rfl (fun q _ => hneg q),
    Finset.sum_neg_distrib]
  linarith

/-! ### 3. Upper floor -/

theorem r371_upper_floor {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (ε : ℝ)
    (S : Finset (r346_classes M))
    (hS : ∀ q ∈ S, ε ≤ r354_conditional H q
        - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g) :
    (S.card : ℝ) * ε
      ≤ ∑ q ∈ S, (r354_conditional H q
        - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g) := by
  have h1 : ∑ q ∈ S, ε
      ≤ ∑ q ∈ S, (r354_conditional H q
        - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g) :=
    Finset.sum_le_sum (fun q hq => hS q hq)
  rw [Finset.sum_const, nsmul_eq_mul] at h1
  exact h1

/-! ### 4. Paid pairing -/

theorem r371_paid_pairing {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (ε : ℝ)
    (S : Finset (r346_classes M))
    (hS : ∀ q ∈ S, ε ≤ r354_conditional H q
        - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g) :
    (S.card : ℝ) * ε
      ≤ ∑ q ∈ Sᶜ,
          ((1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
            * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g
            - r354_conditional H q) := by
  have h1 := r371_upper_floor H ε S hS
  have h2 := r371_compensation_identity H S
  exact le_trans h1 (le_of_eq h2)

/-! ### 5. Signed tail -/

theorem r371_signed_tail {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (ε : ℝ)
    (hε : 0 < ε)
    (S : Finset (r346_classes M))
    (hS : ∀ q ∈ S, ε ≤ r354_conditional H q
        - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g) :
    (S.card : ℝ) * ((M : ℝ) * ε ^ 2)
      ≤ ∑ g : ((Fin 4 → ZMod M) → ZMod M),
          (H g - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
            * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g') ^ 2 := by
  have hM : (0 : ℝ) < (M : ℝ) := r371_M_pos (M := M)
  have h1 := r371_upper_floor H ε S hS
  have h2 : ε * ∑ q ∈ S, (r354_conditional H q
        - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g)
      ≤ ∑ q ∈ S, (r354_conditional H q
        - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun q hq => r371_term_cap hε (hS q hq))
  have h3 : ε * ((S.card : ℝ) * ε)
      ≤ ε * ∑ q ∈ S, (r354_conditional H q
        - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g) :=
    mul_le_mul_of_nonneg_left h1 (le_of_lt hε)
  have hsub : ∑ q ∈ S, (r354_conditional H q
        - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g) ^ 2
      ≤ ∑ q : r346_classes M, (r354_conditional H q
        - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ S) (fun q _ _ => sq_nonneg _)
  have hbf := r369_between_floor H
    ((1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
      * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g)
  calc (S.card : ℝ) * ((M : ℝ) * ε ^ 2)
      = (M : ℝ) * ((S.card : ℝ) * ε ^ 2) := by ring
    _ ≤ (M : ℝ) * ∑ q : r346_classes M, (r354_conditional H q
        - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g) ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hM)
        have h4 : (S.card : ℝ) * ε ^ 2
            = ε * ((S.card : ℝ) * ε) := by ring
        rw [h4]
        exact le_trans (le_trans h3 h2) hsub
    _ ≤ ∑ g : ((Fin 4 → ZMod M) → ZMod M),
          (H g - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
            * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g') ^ 2 := hbf

/-! ### 6. Upper count witness -/

theorem r371_upper_count_witness {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (ε : ℝ)
    (hε : 0 < ε) (k : ℕ)
    (hb : ∑ g : ((Fin 4 → ZMod M) → ZMod M),
          (H g - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
            * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g') ^ 2
      < (k : ℝ) * ((M : ℝ) * ε ^ 2))
    (S : Finset (r346_classes M))
    (hS : ∀ q ∈ S, ε ≤ r354_conditional H q
        - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g) :
    S.card < k := by
  exact r370_tail_count_witness H
    ((1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
      * ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g)
    ε hε k hb S
    (fun q hq => le_trans (hS q hq) (le_abs_self _))

end GaugeCompensation
end
