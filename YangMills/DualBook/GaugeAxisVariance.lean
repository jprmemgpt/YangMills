/-
  R380 — THE PARALLEL AXIS
  (THE FORTY-NINTH INFINITE-VOLUME STONE).

  1. OFFCENTER SQUARES (§1): `r380_offcenter_squares`.
  2. AXIS SLOPE (§2): `r380_axis_slope`.
  3. HOUSE VARIANCE (§3): `r380_house_variance`.
  4. OFFCENTER SQ PRICE (§4): `r380_offcenter_sq_price`.

  Baseline: 4a4fa88 (R379 GaugeCenterFreeBalance green, 194/194, 0 warnings,
  4/4 notary clean). Target: 195/195.
-/

import YangMills.DualBook.GaugeCenterFreeBalance

noncomputable section
open scoped Classical
namespace GaugeAxisVariance
open NonabelianWilson TimeReflection WilsonChannel OSAssembly MixedPlane VolumeUniform
open CylinderConsistency CylinderZMod CylinderFraction CylinderPushforward CylinderState
open CylinderFamily CylinderWeight CylinderFlow CylinderSemigroup PlaquetteFlow PlaquetteAction
open PlaquetteStabilizer ConnectivityCut GaugeQuotient GaugeMeasure GaugeProb GaugeLaplace
open GaugeGibbs GaugeFree GaugeUniform GaugeWhole GaugeConditional GaugeKernel GaugeFluctuation
open GaugeVariance GaugeChebyshev GaugeTightness GaugeCardinality GaugeNear GaugeCertainty
open GaugeWitness GaugePair GaugeFamily GaugeFiber GaugeCoupling GaugeMean GaugeMeanTail
open GaugeCompensation GaugeCompSquares GaugeShortRiser GaugeFilteredRiser GaugeCountBound
open GaugeDeviationCensus GaugeCensusTightness GaugeSplitBalance GaugeCenterFreeBalance

private theorem r380_riser_sum_sq {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (ε c : ℝ)
    (q : r346_classes M)
    (hP : ∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' + ε) :
    ∑ g ∈ r354_fiber q, (H g - c)^2
    = (M : ℝ) * ((1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
        * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' + ε - c)^2 := by
  have hc : ∑ g ∈ r354_fiber q, (H g - c)^2
      = ∑ g ∈ r354_fiber q, ((1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
        * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' + ε - c)^2 :=
    Finset.sum_congr rfl (fun g hg => by rw [hP g hg])
  rw [hc, Finset.sum_const, r354_fiber_card q, nsmul_eq_mul]

private theorem r380_faller_sum_sq {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (ε c : ℝ)
    (q : r346_classes M)
    (hQ : ∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - ε) :
    ∑ g ∈ r354_fiber q, (H g - c)^2
    = (M : ℝ) * ((1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
        * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - ε - c)^2 := by
  have hc : ∑ g ∈ r354_fiber q, (H g - c)^2
      = ∑ g ∈ r354_fiber q, ((1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
        * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - ε - c)^2 :=
    Finset.sum_congr rfl (fun g hg => by rw [hQ g hg])
  rw [hc, Finset.sum_const, r354_fiber_card q, nsmul_eq_mul]

private theorem r380_faller_compl {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hsplit : ∀ q : r346_classes M,
      (∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' + ε)
      ∨ (∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - ε)) :
    (Finset.filter (fun q : r346_classes M =>
        ∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - ε)
      (Finset.univ : Finset (r346_classes M)))
    = (Finset.filter (fun q : r346_classes M =>
        ∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' + ε)
      (Finset.univ : Finset (r346_classes M)))ᶜ := by
  apply Finset.Subset.antisymm
  · intro q hq
    refine Finset.mem_compl.mpr (fun hqR => ?_)
    have hQ := (Finset.mem_filter.mp hq).2
    have hP := (Finset.mem_filter.mp hqR).2
    have hfn : (r354_fiber q).Nonempty :=
      Finset.card_pos.mp
        (by rw [r354_fiber_card q]; exact Nat.pos_of_ne_zero (NeZero.ne M))
    obtain ⟨g, hg⟩ := hfn
    have h1 : H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - ε := hQ g hg
    have h2 : H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' + ε := hP g hg
    rw [h1] at h2
    linarith
  · intro q hq
    have hnR : ¬ (∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' + ε) := fun hP =>
      (Finset.mem_compl.mp hq) (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hP⟩)
    rcases hsplit q with h | h
    · exact absurd h hnR
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ q, h⟩

theorem r380_offcenter_squares {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (c : ℝ) :
    ∑ g : ((Fin 4 → ZMod M) → ZMod M), (H g - c)^2
    = (∑ g : ((Fin 4 → ZMod M) → ZMod M),
        (H g - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g')^2)
      + (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ)
        * ((1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - c)^2 := by
  have h1 : (∑ g : ((Fin 4 → ZMod M) → ZMod M), (H g - c)^2)
      - (∑ g : ((Fin 4 → ZMod M) → ZMod M),
        (H g - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g')^2)
      = ∑ g : ((Fin 4 → ZMod M) → ZMod M),
        ((H g - c)^2 - (H g - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g')^2) :=
    (Finset.sum_sub_distrib _ _).symm
  have h2 : ∑ g : ((Fin 4 → ZMod M) → ZMod M),
        ((H g - c)^2 - (H g - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g')^2)
      = ∑ g : ((Fin 4 → ZMod M) → ZMod M),
        (((1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - c)
          * (2 * H g - c - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g')) :=
    Finset.sum_congr rfl (fun g _ => by ring)
  have h3 : ((1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
        * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - c)
      * ∑ g : ((Fin 4 → ZMod M) → ZMod M),
        (2 * H g - c - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g')
      = ∑ g : ((Fin 4 → ZMod M) → ZMod M),
        (((1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - c)
          * (2 * H g - c - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g')) :=
    by rw [Finset.mul_sum]
  have h4 : ∑ g : ((Fin 4 → ZMod M) → ZMod M),
        (2 * H g - c - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g')
      = (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ)
        * ((1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - c) := by
    have h4p : ∑ g : ((Fin 4 → ZMod M) → ZMod M),
        (2 * H g - c - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g')
        = ∑ g : ((Fin 4 → ZMod M) → ZMod M),
        ((H g - c) + (H g - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g')) :=
      Finset.sum_congr rfl (fun g _ => by ring)
    have h4q : ∑ g : ((Fin 4 → ZMod M) → ZMod M),
        ((H g - c) + (H g - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g'))
      = (∑ g : ((Fin 4 → ZMod M) → ZMod M), (H g - c))
        + (∑ g : ((Fin 4 → ZMod M) → ZMod M),
          (H g - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
            * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g')) :=
      by rw [Finset.sum_add_distrib]
    have h4r := r379_offcenter_book (M := M) H c
    have h4s := r378_hearth_centered (M := M) H
    rw [h4p, h4q, h4r, h4s, add_zero]
  have hD : (∑ g : ((Fin 4 → ZMod M) → ZMod M), (H g - c)^2)
      - (∑ g : ((Fin 4 → ZMod M) → ZMod M),
        (H g - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g')^2)
      = (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ)
        * ((1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - c)^2 := by
    rw [h1, h2, ← h3, h4]
    ring
  linarith [hD]

theorem r380_axis_slope {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (c₁ c₂ : ℝ) :
    (∑ g : ((Fin 4 → ZMod M) → ZMod M), (H g - c₁)^2)
      - (∑ g : ((Fin 4 → ZMod M) → ZMod M), (H g - c₂)^2)
    = (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ)
      * (((1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - c₁)^2
        - ((1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - c₂)^2) := by
  have h1 := r380_offcenter_squares (M := M) H c₁
  have h2 := r380_offcenter_squares (M := M) H c₂
  rw [h1, h2]
  ring

theorem r380_house_variance {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (ε : ℝ)
    (hsplit : ∀ q : r346_classes M,
      (∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' + ε)
      ∨ (∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - ε)) :
    ∑ g : ((Fin 4 → ZMod M) → ZMod M),
      (H g - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
        * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g')^2
    = (Fintype.card (r346_classes M) : ℝ) * ((M : ℝ) * ε^2) := by
  have hΦ0 : ∑ q : r346_classes M,
      ∑ g ∈ r354_fiber q, (H g - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
        * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g')^2
      = ∑ g : ((Fin 4 → ZMod M) → ZMod M),
        (H g - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g')^2 :=
    r368_fiber_partition (fun g => (H g - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
      * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g')^2)
  have hPf : ∀ q : r346_classes M,
      ∑ g ∈ r354_fiber q, (H g - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
        * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g')^2
      = (M : ℝ) * ε^2 := by
    intro q
    rcases hsplit q with hP | hQ
    · have hc : ∑ g ∈ r354_fiber q, (H g - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g')^2
        = ∑ g ∈ r354_fiber q, ε^2 :=
        Finset.sum_congr rfl (fun g hg => by rw [hP g hg]; ring)
      rw [hc, Finset.sum_const, r354_fiber_card q, nsmul_eq_mul]
    · have hc : ∑ g ∈ r354_fiber q, (H g - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g')^2
        = ∑ g ∈ r354_fiber q, ε^2 :=
        Finset.sum_congr rfl (fun g hg => by rw [hQ g hg]; ring)
      rw [hc, Finset.sum_const, r354_fiber_card q, nsmul_eq_mul]
  have hc : ∑ q : r346_classes M,
      ∑ g ∈ r354_fiber q, (H g - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
        * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g')^2
      = ∑ q : r346_classes M, ((M : ℝ) * ε^2) :=
    Finset.sum_congr rfl (fun q _ => hPf q)
  rw [← hΦ0, hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem r380_offcenter_sq_price {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hsplit : ∀ q : r346_classes M,
      (∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' + ε)
      ∨ (∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - ε))
    (c : ℝ) :
    ((Finset.filter (fun q : r346_classes M =>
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
        * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - ε - c)^2)
    = ∑ g : ((Fin 4 → ZMod M) → ZMod M), (H g - c)^2 := by
  have hΦ0 : ∑ q : r346_classes M,
      ∑ g ∈ r354_fiber q, (H g - c)^2
      = ∑ g : ((Fin 4 → ZMod M) → ZMod M), (H g - c)^2 :=
    r368_fiber_partition (fun g => (H g - c)^2)
  have hRs : ∑ q ∈ (Finset.filter (fun q : r346_classes M =>
        ∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' + ε)
      (Finset.univ : Finset (r346_classes M))),
      ∑ g ∈ r354_fiber q, (H g - c)^2
    = ((Finset.filter (fun q : r346_classes M =>
        ∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' + ε)
      (Finset.univ : Finset (r346_classes M))).card : ℝ)
      * ((M : ℝ) * ((1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
        * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' + ε - c)^2) := by
    have hc : ∑ q ∈ (Finset.filter (fun q : r346_classes M =>
          ∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
            * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' + ε)
        (Finset.univ : Finset (r346_classes M))),
        ∑ g ∈ r354_fiber q, (H g - c)^2
        = ∑ q ∈ (Finset.filter (fun q : r346_classes M =>
          ∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
            * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' + ε)
        (Finset.univ : Finset (r346_classes M))),
        ((M : ℝ) * ((1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' + ε - c)^2) :=
      Finset.sum_congr rfl
        (fun q hq => r380_riser_sum_sq H ε c q (Finset.mem_filter.mp hq).2)
    rw [hc, Finset.sum_const, nsmul_eq_mul]
  have hCs : ∑ q ∈ (Finset.filter (fun q : r346_classes M =>
        ∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' + ε)
      (Finset.univ : Finset (r346_classes M)))ᶜ,
      ∑ g ∈ r354_fiber q, (H g - c)^2
    = (((Finset.filter (fun q : r346_classes M =>
        ∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' + ε)
      (Finset.univ : Finset (r346_classes M)))ᶜ).card : ℝ)
      * ((M : ℝ) * ((1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
        * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - ε - c)^2) := by
    have hc : ∑ q ∈ (Finset.filter (fun q : r346_classes M =>
          ∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
            * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' + ε)
        (Finset.univ : Finset (r346_classes M)))ᶜ,
        ∑ g ∈ r354_fiber q, (H g - c)^2
        = ∑ q ∈ (Finset.filter (fun q : r346_classes M =>
          ∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
            * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' + ε)
        (Finset.univ : Finset (r346_classes M)))ᶜ,
        ((M : ℝ) * ((1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - ε - c)^2) :=
      Finset.sum_congr rfl (fun q hq => by
        have hnR : ¬ (∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
            * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' + ε) := fun hP =>
          (Finset.mem_compl.mp hq) (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hP⟩)
        rcases hsplit q with h | h
        · exact absurd h hnR
        · exact r380_faller_sum_sq H ε c q h)
    rw [hc, Finset.sum_const, nsmul_eq_mul]
  have hSac : (∑ q ∈ (Finset.filter (fun q : r346_classes M =>
        ∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' + ε)
      (Finset.univ : Finset (r346_classes M))),
      ∑ g ∈ r354_fiber q, (H g - c)^2)
      + (∑ q ∈ (Finset.filter (fun q : r346_classes M =>
        ∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' + ε)
      (Finset.univ : Finset (r346_classes M)))ᶜ,
      ∑ g ∈ r354_fiber q, (H g - c)^2)
      = ∑ q : r346_classes M, ∑ g ∈ r354_fiber q, (H g - c)^2 :=
    Finset.sum_add_sum_compl _ _
  rw [hRs, hCs, hΦ0] at hSac
  rw [← r380_faller_compl H ε hε hsplit] at hSac
  exact hSac

end GaugeAxisVariance
end
