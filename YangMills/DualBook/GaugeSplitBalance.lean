/-
  R378 — THE SPLIT-BALANCE BOOK
  (THE FORTY-SEVENTH INFINITE-VOLUME STONE).

  1. HEARTH CENTERED (§1): `r378_hearth_centered`.
  2. SPLIT BALANCE (§2): `r378_split_balance`.
  3. EVEN SPLIT (§3): `r378_even_split`.

  Baseline: e574568 (R377 GaugeCensusTightness green, 192/192, 0 warnings,
  3/3 notary clean). Target: 193/193.
-/

import YangMills.DualBook.GaugeCensusTightness

noncomputable section
open scoped Classical
namespace GaugeSplitBalance
open NonabelianWilson TimeReflection WilsonChannel OSAssembly MixedPlane VolumeUniform
open CylinderConsistency CylinderZMod CylinderFraction CylinderPushforward CylinderState
open CylinderFamily CylinderWeight CylinderFlow CylinderSemigroup PlaquetteFlow PlaquetteAction
open PlaquetteStabilizer ConnectivityCut GaugeQuotient GaugeMeasure GaugeProb GaugeLaplace
open GaugeGibbs GaugeFree GaugeUniform GaugeWhole GaugeConditional GaugeKernel GaugeFluctuation
open GaugeVariance GaugeChebyshev GaugeTightness GaugeCardinality GaugeNear GaugeCertainty
open GaugeWitness GaugePair GaugeFamily GaugeFiber GaugeCoupling GaugeMean GaugeMeanTail
open GaugeCompensation GaugeCompSquares GaugeShortRiser GaugeFilteredRiser GaugeCountBound
open GaugeDeviationCensus GaugeCensusTightness

/-! ### 0. Private supports -/

private theorem r378_M_pos {M : ℕ} [NeZero M] :
    (0 : ℝ) < (M : ℝ) :=
  Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))

private theorem r378_gauge_card_pos {M : ℕ} [NeZero M] :
    (0 : ℝ) < (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ) :=
  Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨fun _ => 1⟩)

private theorem r378_riser_sum {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (ε : ℝ)
    (q : r346_classes M)
    (hP : ∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' + ε) :
    ∑ g ∈ r354_fiber q,
      (H g - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
        * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g')
    = (M : ℝ) * ε := by
  have hc : ∑ g ∈ r354_fiber q,
      (H g - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
        * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g')
      = ∑ g ∈ r354_fiber q, ε :=
    Finset.sum_congr rfl (fun g hg => by rw [hP g hg]; ring)
  rw [hc, Finset.sum_const, r354_fiber_card q, nsmul_eq_mul]

private theorem r378_faller_sum {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (ε : ℝ)
    (q : r346_classes M)
    (hQ : ∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - ε) :
    ∑ g ∈ r354_fiber q,
      (H g - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
        * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g')
    = -((M : ℝ) * ε) := by
  have hc : ∑ g ∈ r354_fiber q,
      (H g - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
        * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g')
      = ∑ g ∈ r354_fiber q, -ε :=
    Finset.sum_congr rfl (fun g hg => by rw [hQ g hg]; ring)
  rw [hc, Finset.sum_const, r354_fiber_card q, nsmul_eq_mul]
  ring

private theorem r378_riser_compl {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hsplit : ∀ q : r346_classes M,
      (∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' + ε)
      ∨ (∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - ε)) :
    (Finset.filter (fun q : r346_classes M =>
        ∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' + ε)
      (Finset.univ : Finset (r346_classes M)))
    = (Finset.filter (fun q : r346_classes M =>
        ∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - ε)
      (Finset.univ : Finset (r346_classes M)))ᶜ := by
  apply Finset.Subset.antisymm
  · intro q hq
    refine Finset.mem_compl.mpr (fun hqF => ?_)
    have hP := (Finset.mem_filter.mp hq).2
    have hQ := (Finset.mem_filter.mp hqF).2
    have hfn : (r354_fiber q).Nonempty :=
      Finset.card_pos.mp
        (by rw [r354_fiber_card q]; exact Nat.pos_of_ne_zero (NeZero.ne M))
    obtain ⟨g, hg⟩ := hfn
    have h1 : H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' + ε := hP g hg
    have h2 : H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - ε := hQ g hg
    rw [h1] at h2
    linarith
  · intro q hq
    have hnQ : ¬ (∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - ε) := fun hQ =>
      (Finset.mem_compl.mp hq) (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hQ⟩)
    rcases hsplit q with h | h
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ q, h⟩
    · exact absurd h hnQ

/-! ### 1. Hearth centered -/

theorem r378_hearth_centered {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) :
    ∑ g : ((Fin 4 → ZMod M) → ZMod M),
      (H g - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
        * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g') = 0 := by
  have hN : ((Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ)) ≠ 0 :=
    ne_of_gt (r378_gauge_card_pos (M := M))
  have h1 : ∑ g : ((Fin 4 → ZMod M) → ZMod M),
      (H g - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
        * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g')
      = ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g
        - ∑ g : ((Fin 4 → ZMod M) → ZMod M),
            (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
              * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' :=
    Finset.sum_sub_distrib _ _
  have h2 : ∑ g : ((Fin 4 → ZMod M) → ZMod M),
      (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
        * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g'
      = (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ)
        * ((1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g') := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h3 : (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ)
      * ((1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
        * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g')
      = ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' := by
    rw [one_div, ← mul_assoc, mul_inv_cancel₀ hN, one_mul]
  rw [h1, h2, h3, sub_self]

/-! ### 2. Split balance -/

theorem r378_split_balance {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hsplit : ∀ q : r346_classes M,
      (∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' + ε)
      ∨ (∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - ε)) :
    (Finset.filter (fun q : r346_classes M =>
        ∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' + ε)
      (Finset.univ : Finset (r346_classes M))).card
    = (Finset.filter (fun q : r346_classes M =>
        ∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - ε)
      (Finset.univ : Finset (r346_classes M))).card := by
  have hM : (0 : ℝ) < (M : ℝ) := r378_M_pos (M := M)
  have hΦ0 : ∑ q : r346_classes M, ∑ g ∈ r354_fiber q,
      (H g - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
        * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g') = 0 := by
    rw [r368_fiber_partition (fun g => H g - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
        * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g')]
    exact r378_hearth_centered (M := M) H
  have hFs : ∑ q ∈ (Finset.filter (fun q : r346_classes M =>
        ∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - ε)
      (Finset.univ : Finset (r346_classes M))),
      ∑ g ∈ r354_fiber q,
        (H g - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g')
    = ((Finset.filter (fun q : r346_classes M =>
        ∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - ε)
      (Finset.univ : Finset (r346_classes M))).card : ℝ)
      * (-((M : ℝ) * ε)) := by
    have hc : ∑ q ∈ (Finset.filter (fun q : r346_classes M =>
          ∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
            * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - ε)
        (Finset.univ : Finset (r346_classes M))),
        ∑ g ∈ r354_fiber q,
          (H g - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
            * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g')
        = ∑ q ∈ (Finset.filter (fun q : r346_classes M =>
          ∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
            * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - ε)
        (Finset.univ : Finset (r346_classes M))), -((M : ℝ) * ε) :=
      Finset.sum_congr rfl
        (fun q hq => r378_faller_sum H ε q (Finset.mem_filter.mp hq).2)
    rw [hc, Finset.sum_const, nsmul_eq_mul]
  have hCs : ∑ q ∈ (Finset.filter (fun q : r346_classes M =>
        ∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - ε)
      (Finset.univ : Finset (r346_classes M)))ᶜ,
      ∑ g ∈ r354_fiber q,
        (H g - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g')
    = (((Finset.filter (fun q : r346_classes M =>
        ∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - ε)
      (Finset.univ : Finset (r346_classes M)))ᶜ).card : ℝ)
      * ((M : ℝ) * ε) := by
    have hc : ∑ q ∈ (Finset.filter (fun q : r346_classes M =>
          ∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
            * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - ε)
        (Finset.univ : Finset (r346_classes M)))ᶜ,
        ∑ g ∈ r354_fiber q,
          (H g - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
            * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g')
        = ∑ q ∈ (Finset.filter (fun q : r346_classes M =>
          ∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
            * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - ε)
        (Finset.univ : Finset (r346_classes M)))ᶜ, (M : ℝ) * ε :=
      Finset.sum_congr rfl (fun q hq => by
        have hnQ : ¬ (∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
            * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - ε) := fun hQ =>
          (Finset.mem_compl.mp hq) (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hQ⟩)
        rcases hsplit q with h | h
        · exact r378_riser_sum H ε q h
        · exact absurd h hnQ)
    rw [hc, Finset.sum_const, nsmul_eq_mul]
  have hSac : ∑ q ∈ (Finset.filter (fun q : r346_classes M =>
        ∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - ε)
      (Finset.univ : Finset (r346_classes M))),
      ∑ g ∈ r354_fiber q,
        (H g - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g')
      + ∑ q ∈ (Finset.filter (fun q : r346_classes M =>
        ∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - ε)
      (Finset.univ : Finset (r346_classes M)))ᶜ,
      ∑ g ∈ r354_fiber q,
        (H g - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g')
      = ∑ q : r346_classes M, ∑ g ∈ r354_fiber q,
        (H g - (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g') :=
    Finset.sum_add_sum_compl _ _
  rw [hFs, hCs, hΦ0] at hSac
  have hA : (((Finset.filter (fun q : r346_classes M =>
        ∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - ε)
      (Finset.univ : Finset (r346_classes M)))ᶜ).card : ℝ)
      * ((M : ℝ) * ε)
    = ((Finset.filter (fun q : r346_classes M =>
        ∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - ε)
      (Finset.univ : Finset (r346_classes M))).card : ℝ)
      * ((M : ℝ) * ε) := by linarith
  have hME : (M : ℝ) * ε ≠ 0 := ne_of_gt (mul_pos hM hε)
  have hcf : (((Finset.filter (fun q : r346_classes M =>
        ∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - ε)
      (Finset.univ : Finset (r346_classes M)))ᶜ).card : ℝ)
    = ((Finset.filter (fun q : r346_classes M =>
        ∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - ε)
      (Finset.univ : Finset (r346_classes M))).card : ℝ) :=
    mul_right_cancel₀ hME hA
  have hkf : ((Finset.filter (fun q : r346_classes M =>
        ∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - ε)
      (Finset.univ : Finset (r346_classes M)))ᶜ).card
    = (Finset.filter (fun q : r346_classes M =>
        ∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - ε)
      (Finset.univ : Finset (r346_classes M))).card := Nat.cast_inj.mp hcf
  rw [← r378_riser_compl H ε hε hsplit] at hkf
  exact hkf

/-! ### 3. Even split -/

theorem r378_even_split {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hsplit : ∀ q : r346_classes M,
      (∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' + ε)
      ∨ (∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - ε)) :
    Fintype.card (r346_classes M)
    = 2 * (Finset.filter (fun q : r346_classes M =>
        ∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' + ε)
      (Finset.univ : Finset (r346_classes M))).card := by
  have hbal := r378_split_balance (M := M) H ε hε hsplit
  have hcompl := r378_riser_compl H ε hε hsplit
  have hcount : (Finset.filter (fun q : r346_classes M =>
        ∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - ε)
      (Finset.univ : Finset (r346_classes M))).card
    + ((Finset.filter (fun q : r346_classes M =>
        ∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - ε)
      (Finset.univ : Finset (r346_classes M)))ᶜ).card
    = Fintype.card (r346_classes M) := by
    have h := Finset.sum_add_sum_compl
      (Finset.filter (fun q : r346_classes M =>
          ∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
            * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - ε)
        (Finset.univ : Finset (r346_classes M)))
      (fun _ : r346_classes M => (1 : ℝ))
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
    rw [← Nat.cast_add] at h
    exact Nat.cast_inj.mp h
  have hRc : (Finset.filter (fun q : r346_classes M =>
        ∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' + ε)
      (Finset.univ : Finset (r346_classes M))).card
    = ((Finset.filter (fun q : r346_classes M =>
        ∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - ε)
      (Finset.univ : Finset (r346_classes M)))ᶜ).card := by
    rw [hcompl]
  omega

end GaugeSplitBalance
end
