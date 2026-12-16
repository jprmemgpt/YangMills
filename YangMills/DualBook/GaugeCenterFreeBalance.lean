/-
  R379 — THE CENTER-FREE BALANCE
  (THE FORTY-EIGHTH INFINITE-VOLUME STONE).

  1. OFF-CENTER BOOK (§1): `r379_offcenter_book`.
  2. CENSUS SLOPE (§2): `r379_census_slope`.
  3. OFF-CENTER PRICE (§3): `r379_offcenter_price`.
  4. EPS-MOMENT (§4): `r379_eps_moment`.

  Baseline: 764d300 (R378 GaugeSplitBalance green, 193/193, 0 warnings,
  3/3 notary clean). Target: 194/194.
-/

import YangMills.DualBook.GaugeSplitBalance

noncomputable section
open scoped Classical
namespace GaugeCenterFreeBalance
open NonabelianWilson TimeReflection WilsonChannel OSAssembly MixedPlane VolumeUniform
open CylinderConsistency CylinderZMod CylinderFraction CylinderPushforward CylinderState
open CylinderFamily CylinderWeight CylinderFlow CylinderSemigroup PlaquetteFlow PlaquetteAction
open PlaquetteStabilizer ConnectivityCut GaugeQuotient GaugeMeasure GaugeProb GaugeLaplace
open GaugeGibbs GaugeFree GaugeUniform GaugeWhole GaugeConditional GaugeKernel GaugeFluctuation
open GaugeVariance GaugeChebyshev GaugeTightness GaugeCardinality GaugeNear GaugeCertainty
open GaugeWitness GaugePair GaugeFamily GaugeFiber GaugeCoupling GaugeMean GaugeMeanTail
open GaugeCompensation GaugeCompSquares GaugeShortRiser GaugeFilteredRiser GaugeCountBound
open GaugeDeviationCensus GaugeCensusTightness GaugeSplitBalance

/-! ### 0. Private supports -/

private theorem r379_gauge_card_pos {M : ℕ} [NeZero M] :
    (0 : ℝ) < (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ) :=
  Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨fun _ => 1⟩)

private theorem r379_riser_sum_c {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (ε c : ℝ)
    (q : r346_classes M)
    (hP : ∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' + ε) :
    ∑ g ∈ r354_fiber q, (H g - c)
    = (M : ℝ) * ((1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
        * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' + ε - c) := by
  have hc : ∑ g ∈ r354_fiber q, (H g - c)
      = ∑ g ∈ r354_fiber q, ((1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
        * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' + ε - c) :=
    Finset.sum_congr rfl (fun g hg => by rw [hP g hg])
  rw [hc, Finset.sum_const, r354_fiber_card q, nsmul_eq_mul]

private theorem r379_faller_sum_c {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (ε c : ℝ)
    (q : r346_classes M)
    (hQ : ∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - ε) :
    ∑ g ∈ r354_fiber q, (H g - c)
    = (M : ℝ) * ((1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
        * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - ε - c) := by
  have hc : ∑ g ∈ r354_fiber q, (H g - c)
      = ∑ g ∈ r354_fiber q, ((1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
        * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - ε - c) :=
    Finset.sum_congr rfl (fun g hg => by rw [hQ g hg])
  rw [hc, Finset.sum_const, r354_fiber_card q, nsmul_eq_mul]

private theorem r379_riser_compl {M : ℕ} [NeZero M]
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

/-! ### 1. Off-center book -/

theorem r379_offcenter_book {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (c : ℝ) :
    ∑ g : ((Fin 4 → ZMod M) → ZMod M),
      (H g - c)
    = (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ)
      * ((1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
        * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - c) := by
  have hN : ((Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ)) ≠ 0 :=
    ne_of_gt (r379_gauge_card_pos (M := M))
  have h1 : ∑ g : ((Fin 4 → ZMod M) → ZMod M),
      (H g - c)
      = ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g
        - ∑ g : ((Fin 4 → ZMod M) → ZMod M), c :=
    Finset.sum_sub_distrib _ _
  have h2 : ∑ g : ((Fin 4 → ZMod M) → ZMod M), c
      = (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ) * c := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h3 : (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ)
      * ((1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
        * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - c)
      = (∑ g : ((Fin 4 → ZMod M) → ZMod M), H g)
        - (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ) * c := by
    rw [mul_sub, one_div, ← mul_assoc, mul_inv_cancel₀ hN, one_mul]
  rw [h1, h2, h3]

/-! ### 2. Census slope -/

theorem r379_census_slope {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (c₁ c₂ : ℝ) :
    (∑ g : ((Fin 4 → ZMod M) → ZMod M), (H g - c₁))
      - (∑ g : ((Fin 4 → ZMod M) → ZMod M), (H g - c₂))
    = (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ) * (c₂ - c₁) := by
  have hN : ((Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ)) ≠ 0 :=
    ne_of_gt (r379_gauge_card_pos (M := M))
  have h1 := r379_offcenter_book (M := M) H c₁
  have h2 := r379_offcenter_book (M := M) H c₂
  rw [mul_sub, one_div, ← mul_assoc, mul_inv_cancel₀ hN, one_mul] at h1 h2
  rw [mul_sub]
  linarith

/-! ### 3. Off-center price -/

theorem r379_offcenter_price {M : ℕ} [NeZero M]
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
        * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' + ε - c))
    + ((Finset.filter (fun q : r346_classes M =>
        ∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - ε)
      (Finset.univ : Finset (r346_classes M))).card : ℝ)
      * ((M : ℝ) * ((1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
        * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - ε - c))
    = (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ)
      * ((1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
        * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - c) := by
  have hΦ0 : ∑ q : r346_classes M, ∑ g ∈ r354_fiber q, (H g - c)
      = (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ)
      * ((1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
        * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - c) := by
    rw [r368_fiber_partition (fun g => H g - c)]
    exact r379_offcenter_book (M := M) H c
  have hFs : ∑ q ∈ (Finset.filter (fun q : r346_classes M =>
        ∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - ε)
      (Finset.univ : Finset (r346_classes M))),
      ∑ g ∈ r354_fiber q, (H g - c)
    = ((Finset.filter (fun q : r346_classes M =>
        ∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - ε)
      (Finset.univ : Finset (r346_classes M))).card : ℝ)
      * ((M : ℝ) * ((1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
        * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - ε - c)) := by
    have hc : ∑ q ∈ (Finset.filter (fun q : r346_classes M =>
          ∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
            * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - ε)
        (Finset.univ : Finset (r346_classes M))),
        ∑ g ∈ r354_fiber q, (H g - c)
        = ∑ q ∈ (Finset.filter (fun q : r346_classes M =>
          ∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
            * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - ε)
        (Finset.univ : Finset (r346_classes M))),
        ((M : ℝ) * ((1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - ε - c)) :=
      Finset.sum_congr rfl
        (fun q hq => r379_faller_sum_c H ε c q (Finset.mem_filter.mp hq).2)
    rw [hc, Finset.sum_const, nsmul_eq_mul]
  have hCs : ∑ q ∈ (Finset.filter (fun q : r346_classes M =>
        ∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - ε)
      (Finset.univ : Finset (r346_classes M)))ᶜ,
      ∑ g ∈ r354_fiber q, (H g - c)
    = (((Finset.filter (fun q : r346_classes M =>
        ∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - ε)
      (Finset.univ : Finset (r346_classes M)))ᶜ).card : ℝ)
      * ((M : ℝ) * ((1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
        * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' + ε - c)) := by
    have hc : ∑ q ∈ (Finset.filter (fun q : r346_classes M =>
          ∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
            * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - ε)
        (Finset.univ : Finset (r346_classes M)))ᶜ,
        ∑ g ∈ r354_fiber q, (H g - c)
        = ∑ q ∈ (Finset.filter (fun q : r346_classes M =>
          ∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
            * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - ε)
        (Finset.univ : Finset (r346_classes M)))ᶜ,
        ((M : ℝ) * ((1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' + ε - c)) :=
      Finset.sum_congr rfl (fun q hq => by
        have hnQ : ¬ (∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
            * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - ε) := fun hQ =>
          (Finset.mem_compl.mp hq) (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hQ⟩)
        rcases hsplit q with h | h
        · exact r379_riser_sum_c H ε c q h
        · exact absurd h hnQ)
    rw [hc, Finset.sum_const, nsmul_eq_mul]
  have hSac : (∑ q ∈ (Finset.filter (fun q : r346_classes M =>
        ∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - ε)
      (Finset.univ : Finset (r346_classes M))),
      ∑ g ∈ r354_fiber q, (H g - c))
      + (∑ q ∈ (Finset.filter (fun q : r346_classes M =>
        ∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - ε)
      (Finset.univ : Finset (r346_classes M)))ᶜ,
      ∑ g ∈ r354_fiber q, (H g - c))
      = ∑ q : r346_classes M, ∑ g ∈ r354_fiber q, (H g - c) :=
    Finset.sum_add_sum_compl _ _
  rw [hFs, hCs, hΦ0] at hSac
  rw [← r379_riser_compl H ε hε hsplit] at hSac
  linarith [hSac]

/-! ### 4. Eps-moment -/

theorem r379_eps_moment {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hsplit : ∀ q : r346_classes M,
      (∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' + ε)
      ∨ (∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - ε)) :
    ((Finset.filter (fun q : r346_classes M =>
        ∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' + ε)
      (Finset.univ : Finset (r346_classes M))).card : ℝ)
      * ((M : ℝ) * ε)
    + ((Finset.filter (fun q : r346_classes M =>
        ∀ g ∈ r354_fiber q, H g = (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - ε)
      (Finset.univ : Finset (r346_classes M))).card : ℝ)
      * (-((M : ℝ) * ε))
    = 0 := by
  have h3 := r379_offcenter_price (M := M) H ε hε hsplit
    ((1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
      * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g')
  have e1 : ((1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
        * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' + ε
        - ((1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g')) = ε := by ring
  have e2 : ((1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
        * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g' - ε
        - ((1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g')) = -ε := by ring
  have e3 : (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ)
      * ((1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
        * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g'
        - ((1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
          * ∑ g' : ((Fin 4 → ZMod M) → ZMod M), H g')) = 0 := by ring
  have e4 : ((M : ℝ)) * (-ε) = -((M : ℝ) * ε) := by ring
  rw [e1, e2, e3, e4] at h3
  exact h3

end GaugeCenterFreeBalance
end
