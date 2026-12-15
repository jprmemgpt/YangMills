/-
  R365 — THE PAIR WITNESS BOOK
  (THE THIRTY-FOURTH INFINITE-VOLUME STONE).

  1. PAIR FLOOR (§1): `r365_pair_floor_pos`.
  2. WANDERING COUNT (§2): `r365_tail_cert`.
  3. PAIR TAIL BOUND (§3): `r365_pair_tail_card`.
  4. PAIR NEAR FLOOR (§4): `r365_pair_near_card`.
  5. PAIR NEAR SET (§5): `r365_pair_near_nonempty`.
  6. PAIR WITNESS (§6): `r365_pair_witness`.

  Baseline: 849ae05 (R364 GaugeWitness green, 179/179, 0 warnings,
  4/4 notary clean). Target: 180/180.
-/

import YangMills.DualBook.GaugeWitness

noncomputable section
open scoped Classical
namespace GaugePair
open NonabelianWilson TimeReflection WilsonChannel OSAssembly MixedPlane VolumeUniform
open CylinderConsistency CylinderZMod CylinderFraction CylinderPushforward CylinderState
open CylinderFamily CylinderWeight CylinderFlow CylinderSemigroup PlaquetteFlow PlaquetteAction
open PlaquetteStabilizer ConnectivityCut GaugeQuotient GaugeMeasure GaugeProb GaugeLaplace
open GaugeGibbs GaugeFree GaugeUniform GaugeWhole GaugeConditional GaugeKernel GaugeFluctuation
open GaugeVariance GaugeChebyshev GaugeTightness GaugeCardinality GaugeNear GaugeCertainty
open GaugeWitness

/-! ### 0. Group count positivity in ℝ (private support) -/

private theorem r365_cardG_pos {M : ℕ} [NeZero M] :
    (0 : ℝ) < (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ) :=
  Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨0⟩)

/-! ### 1. Pair floor -/

theorem r365_pair_floor_pos {M : ℕ} [NeZero M] (δ₁ δ₂ : ℝ)
    (hsum : δ₁ + δ₂ < 1) :
    (0 : ℝ) < (1 - δ₁ - δ₂)
      * (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ) := by
  have hNG := r365_cardG_pos (M := M)
  have h1 : (0 : ℝ) < 1 - δ₁ - δ₂ := by linarith
  exact mul_pos h1 hNG

/-! ### 2. Wandering count -/

theorem r365_tail_cert {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ)
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (ε δ : ℝ) (hε : 0 < ε)
    (hV : (r350_gexp φ A t (fun q => r354_conditional (fun g => (H g) ^ 2) q
            - (r354_conditional H q) ^ 2)
          + (r350_gexp φ A t (fun q => (r354_conditional H q) ^ 2)
              - (r350_gexp φ A t (fun q => r354_conditional H q)) ^ 2))
        ≤ δ * ε ^ 2) :
    ((r360_tail φ A t H ε).card : ℝ)
      ≤ δ
        * (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ) := by
  have hcomp := Finset.card_add_card_compl (r360_tail φ A t H ε)
  have hcast : ((r360_tail φ A t H ε).card : ℝ)
      + ((r360_tail φ A t H ε)ᶜ.card : ℝ)
      = (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ) := by
    exact_mod_cast hcomp
  have hcert := r363_near_certified φ A t H ε δ hε hV
  have halg : (1 - δ)
        * (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ)
      + δ
        * (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ)
      = (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ) := by
    ring
  linarith

/-! ### 3. Pair tail bound -/

theorem r365_pair_tail_card {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ)
    (H₁ H₂ : ((Fin 4 → ZMod M) → ZMod M) → ℝ)
    (ε₁ ε₂ δ₁ δ₂ : ℝ) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hV₁ : (r350_gexp φ A t (fun q => r354_conditional (fun g => (H₁ g) ^ 2) q
            - (r354_conditional H₁ q) ^ 2)
          + (r350_gexp φ A t (fun q => (r354_conditional H₁ q) ^ 2)
              - (r350_gexp φ A t (fun q => r354_conditional H₁ q)) ^ 2))
        ≤ δ₁ * ε₁ ^ 2)
    (hV₂ : (r350_gexp φ A t (fun q => r354_conditional (fun g => (H₂ g) ^ 2) q
            - (r354_conditional H₂ q) ^ 2)
          + (r350_gexp φ A t (fun q => (r354_conditional H₂ q) ^ 2)
              - (r350_gexp φ A t (fun q => r354_conditional H₂ q)) ^ 2))
        ≤ δ₂ * ε₂ ^ 2) :
    ((r360_tail φ A t H₁ ε₁ ∪ r360_tail φ A t H₂ ε₂).card : ℝ)
      ≤ (δ₁ + δ₂)
        * (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ) := by
  have h₁ := r365_tail_cert φ A t H₁ ε₁ δ₁ hε₁ hV₁
  have h₂ := r365_tail_cert φ A t H₂ ε₂ δ₂ hε₂ hV₂
  have hU := Finset.card_union_le (r360_tail φ A t H₁ ε₁)
    (r360_tail φ A t H₂ ε₂)
  have hUcast : ((r360_tail φ A t H₁ ε₁ ∪ r360_tail φ A t H₂ ε₂).card : ℝ)
      ≤ ((r360_tail φ A t H₁ ε₁).card : ℝ)
          + ((r360_tail φ A t H₂ ε₂).card : ℝ) := by
    exact_mod_cast hU
  have halg : δ₁
        * (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ)
      + δ₂ * (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ)
      = (δ₁ + δ₂)
        * (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ) := by
    ring
  linarith

/-! ### 4. Pair near floor -/

theorem r365_pair_near_card {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ)
    (H₁ H₂ : ((Fin 4 → ZMod M) → ZMod M) → ℝ)
    (ε₁ ε₂ δ₁ δ₂ : ℝ) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hV₁ : (r350_gexp φ A t (fun q => r354_conditional (fun g => (H₁ g) ^ 2) q
            - (r354_conditional H₁ q) ^ 2)
          + (r350_gexp φ A t (fun q => (r354_conditional H₁ q) ^ 2)
              - (r350_gexp φ A t (fun q => r354_conditional H₁ q)) ^ 2))
        ≤ δ₁ * ε₁ ^ 2)
    (hV₂ : (r350_gexp φ A t (fun q => r354_conditional (fun g => (H₂ g) ^ 2) q
            - (r354_conditional H₂ q) ^ 2)
          + (r350_gexp φ A t (fun q => (r354_conditional H₂ q) ^ 2)
              - (r350_gexp φ A t (fun q => r354_conditional H₂ q)) ^ 2))
        ≤ δ₂ * ε₂ ^ 2) :
    (1 - δ₁ - δ₂)
      * (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ)
      ≤ ((r360_tail φ A t H₁ ε₁ ∪ r360_tail φ A t H₂ ε₂)ᶜ.card : ℝ) := by
  have hbound := r365_pair_tail_card φ A t H₁ H₂ ε₁ ε₂ δ₁ δ₂ hε₁ hε₂ hV₁ hV₂
  have hcomp := Finset.card_add_card_compl
    (r360_tail φ A t H₁ ε₁ ∪ r360_tail φ A t H₂ ε₂)
  have hcast : ((r360_tail φ A t H₁ ε₁ ∪ r360_tail φ A t H₂ ε₂).card : ℝ)
      + ((r360_tail φ A t H₁ ε₁ ∪ r360_tail φ A t H₂ ε₂)ᶜ.card : ℝ)
      = (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ) := by
    exact_mod_cast hcomp
  have halg : (1 - δ₁ - δ₂)
        * (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ)
      + (δ₁ + δ₂)
        * (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ)
      = (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ) := by
    ring
  linarith

/-! ### 5. Pair near set -/

theorem r365_pair_near_nonempty {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ)
    (H₁ H₂ : ((Fin 4 → ZMod M) → ZMod M) → ℝ)
    (ε₁ ε₂ δ₁ δ₂ : ℝ) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hsum : δ₁ + δ₂ < 1)
    (hV₁ : (r350_gexp φ A t (fun q => r354_conditional (fun g => (H₁ g) ^ 2) q
            - (r354_conditional H₁ q) ^ 2)
          + (r350_gexp φ A t (fun q => (r354_conditional H₁ q) ^ 2)
              - (r350_gexp φ A t (fun q => r354_conditional H₁ q)) ^ 2))
        ≤ δ₁ * ε₁ ^ 2)
    (hV₂ : (r350_gexp φ A t (fun q => r354_conditional (fun g => (H₂ g) ^ 2) q
            - (r354_conditional H₂ q) ^ 2)
          + (r350_gexp φ A t (fun q => (r354_conditional H₂ q) ^ 2)
              - (r350_gexp φ A t (fun q => r354_conditional H₂ q)) ^ 2))
        ≤ δ₂ * ε₂ ^ 2) :
    (r360_tail φ A t H₁ ε₁ ∪ r360_tail φ A t H₂ ε₂)ᶜ.Nonempty := by
  have hfloor := r365_pair_floor_pos (M := M) δ₁ δ₂ hsum
  have hbound := r365_pair_near_card φ A t H₁ H₂ ε₁ ε₂ δ₁ δ₂ hε₁ hε₂ hV₁ hV₂
  have hpos : (0 : ℝ)
      < ((r360_tail φ A t H₁ ε₁ ∪ r360_tail φ A t H₂ ε₂)ᶜ.card : ℝ) :=
    lt_of_lt_of_le hfloor hbound
  have hcard : (r360_tail φ A t H₁ ε₁ ∪ r360_tail φ A t H₂ ε₂)ᶜ.card ≠ 0 := by
    intro h0
    rw [h0, Nat.cast_zero] at hpos
    exact absurd hpos (lt_irrefl (0 : ℝ))
  exact Finset.card_pos.mp (Nat.pos_of_ne_zero hcard)

/-! ### 6. Pair witness -/

theorem r365_pair_witness {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ)
    (H₁ H₂ : ((Fin 4 → ZMod M) → ZMod M) → ℝ)
    (ε₁ ε₂ δ₁ δ₂ : ℝ) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hsum : δ₁ + δ₂ < 1)
    (hV₁ : (r350_gexp φ A t (fun q => r354_conditional (fun g => (H₁ g) ^ 2) q
            - (r354_conditional H₁ q) ^ 2)
          + (r350_gexp φ A t (fun q => (r354_conditional H₁ q) ^ 2)
              - (r350_gexp φ A t (fun q => r354_conditional H₁ q)) ^ 2))
        ≤ δ₁ * ε₁ ^ 2)
    (hV₂ : (r350_gexp φ A t (fun q => r354_conditional (fun g => (H₂ g) ^ 2) q
            - (r354_conditional H₂ q) ^ 2)
          + (r350_gexp φ A t (fun q => (r354_conditional H₂ q) ^ 2)
              - (r350_gexp φ A t (fun q => r354_conditional H₂ q)) ^ 2))
        ≤ δ₂ * ε₂ ^ 2) :
    ∃ g : (Fin 4 → ZMod M) → ZMod M,
      |H₁ g - r359_wexp φ A t H₁| < ε₁
        ∧ |H₂ g - r359_wexp φ A t H₂| < ε₂ := by
  obtain ⟨g, hg⟩ :=
    r365_pair_near_nonempty φ A t H₁ H₂ ε₁ ε₂ δ₁ δ₂ hε₁ hε₂ hsum hV₁ hV₂
  have hout : g ∉ r360_tail φ A t H₁ ε₁ ∪ r360_tail φ A t H₂ ε₂ :=
    Finset.mem_compl.mp hg
  have h₁ : g ∉ r360_tail φ A t H₁ ε₁ := fun hgin =>
    hout (Finset.mem_union.mpr (Or.inl hgin))
  have h₂ : g ∉ r360_tail φ A t H₂ ε₂ := fun hgin =>
    hout (Finset.mem_union.mpr (Or.inr hgin))
  exact ⟨g,
    lt_of_not_ge ((r360_tail_mem φ A t H₁ ε₁ g).not.mp h₁),
    lt_of_not_ge ((r360_tail_mem φ A t H₂ ε₂ g).not.mp h₂)⟩

end GaugePair
end
