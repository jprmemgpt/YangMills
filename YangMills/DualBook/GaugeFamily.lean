/-
  R366 — THE FAMILY WITNESS BOOK
  (THE THIRTY-FIFTH INFINITE-VOLUME STONE).

  1. FAMILY FLOOR (§1): `r366_family_floor_pos`.
  2. FAMILY TAIL BOUND (§2): `r366_family_tail_card`.
  3. FAMILY NEAR FLOOR (§3): `r366_family_near_card`.
  4. FAMILY NEAR SET (§4): `r366_family_near_nonempty`.
  5. FAMILY WITNESS (§5): `r366_family_witness`.

  Baseline: 06dbd99 (R365 GaugePair green, 180/180, 0 warnings,
  6/6 notary clean). Target: 181/181.
-/

import YangMills.DualBook.GaugePair

noncomputable section
open scoped Classical
namespace GaugeFamily
open NonabelianWilson TimeReflection WilsonChannel OSAssembly MixedPlane VolumeUniform
open CylinderConsistency CylinderZMod CylinderFraction CylinderPushforward CylinderState
open CylinderFamily CylinderWeight CylinderFlow CylinderSemigroup PlaquetteFlow PlaquetteAction
open PlaquetteStabilizer ConnectivityCut GaugeQuotient GaugeMeasure GaugeProb GaugeLaplace
open GaugeGibbs GaugeFree GaugeUniform GaugeWhole GaugeConditional GaugeKernel GaugeFluctuation
open GaugeVariance GaugeChebyshev GaugeTightness GaugeCardinality GaugeNear GaugeCertainty
open GaugeWitness GaugePair

/-! ### 0. Group count positivity in ℝ (private support) -/

private theorem r366_cardG_pos {M : ℕ} [NeZero M] :
    (0 : ℝ) < (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ) :=
  Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨0⟩)

/-! ### 1. Family floor -/

theorem r366_family_floor_pos {M : ℕ} [NeZero M] {ι : Type*}
    (s : Finset ι) (δ : ι → ℝ)
    (hsum : ∑ i ∈ s, δ i < 1) :
    (0 : ℝ) < (1 - ∑ i ∈ s, δ i)
      * (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ) := by
  have hNG := r366_cardG_pos (M := M)
  have h1 : (0 : ℝ) < 1 - ∑ i ∈ s, δ i := by linarith
  exact mul_pos h1 hNG

/-! ### 2. Family tail bound -/

theorem r366_family_tail_card {M : ℕ} [NeZero M] {ι : Type*}
    (φ : ZMod M → ℝ) (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ)
    (s : Finset ι) (H : ι → ((Fin 4 → ZMod M) → ZMod M) → ℝ)
    (ε δ : ι → ℝ) (hε : ∀ i ∈ s, 0 < ε i)
    (hV : ∀ i ∈ s, (r350_gexp φ A t (fun q => r354_conditional (fun g => (H i g) ^ 2) q
            - (r354_conditional (H i) q) ^ 2)
          + (r350_gexp φ A t (fun q => (r354_conditional (H i) q) ^ 2)
              - (r350_gexp φ A t (fun q => r354_conditional (H i) q)) ^ 2))
        ≤ δ i * (ε i) ^ 2) :
    ((s.biUnion (fun i => r360_tail φ A t (H i) (ε i))).card : ℝ)
      ≤ (∑ i ∈ s, δ i)
        * (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ) := by
  have hU : (s.biUnion (fun i => r360_tail φ A t (H i) (ε i))).card
      ≤ ∑ i ∈ s, (r360_tail φ A t (H i) (ε i)).card :=
    Finset.card_biUnion_le
  have hcast : ((s.biUnion (fun i => r360_tail φ A t (H i) (ε i))).card : ℝ)
      ≤ ∑ i ∈ s, ((r360_tail φ A t (H i) (ε i)).card : ℝ) := by
    exact_mod_cast hU
  have hper : ∑ i ∈ s, ((r360_tail φ A t (H i) (ε i)).card : ℝ)
      ≤ ∑ i ∈ s, δ i
        * (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ) :=
    Finset.sum_le_sum (fun i hi =>
      r365_tail_cert φ A t (H i) (ε i) (δ i) (hε i hi) (hV i hi))
  have hprod : (∑ i ∈ s, δ i)
        * (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ)
      = ∑ i ∈ s, δ i
        * (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ) := by
    rw [Finset.sum_mul]
  linarith

/-! ### 3. Family near floor -/

theorem r366_family_near_card {M : ℕ} [NeZero M] {ι : Type*}
    (φ : ZMod M → ℝ) (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ)
    (s : Finset ι) (H : ι → ((Fin 4 → ZMod M) → ZMod M) → ℝ)
    (ε δ : ι → ℝ) (hε : ∀ i ∈ s, 0 < ε i)
    (hV : ∀ i ∈ s, (r350_gexp φ A t (fun q => r354_conditional (fun g => (H i g) ^ 2) q
            - (r354_conditional (H i) q) ^ 2)
          + (r350_gexp φ A t (fun q => (r354_conditional (H i) q) ^ 2)
              - (r350_gexp φ A t (fun q => r354_conditional (H i) q)) ^ 2))
        ≤ δ i * (ε i) ^ 2) :
    (1 - ∑ i ∈ s, δ i)
      * (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ)
      ≤ ((s.biUnion (fun i => r360_tail φ A t (H i) (ε i)))ᶜ.card : ℝ) := by
  have hbound := r366_family_tail_card φ A t s H ε δ hε hV
  have hcomp := Finset.card_add_card_compl
    (s.biUnion (fun i => r360_tail φ A t (H i) (ε i)))
  have hcast : ((s.biUnion (fun i => r360_tail φ A t (H i) (ε i))).card : ℝ)
      + ((s.biUnion (fun i => r360_tail φ A t (H i) (ε i)))ᶜ.card : ℝ)
      = (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ) := by
    exact_mod_cast hcomp
  have halg : (1 - ∑ i ∈ s, δ i)
        * (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ)
      + (∑ i ∈ s, δ i)
        * (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ)
      = (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ) := by
    ring
  linarith

/-! ### 4. Family near set -/

theorem r366_family_near_nonempty {M : ℕ} [NeZero M] {ι : Type*}
    (φ : ZMod M → ℝ) (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ)
    (s : Finset ι) (H : ι → ((Fin 4 → ZMod M) → ZMod M) → ℝ)
    (ε δ : ι → ℝ) (hε : ∀ i ∈ s, 0 < ε i)
    (hsum : ∑ i ∈ s, δ i < 1)
    (hV : ∀ i ∈ s, (r350_gexp φ A t (fun q => r354_conditional (fun g => (H i g) ^ 2) q
            - (r354_conditional (H i) q) ^ 2)
          + (r350_gexp φ A t (fun q => (r354_conditional (H i) q) ^ 2)
              - (r350_gexp φ A t (fun q => r354_conditional (H i) q)) ^ 2))
        ≤ δ i * (ε i) ^ 2) :
    (s.biUnion (fun i => r360_tail φ A t (H i) (ε i)))ᶜ.Nonempty := by
  have hfloor := r366_family_floor_pos (M := M) s δ hsum
  have hbound := r366_family_near_card φ A t s H ε δ hε hV
  have hpos : (0 : ℝ)
      < ((s.biUnion (fun i => r360_tail φ A t (H i) (ε i)))ᶜ.card : ℝ) :=
    lt_of_lt_of_le hfloor hbound
  have hcard : (s.biUnion (fun i => r360_tail φ A t (H i) (ε i)))ᶜ.card ≠ 0 := by
    intro h0
    rw [h0, Nat.cast_zero] at hpos
    exact absurd hpos (lt_irrefl (0 : ℝ))
  exact Finset.card_pos.mp (Nat.pos_of_ne_zero hcard)

/-! ### 5. Family witness -/

theorem r366_family_witness {M : ℕ} [NeZero M] {ι : Type*}
    (φ : ZMod M → ℝ) (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ)
    (s : Finset ι) (H : ι → ((Fin 4 → ZMod M) → ZMod M) → ℝ)
    (ε δ : ι → ℝ) (hε : ∀ i ∈ s, 0 < ε i)
    (hsum : ∑ i ∈ s, δ i < 1)
    (hV : ∀ i ∈ s, (r350_gexp φ A t (fun q => r354_conditional (fun g => (H i g) ^ 2) q
            - (r354_conditional (H i) q) ^ 2)
          + (r350_gexp φ A t (fun q => (r354_conditional (H i) q) ^ 2)
              - (r350_gexp φ A t (fun q => r354_conditional (H i) q)) ^ 2))
        ≤ δ i * (ε i) ^ 2) :
    ∃ g : (Fin 4 → ZMod M) → ZMod M,
      ∀ i ∈ s, |H i g - r359_wexp φ A t (H i)| < ε i := by
  obtain ⟨g, hg⟩ :=
    r366_family_near_nonempty φ A t s H ε δ hε hsum hV
  have hout : g ∉ s.biUnion (fun i => r360_tail φ A t (H i) (ε i)) :=
    Finset.mem_compl.mp hg
  have htail : ∀ i ∈ s, g ∉ r360_tail φ A t (H i) (ε i) := by
    intro i hi hgin
    exact hout (Finset.mem_biUnion.mpr ⟨i, hi, hgin⟩)
  exact ⟨g, fun i hi =>
    lt_of_not_ge ((r360_tail_mem φ A t (H i) (ε i) g).not.mp (htail i hi))⟩

end GaugeFamily
end
