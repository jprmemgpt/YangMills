/-
  R363 — THE CERTAINTY BOOK
  (THE THIRTY-SECOND INFINITE-VOLUME STONE).

  1. WANDERING SHARE (§1): `r363_tail_frac`.
  2. STAYING SHARE (§2): `r363_near_frac`.
  3. CERTIFIED SHARE (§3): `r363_near_certified_frac`.
  4. CERTIFIED COUNT (§4): `r363_near_certified`.

  Baseline: cee7e07 (R362 GaugeNear green, 177/177, 0 warnings,
  3/3 notary clean). Target: 178/178.
-/

import YangMills.DualBook.GaugeNear

noncomputable section
open scoped Classical
namespace GaugeCertainty
open NonabelianWilson TimeReflection WilsonChannel OSAssembly MixedPlane VolumeUniform
open CylinderConsistency CylinderZMod CylinderFraction CylinderPushforward CylinderState
open CylinderFamily CylinderWeight CylinderFlow CylinderSemigroup PlaquetteFlow PlaquetteAction
open PlaquetteStabilizer ConnectivityCut GaugeQuotient GaugeMeasure GaugeProb GaugeLaplace
open GaugeGibbs GaugeFree GaugeUniform GaugeWhole GaugeConditional GaugeKernel GaugeFluctuation
open GaugeVariance GaugeChebyshev GaugeTightness GaugeCardinality GaugeNear

/-! ### 0. Group count positivity in ℝ (private support) -/

private theorem r363_cardG_pos {M : ℕ} [NeZero M] :
    (0 : ℝ) < (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ) :=
  Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨0⟩)

/-! ### 1. The wandering share -/

theorem r363_tail_frac {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ)
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (ε : ℝ) (hε : 0 < ε) :
    ((r360_tail φ A t H ε).card : ℝ)
      / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ)
      ≤ (r350_gexp φ A t (fun q => r354_conditional (fun g => (H g) ^ 2) q
            - (r354_conditional H q) ^ 2)
          + (r350_gexp φ A t (fun q => (r354_conditional H q) ^ 2)
              - (r350_gexp φ A t (fun q => r354_conditional H q)) ^ 2)) / ε ^ 2 := by
  have hNG := r363_cardG_pos (M := M)
  have hbook := r362_tail_div φ A t H ε hε
  have halg : ((r350_gexp φ A t (fun q => r354_conditional (fun g => (H g) ^ 2) q
            - (r354_conditional H q) ^ 2)
          + (r350_gexp φ A t (fun q => (r354_conditional H q) ^ 2)
              - (r350_gexp φ A t (fun q => r354_conditional H q)) ^ 2)) / ε ^ 2)
      * (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ)
      = (r350_gexp φ A t (fun q => r354_conditional (fun g => (H g) ^ 2) q
            - (r354_conditional H q) ^ 2)
          + (r350_gexp φ A t (fun q => (r354_conditional H q) ^ 2)
              - (r350_gexp φ A t (fun q => r354_conditional H q)) ^ 2))
        * (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ) / ε ^ 2 := by ring
  rw [div_le_iff₀ hNG, halg]
  exact hbook

/-! ### 2. The staying share -/

theorem r363_near_frac {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ)
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (ε : ℝ) (hε : 0 < ε) :
    (1 : ℝ) - (r350_gexp φ A t (fun q => r354_conditional (fun g => (H g) ^ 2) q
            - (r354_conditional H q) ^ 2)
          + (r350_gexp φ A t (fun q => (r354_conditional H q) ^ 2)
              - (r350_gexp φ A t (fun q => r354_conditional H q)) ^ 2)) / ε ^ 2
      ≤ ((r360_tail φ A t H ε)ᶜ.card : ℝ)
          / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ) := by
  have hNG := r363_cardG_pos (M := M)
  have hlower := r362_near_lower φ A t H ε hε
  have halg : ((1 : ℝ) - (r350_gexp φ A t (fun q => r354_conditional (fun g => (H g) ^ 2) q
            - (r354_conditional H q) ^ 2)
          + (r350_gexp φ A t (fun q => (r354_conditional H q) ^ 2)
              - (r350_gexp φ A t (fun q => r354_conditional H q)) ^ 2)) / ε ^ 2)
      * (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ)
      = (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ)
          - (r350_gexp φ A t (fun q => r354_conditional (fun g => (H g) ^ 2) q
            - (r354_conditional H q) ^ 2)
          + (r350_gexp φ A t (fun q => (r354_conditional H q) ^ 2)
              - (r350_gexp φ A t (fun q => r354_conditional H q)) ^ 2))
        * (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ) / ε ^ 2 := by ring
  rw [le_div_iff₀ hNG, halg]
  exact hlower

/-! ### 3. The certified share -/

theorem r363_near_certified_frac {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ)
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (ε δ : ℝ) (hε : 0 < ε)
    (hV : (r350_gexp φ A t (fun q => r354_conditional (fun g => (H g) ^ 2) q
            - (r354_conditional H q) ^ 2)
          + (r350_gexp φ A t (fun q => (r354_conditional H q) ^ 2)
              - (r350_gexp φ A t (fun q => r354_conditional H q)) ^ 2))
        ≤ δ * ε ^ 2) :
    (1 : ℝ) - δ
      ≤ ((r360_tail φ A t H ε)ᶜ.card : ℝ)
          / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ) := by
  have hε2 : 0 < ε ^ 2 := pow_pos hε 2
  have hfrac : (r350_gexp φ A t (fun q => r354_conditional (fun g => (H g) ^ 2) q
            - (r354_conditional H q) ^ 2)
          + (r350_gexp φ A t (fun q => (r354_conditional H q) ^ 2)
              - (r350_gexp φ A t (fun q => r354_conditional H q)) ^ 2)) / ε ^ 2
      ≤ δ := (div_le_iff₀ hε2).mpr hV
  have hbook := r363_near_frac φ A t H ε hε
  linarith

/-! ### 4. The certified count -/

theorem r363_near_certified {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ)
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (ε δ : ℝ) (hε : 0 < ε)
    (hV : (r350_gexp φ A t (fun q => r354_conditional (fun g => (H g) ^ 2) q
            - (r354_conditional H q) ^ 2)
          + (r350_gexp φ A t (fun q => (r354_conditional H q) ^ 2)
              - (r350_gexp φ A t (fun q => r354_conditional H q)) ^ 2))
        ≤ δ * ε ^ 2) :
    (1 - δ)
      * (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ)
      ≤ ((r360_tail φ A t H ε)ᶜ.card : ℝ) := by
  have hNG := r363_cardG_pos (M := M)
  have hfrac := r363_near_certified_frac φ A t H ε δ hε hV
  exact (le_div_iff₀ hNG).mp hfrac

end GaugeCertainty
end
