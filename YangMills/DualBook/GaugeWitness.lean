/-
  R364 — THE WITNESS BOOK
  (THE THIRTY-THIRD INFINITE-VOLUME STONE).

  1. POSITIVE FLOOR (§1): `r364_floor_pos`.
  2. INHABITED COUNT (§2): `r364_near_pos`.
  3. NONEMPTY NEAR SET (§3): `r364_near_nonempty`.
  4. CERTIFIED WITNESS (§4): `r364_witness`.

  Baseline: 409aeee (R363 GaugeCertainty green, 178/178, 0 warnings,
  4/4 notary clean). Target: 179/179.
-/

import YangMills.DualBook.GaugeCertainty

noncomputable section
open scoped Classical
namespace GaugeWitness
open NonabelianWilson TimeReflection WilsonChannel OSAssembly MixedPlane VolumeUniform
open CylinderConsistency CylinderZMod CylinderFraction CylinderPushforward CylinderState
open CylinderFamily CylinderWeight CylinderFlow CylinderSemigroup PlaquetteFlow PlaquetteAction
open PlaquetteStabilizer ConnectivityCut GaugeQuotient GaugeMeasure GaugeProb GaugeLaplace
open GaugeGibbs GaugeFree GaugeUniform GaugeWhole GaugeConditional GaugeKernel GaugeFluctuation
open GaugeVariance GaugeChebyshev GaugeTightness GaugeCardinality GaugeNear GaugeCertainty

/-! ### 0. Group count positivity in ℝ (private support) -/

private theorem r364_cardG_pos {M : ℕ} [NeZero M] :
    (0 : ℝ) < (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ) :=
  Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨0⟩)

/-! ### 1. Positive floor -/

theorem r364_floor_pos {M : ℕ} [NeZero M] (δ : ℝ) (hδ : δ < 1) :
    (0 : ℝ) < (1 - δ)
      * (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ) := by
  have hNG := r364_cardG_pos (M := M)
  have h1 : (0 : ℝ) < 1 - δ := sub_pos.mpr hδ
  exact mul_pos h1 hNG

/-! ### 2. Inhabited count -/

theorem r364_near_pos {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ)
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (ε δ : ℝ) (hε : 0 < ε)
    (hδ : δ < 1)
    (hV : (r350_gexp φ A t (fun q => r354_conditional (fun g => (H g) ^ 2) q
            - (r354_conditional H q) ^ 2)
          + (r350_gexp φ A t (fun q => (r354_conditional H q) ^ 2)
              - (r350_gexp φ A t (fun q => r354_conditional H q)) ^ 2))
        ≤ δ * ε ^ 2) :
    (0 : ℝ) < ((r360_tail φ A t H ε)ᶜ.card : ℝ) := by
  have hfloor := r364_floor_pos (M := M) δ hδ
  have hcert := r363_near_certified φ A t H ε δ hε hV
  exact lt_of_lt_of_le hfloor hcert

/-! ### 3. Nonempty near set -/

theorem r364_near_nonempty {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ)
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (ε δ : ℝ) (hε : 0 < ε)
    (hδ : δ < 1)
    (hV : (r350_gexp φ A t (fun q => r354_conditional (fun g => (H g) ^ 2) q
            - (r354_conditional H q) ^ 2)
          + (r350_gexp φ A t (fun q => (r354_conditional H q) ^ 2)
              - (r350_gexp φ A t (fun q => r354_conditional H q)) ^ 2))
        ≤ δ * ε ^ 2) :
    (r360_tail φ A t H ε)ᶜ.Nonempty := by
  have hpos : (0 : ℝ) < ((r360_tail φ A t H ε)ᶜ.card : ℝ) :=
    r364_near_pos φ A t H ε δ hε hδ hV
  have hcard : (r360_tail φ A t H ε)ᶜ.card ≠ 0 := by
    intro h0
    rw [h0, Nat.cast_zero] at hpos
    exact absurd hpos (lt_irrefl (0 : ℝ))
  exact Finset.card_pos.mp (Nat.pos_of_ne_zero hcard)

/-! ### 4. Certified witness -/

theorem r364_witness {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ)
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (ε δ : ℝ) (hε : 0 < ε)
    (hδ : δ < 1)
    (hV : (r350_gexp φ A t (fun q => r354_conditional (fun g => (H g) ^ 2) q
            - (r354_conditional H q) ^ 2)
          + (r350_gexp φ A t (fun q => (r354_conditional H q) ^ 2)
              - (r350_gexp φ A t (fun q => r354_conditional H q)) ^ 2))
        ≤ δ * ε ^ 2) :
    ∃ g : (Fin 4 → ZMod M) → ZMod M,
      |H g - r359_wexp φ A t H| < ε := by
  obtain ⟨g, hg⟩ := r364_near_nonempty φ A t H ε δ hε hδ hV
  refine ⟨g, ?_⟩
  have hout : g ∉ r360_tail φ A t H ε := Finset.mem_compl.mp hg
  exact lt_of_not_ge ((r360_tail_mem φ A t H ε g).not.mp hout)

end GaugeWitness
end
