/-
  R362 — THE NEAR-SET BOOK
  (THE THIRTY-FIRST INFINITE-VOLUME STONE).

  1. DIVIDED COUNTING LAW (§1): `r362_tail_div`.
  2. COMPLEMENT BOOK (§2): `r362_near_card`.
  3. NEAR-SET FLOOR (§3): `r362_near_lower`.

  Baseline: 820412e (R361 GaugeCardinality green, 176/176, 0 warnings,
  2/2 notary clean). Target: 177/177.
-/

import YangMills.DualBook.GaugeCardinality

noncomputable section
open scoped Classical
namespace GaugeNear
open NonabelianWilson TimeReflection WilsonChannel OSAssembly MixedPlane VolumeUniform
open CylinderConsistency CylinderZMod CylinderFraction CylinderPushforward CylinderState
open CylinderFamily CylinderWeight CylinderFlow CylinderSemigroup PlaquetteFlow PlaquetteAction
open PlaquetteStabilizer ConnectivityCut GaugeQuotient GaugeMeasure GaugeProb GaugeLaplace
open GaugeGibbs GaugeFree GaugeUniform GaugeWhole GaugeConditional GaugeKernel GaugeFluctuation
open GaugeVariance GaugeChebyshev GaugeTightness GaugeCardinality

/-! ### 1. Divided counting law: the quotable form -/

/-- THE DIVIDED COUNTING LAW (§1):
`|r360_tail| ≤ (E_t[Var_fiber(H)] + Var_class(γ_· H)) * card G / ε^2`. -/
theorem r362_tail_div {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ)
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (ε : ℝ) (hε : 0 < ε) :
    ((r360_tail φ A t H ε).card : ℝ)
      ≤ (r350_gexp φ A t (fun q => r354_conditional (fun g => (H g) ^ 2) q
            - (r354_conditional H q) ^ 2)
          + (r350_gexp φ A t (fun q => (r354_conditional H q) ^ 2)
              - (r350_gexp φ A t (fun q => r354_conditional H q)) ^ 2))
        * (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ) / ε ^ 2 := by
  have hε2 : 0 < ε ^ 2 := pow_pos hε 2
  have hbook := r361_tail_card φ A t H ε (le_of_lt hε)
  have hstep : ((r360_tail φ A t H ε).card : ℝ) * ε ^ 2
      ≤ (r350_gexp φ A t (fun q => r354_conditional (fun g => (H g) ^ 2) q
            - (r354_conditional H q) ^ 2)
          + (r350_gexp φ A t (fun q => (r354_conditional H q) ^ 2)
              - (r350_gexp φ A t (fun q => r354_conditional H q)) ^ 2))
        * (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ) := by
    rw [mul_comm]
    exact hbook
  exact (le_div_iff₀ hε2).mpr hstep

/-! ### 2. Complement book: the ones who stay -/

/-- THE COMPLEMENT BOOK (§2): `|(r360_tail)ᶜ| = card G - |r360_tail|`. -/
theorem r362_near_card {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ)
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (ε : ℝ) :
    (r360_tail φ A t H ε)ᶜ.card
      = Fintype.card ((Fin 4 → ZMod M) → ZMod M)
          - (r360_tail φ A t H ε).card := by
  have hcomp := Finset.card_add_card_compl (r360_tail φ A t H ε)
  omega

/-! ### 3. Near-set floor: staying count priced from below -/

/-- THE NEAR-SET FLOOR (§3's capstone):
`card G - (E_t[Var_fiber(H)] + Var_class(γ_· H)) * card G / ε^2 ≤ |(r360_tail)ᶜ|`. -/
theorem r362_near_lower {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ)
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (ε : ℝ) (hε : 0 < ε) :
    (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ)
      - (r350_gexp φ A t (fun q => r354_conditional (fun g => (H g) ^ 2) q
            - (r354_conditional H q) ^ 2)
          + (r350_gexp φ A t (fun q => (r354_conditional H q) ^ 2)
              - (r350_gexp φ A t (fun q => r354_conditional H q)) ^ 2))
        * (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ) / ε ^ 2
      ≤ ((r360_tail φ A t H ε)ᶜ.card : ℝ) := by
  have hcomp := Finset.card_add_card_compl (r360_tail φ A t H ε)
  have hcast : ((r360_tail φ A t H ε).card : ℝ)
      + ((r360_tail φ A t H ε)ᶜ.card : ℝ)
      = (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ) := by
    exact_mod_cast hcomp
  have hdiv := r362_tail_div φ A t H ε hε
  linarith

end GaugeNear
end
