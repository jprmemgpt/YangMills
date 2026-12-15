/-
  R361 — THE CARDINALITY BOOK
  (THE THIRTIETH INFINITE-VOLUME STONE).

  1. TAIL-MASS CARD (§1): `r361_tail_mass`.
  2. CARDINALITY BOOK (§2): `r361_tail_card`.

  Baseline: 946c7dd (R360 GaugeTightness green, 175/175, 0 warnings,
  4/4 notary clean). Target: 176/176.
-/

import YangMills.DualBook.GaugeTightness

noncomputable section
open scoped Classical
namespace GaugeCardinality
open NonabelianWilson TimeReflection WilsonChannel OSAssembly MixedPlane VolumeUniform
open CylinderConsistency CylinderZMod CylinderFraction CylinderPushforward CylinderState
open CylinderFamily CylinderWeight CylinderFlow CylinderSemigroup PlaquetteFlow PlaquetteAction
open PlaquetteStabilizer ConnectivityCut GaugeQuotient GaugeMeasure GaugeProb GaugeLaplace
open GaugeGibbs GaugeFree GaugeUniform GaugeWhole GaugeConditional GaugeKernel GaugeFluctuation
open GaugeVariance GaugeChebyshev GaugeTightness

/-! ### 0. Group count positivity in ℝ (private support) -/

/-- THE GROUP COUNT IS POSITIVE IN ℝ (private). -/
private theorem r361_cardG_pos {M : ℕ} [NeZero M] :
    (0 : ℝ) < (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ) :=
  Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨0⟩)

/-! ### 1. Tail-mass card: bridge to the counting book -/

/-- THE TAIL-MASS CARD (§1):
`∑_{g ∈ r360_tail} w_t(g) = |r360_tail| / card G`. -/
theorem r361_tail_mass {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ)
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (ε : ℝ) :
    ∑ g ∈ r360_tail φ A t H ε, r353_gibbs_whole φ A t g
      = ((r360_tail φ A t H ε).card : ℝ)
          / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ) := by
  have hU : ∀ g ∈ r360_tail φ A t H ε,
      r353_gibbs_whole φ A t g
        = (1 : ℝ) / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ) * (1 : ℝ) := by
    intro g _
    rw [r353_gibbs_whole_uniform, mul_one]
  rw [Finset.sum_congr rfl hU, ← Finset.mul_sum, Finset.sum_const,
    nsmul_eq_mul, mul_one, one_div, ← div_eq_inv_mul]

/-! ### 2. Cardinality book: counting form of the Chebyshev budget -/

/-- THE CARDINALITY BOOK (§2's capstone):
`ε^2 * |r360_tail| ≤ (E_t[Var_fiber(H)] + Var_class(γ_· H)) * card G`. -/
theorem r361_tail_card {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ)
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (ε : ℝ) (hε : 0 ≤ ε) :
    ε ^ 2 * ((r360_tail φ A t H ε).card : ℝ)
      ≤ (r350_gexp φ A t (fun q => r354_conditional (fun g => (H g) ^ 2) q
            - (r354_conditional H q) ^ 2)
          + (r350_gexp φ A t (fun q => (r354_conditional H q) ^ 2)
              - (r350_gexp φ A t (fun q => r354_conditional H q)) ^ 2))
        * (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ) := by
  have hN : (0 : ℝ) < (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ) :=
    r361_cardG_pos (M := M)
  have hsplit := r360_tail_chebyshev_split φ A t H ε hε
  rw [r361_tail_mass φ A t H ε] at hsplit
  have hstep : ε ^ 2 * (((r360_tail φ A t H ε).card : ℝ)
          / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
        * (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ)
      ≤ (r350_gexp φ A t (fun q => r354_conditional (fun g => (H g) ^ 2) q
            - (r354_conditional H q) ^ 2)
          + (r350_gexp φ A t (fun q => (r354_conditional H q) ^ 2)
              - (r350_gexp φ A t (fun q => r354_conditional H q)) ^ 2))
        * (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ) :=
    mul_le_mul_of_nonneg_right hsplit (le_of_lt hN)
  have hcancel : ε ^ 2 * (((r360_tail φ A t H ε).card : ℝ)
          / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ))
        * (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ)
      = ε ^ 2 * ((r360_tail φ A t H ε).card : ℝ) := by
    rw [mul_assoc, div_mul_cancel₀ _ (ne_of_gt hN)]
  linarith [hstep, hcancel]

end GaugeCardinality
end
