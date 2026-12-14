/-
  R348 — THE NORMALIZED PROBABILITY
  (THE SEVENTEENTH INFINITE-VOLUME STONE).

  1. PROBABILITY (§0): `r348_pmf`, `r348_share`, `r348_pmf_empty`,
     `r348_pmf_univ`, `r348_pmf_singleton`, `r348_pmf_union`,
     `r348_pmf_mono`, `r348_pmf_nonneg`, `r348_pmf_le_one`.
  2. EXPECTATION (§1): `r348_exp`, `r348_exp_uniform`, `r348_ensembles`.
  3. CAPSTONE (§2): `r348_toll_per_class`, `r348_toll_normalized`.

  Baseline: 48c8186 (R347 GaugeMeasure green, 162/162, 0 warnings,
  12/12 notary clean). Target: 163/163.
-/

import YangMills.DualBook.GaugeMeasure

noncomputable section
open scoped Classical
namespace GaugeProb
open NonabelianWilson TimeReflection WilsonChannel OSAssembly MixedPlane VolumeUniform
open CylinderConsistency CylinderZMod CylinderFraction CylinderPushforward CylinderState
open CylinderFamily CylinderWeight CylinderFlow CylinderSemigroup PlaquetteFlow PlaquetteAction
open PlaquetteStabilizer ConnectivityCut GaugeQuotient GaugeMeasure

/-! ### 0. The probability: the measure normalized by its own total -/

/-- THE TOTAL IS POSITIVE (private). -/
private theorem r348_total_pos {M : ℕ} [NeZero M] :
    0 < Fintype.card ((Fin 4 → ZMod M) → ZMod M) :=
  Fintype.card_pos_iff.mpr ⟨0⟩

/-- THE SPACE'S COUNT IS NOT ZERO (private): `card Q ≠ 0` in ℝ. -/
private theorem r348_cardQ_ne {M : ℕ} [NeZero M] :
    (Fintype.card (r346_classes M) : ℝ) ≠ 0 := by
  have hQ : Fintype.card (r346_classes M) ≠ 0 := by
    intro hq
    have hG := r348_total_pos (M := M)
    rw [← r346_quotient_card, hq, Nat.zero_mul] at hG
    exact Nat.lt_irrefl 0 hG
  exact Nat.cast_ne_zero.mpr hQ

/-- THE PROBABILITY (§0's new instrument): `P(S) := μ(S) / μ(univ)`. -/
def r348_pmf {M : ℕ} [NeZero M] (S : Finset (r346_classes M)) : ℝ :=
  (r347_measure S : ℝ)
    / (r347_measure (Finset.univ : Finset (r346_classes M)) : ℝ)

/-- THE CROSS-MULTIPLICATION ENGINE (private): `card Q • P(S) = |S|`. -/
private theorem r348_cross {M : ℕ} [NeZero M] (S : Finset (r346_classes M)) :
    (Fintype.card (r346_classes M) : ℝ) * r348_pmf S = (S.card : ℝ) := by
  have hU : (r347_measure (Finset.univ : Finset (r346_classes M)) : ℝ)
      = (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ) := by
    rw [r347_measure_univ]
  have hGne : (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr r348_total_pos)
  simp only [r348_pmf]
  rw [hU, ← mul_div_assoc, div_eq_iff hGne, r347_measure_card,
    ← r346_quotient_card, Nat.cast_mul, Nat.cast_mul]
  ring

/-- THE SHARE (§0's named card): `P(S) = |S| / card Q`. -/
theorem r348_share {M : ℕ} [NeZero M] (S : Finset (r346_classes M)) :
    r348_pmf S
      = (S.card : ℝ) / (Fintype.card (r346_classes M) : ℝ) := by
  have hU : (r347_measure (Finset.univ : Finset (r346_classes M)) : ℝ)
      = (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ) := by
    rw [r347_measure_univ]
  have hGne : (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr r348_total_pos)
  have hMne : (r347_measure (Finset.univ : Finset (r346_classes M)) : ℝ)
      ≠ 0 := by
    rw [hU]
    exact hGne
  simp only [r348_pmf]
  rw [div_eq_div_iff hMne r348_cardQ_ne, r347_measure_card, hU,
    ← r346_quotient_card, Nat.cast_mul, Nat.cast_mul]
  ring

/-- THE EMPTY SET CARRIES NOTHING. -/
theorem r348_pmf_empty {M : ℕ} [NeZero M] :
    r348_pmf (∅ : Finset (r346_classes M)) = 0 := by
  refine mul_left_cancel₀ (r348_cardQ_ne (M := M)) ?_
  rw [r348_cross, Finset.card_empty, Nat.cast_zero, mul_zero]

/-- THE WHOLE SPACE CARRIES ONE (the normalization certificate). -/
theorem r348_pmf_univ {M : ℕ} [NeZero M] :
    r348_pmf (Finset.univ : Finset (r346_classes M)) = 1 := by
  refine mul_left_cancel₀ (r348_cardQ_ne (M := M)) ?_
  rw [r348_cross, Finset.card_univ, mul_one]

/-- EVERY CLASS CARRIES THE SAME PROBABILITY (cross-multiplied). -/
theorem r348_pmf_singleton {M : ℕ} [NeZero M] (q : r346_classes M) :
    (Fintype.card (r346_classes M) : ℝ) * r348_pmf {q} = 1 := by
  rw [r348_cross, Finset.card_singleton, Nat.cast_one]

/-- DISJOINT UNIONS ADD. -/
theorem r348_pmf_union {M : ℕ} [NeZero M] (S T : Finset (r346_classes M))
    (h : Disjoint S T) :
    r348_pmf (S ∪ T) = r348_pmf S + r348_pmf T := by
  refine mul_left_cancel₀ (r348_cardQ_ne (M := M)) ?_
  rw [r348_cross, Finset.card_union_of_disjoint h, Nat.cast_add, mul_add,
    r348_cross, r348_cross]

/-- THE PROBABILITY IS MONOTONE (cross-multiplied). -/
theorem r348_pmf_mono {M : ℕ} [NeZero M] (S T : Finset (r346_classes M))
    (h : S ⊆ T) :
    (Fintype.card (r346_classes M) : ℝ) * r348_pmf S
      ≤ (Fintype.card (r346_classes M) : ℝ) * r348_pmf T := by
  rw [r348_cross, r348_cross]
  exact Nat.cast_le.mpr (Finset.card_le_card h)

/-- THE PROBABILITY IS NONNEGATIVE (cross-multiplied). -/
theorem r348_pmf_nonneg {M : ℕ} [NeZero M] (S : Finset (r346_classes M)) :
    0 ≤ (Fintype.card (r346_classes M) : ℝ) * r348_pmf S := by
  rw [r348_cross]
  exact Nat.cast_nonneg _

/-- THE PROBABILITY IS AT MOST ONE (cross-multiplied). -/
theorem r348_pmf_le_one {M : ℕ} [NeZero M] (S : Finset (r346_classes M)) :
    (Fintype.card (r346_classes M) : ℝ) * r348_pmf S
      ≤ (Fintype.card (r346_classes M) : ℝ) := by
  rw [r348_cross]
  exact Nat.cast_le.mpr (Finset.card_le_univ S)

/-! ### 1. The expectation: the books integrate against the probability -/

/-- THE EXPECTATION (§1's instrument): `E[F] := ∑_q F q * P({q})`. -/
def r348_exp {M : ℕ} [NeZero M] (F : r346_classes M → ℝ) : ℝ :=
  ∑ q : r346_classes M, F q * r348_pmf {q}

/-- THE UNIFORM AVERAGE CARD: `card Q • E[F] = ∑_q F q`. -/
theorem r348_exp_uniform {M : ℕ} [NeZero M] (F : r346_classes M → ℝ) :
    (Fintype.card (r346_classes M) : ℝ) * r348_exp F
      = ∑ q : r346_classes M, F q := by
  simp only [r348_exp]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q (_ : q ∈ Finset.univ) => ?_
  have hsh : (Fintype.card (r346_classes M) : ℝ) * (F q * r348_pmf {q})
      = F q * ((Fintype.card (r346_classes M) : ℝ) * r348_pmf {q}) := by
    ring
  rw [hsh, r348_pmf_singleton, mul_one]

/-- THE TWO ENSEMBLES AGREE (§1's seal): `card G • E[F] = ∑_g F(π g)`. -/
theorem r348_ensembles {M : ℕ} [NeZero M] (F : r346_classes M → ℝ) :
    (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ) * r348_exp F
      = ∑ g : ((Fin 4 → ZMod M) → ZMod M), F (Quotient.mk (r346_setoid M) g) := by
  have hcard : (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ)
      = (Fintype.card (r346_classes M) : ℝ) * (M : ℝ) := by
    rw [← Nat.cast_mul, r346_quotient_card]
  have hsh : (Fintype.card (r346_classes M) : ℝ) * ((M : ℝ) * r348_exp F)
      = (M : ℝ) * ((Fintype.card (r346_classes M) : ℝ) * r348_exp F) := by
    ring
  rw [hcard, mul_assoc, hsh, r348_exp_uniform, r347_pushforward F, nsmul_eq_mul]

/-! ### 2. The capstone: the toll, re-read through the probability -/

/-- THE TOLL PER CLASS (§2's first seal): `card Q • E[state energy] = Z_red`. -/
theorem r348_toll_per_class {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) :
    (Fintype.card (r346_classes M) : ℝ)
      * r348_exp (fun q => r343_faceEnergy φ (r346_state A q))
      = r346_reduced_pf φ A :=
  r348_exp_uniform (fun q => r343_faceEnergy φ (r346_state A q))

/-- THE WHOLE-GROUP SEAL (§2's capstone): `card G • E[state energy] = Z_G`. -/
theorem r348_toll_normalized {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) :
    (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ)
      * r348_exp (fun q => r343_faceEnergy φ (r346_state A q))
      = ∑ g : ((Fin 4 → ZMod M) → ZMod M),
          r343_faceEnergy φ (r343_gauge A g) :=
  (r348_ensembles (fun q => r343_faceEnergy φ (r346_state A q))).trans
    (Finset.sum_congr rfl fun g (_ : g ∈ Finset.univ) => rfl)

end GaugeProb
end
