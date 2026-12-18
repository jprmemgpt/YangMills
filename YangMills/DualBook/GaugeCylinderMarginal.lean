/-
  R394 — THE GIBBS CONSISTENCY STONE
  (THE SIXTY-THIRD INFINITE-VOLUME STONE; 209TH MODULE).

  0. THE CONFIGURATION CYLINDER PROJECTION (§0): `r394_cfgProj`.
  1. THE RETRACTION-SECTION SURJECTIVITY (§1): `r394_cfgProj_surjective`.
  2. THE GIBBS CONSISTENCY, PMF FORM (§2): `r394_gibbs_consistency`.
  3. THE MARGINAL LAW, MEASURE FORM (§3): `r394_gibbs_marginal`.

  Baseline: dd812e7 (R393 GaugeCylinderMeasure green, 208/208, 0 warnings,
  3/3 notary clean). Target: 209/209.
-/

import YangMills.DualBook.CylinderZMod
import YangMills.DualBook.GaugeCylinderMeasure

noncomputable section
open scoped Classical
namespace GaugeCylinderMarginal
open CylinderZMod GaugeCylinderBox GaugeCylinderMeasure MeasureTheory

/-! ### 0. The configuration cylinder projection -/

def r394_cfgProj {L L' : ℕ} [NeZero L] [NeZero L'] [Fact (L ∣ L')]
    (g' : ((Fin 4 → ZMod L') → ZMod L')) :
    ((Fin 4 → ZMod L) → ZMod L) :=
  fun x => ZMod.cast (g' (zmodE x))

/-! ### 1. The retraction-section surjectivity -/

theorem r394_cfgProj_surjective {L L' : ℕ} [NeZero L] [NeZero L'] [Fact (L ∣ L')] :
    Function.Surjective (@r394_cfgProj L L' _ _ _) := by
  intro g
  refine ⟨fun y => ((g (zmodProj y)).val : ZMod L'), ?_⟩
  funext x
  have h1 : zmodProj (zmodE x : Fin 4 → ZMod L') = x := r334_zmod_retraction x
  show ZMod.cast (((g (zmodProj (zmodE x : Fin 4 → ZMod L'))).val : ZMod L')) = g x
  rw [h1, ZMod.cast_natCast (Fact.out : L ∣ L'), ZMod.natCast_zmod_val]

/-! ### 2. The Gibbs consistency, PMF form -/

theorem r394_gibbs_consistency
    (famV : (M : ℕ) → (((Fin 4 → ZMod M) → ZMod M) → ℝ))
    (β : ℝ) {L L' : ℕ} [NeZero L] [NeZero L'] [Fact (L ∣ L')] {c : ℝ}
    (hFiber : ∀ g : ((Fin 4 → ZMod L) → ZMod L),
      ∑ g' ∈ Finset.univ.filter (fun g' => r394_cfgProj g' = g),
        Real.exp (-(β * famV L' g')) = c * Real.exp (-(β * famV L g))) :
    PMF.map (r394_cfgProj (L := L) (L' := L')) (r393_pmf famV β L')
      = r393_pmf famV β L := by
  have hN : 0 < ∑ g : ((Fin 4 → ZMod L) → ZMod L), Real.exp (-(β * famV L g)) :=
    r392_normalizer_pos famV β L
  have hN' : 0 < ∑ g' : ((Fin 4 → ZMod L') → ZMod L'), Real.exp (-(β * famV L' g')) :=
    r392_normalizer_pos famV β L'
  have hPart : ∑ g' : ((Fin 4 → ZMod L') → ZMod L'), Real.exp (-(β * famV L' g'))
      = ∑ g : ((Fin 4 → ZMod L) → ZMod L),
        ∑ g' ∈ Finset.univ.filter (fun g' => r394_cfgProj g' = g),
          Real.exp (-(β * famV L' g')) := by
    have h1 : ∀ g' : ((Fin 4 → ZMod L') → ZMod L'),
        (∑ g : ((Fin 4 → ZMod L) → ZMod L),
          if r394_cfgProj (L := L) (L' := L') g' = g
            then Real.exp (-(β * famV L' g')) else 0)
          = Real.exp (-(β * famV L' g')) := by
      intro g'
      simp [Finset.sum_ite_eq]
    rw [Finset.sum_congr rfl (fun g' _ => (h1 g').symm), Finset.sum_comm]
    exact Finset.sum_congr rfl (fun g _ => (Finset.sum_filter _ _).symm)
  have hTot : ∑ g' : ((Fin 4 → ZMod L') → ZMod L'), Real.exp (-(β * famV L' g'))
      = c * ∑ g : ((Fin 4 → ZMod L) → ZMod L), Real.exp (-(β * famV L g)) := by
    rw [hPart, Finset.sum_congr rfl (fun g _ => hFiber g), ← Finset.mul_sum]
  have hc : c ≠ 0 := fun h0 => ne_of_gt hN' (by rw [hTot, h0, zero_mul])
  refine PMF.ext fun g => ?_
  have hL : (PMF.map (r394_cfgProj (L := L) (L' := L')) (r393_pmf famV β L')) g
      = ∑ g' ∈ Finset.univ.filter (fun g' => r394_cfgProj g' = g),
          (r393_pmf famV β L') g' := by
    rw [PMF.map_apply, tsum_fintype, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun g' _ => ?_)
    by_cases h : r394_cfgProj (L := L) (L' := L') g' = g
    · simp [h]
    · simp [h, Ne.symm h]
  have hV : ∀ g' : ((Fin 4 → ZMod L') → ZMod L'), (r393_pmf famV β L') g'
      = ENNReal.ofReal (Real.exp (-(β * famV L' g'))
        / ∑ g0 : ((Fin 4 → ZMod L') → ZMod L'), Real.exp (-(β * famV L' g0))) :=
    fun g' => PMF.ofFintype_apply _ _
  rw [hL, Finset.sum_congr rfl (fun g' _ => hV g')]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun g' _ =>
    div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt hN'))]
  rw [← Finset.sum_div, hFiber g, hTot]
  have hCanc : (c * Real.exp (-(β * famV L g)))
      / (c * ∑ g0 : ((Fin 4 → ZMod L) → ZMod L), Real.exp (-(β * famV L g0)))
      = Real.exp (-(β * famV L g))
        / ∑ g0 : ((Fin 4 → ZMod L) → ZMod L), Real.exp (-(β * famV L g0)) := by
    rw [div_eq_div_iff (mul_ne_zero hc (ne_of_gt hN)) (ne_of_gt hN)]
    ring
  rw [hCanc]
  unfold r393_pmf
  rw [PMF.ofFintype_apply]

/-! ### 3. The marginal law, measure form -/

theorem r394_gibbs_marginal
    (famV : (M : ℕ) → (((Fin 4 → ZMod M) → ZMod M) → ℝ))
    (β : ℝ) {L L' : ℕ} [NeZero L] [NeZero L'] [Fact (L ∣ L')] {c : ℝ}
    [MeasurableSpace ((Fin 4 → ZMod L) → ZMod L)]
    [MeasurableSpace ((Fin 4 → ZMod L') → ZMod L')]
    (hm : Measurable (r394_cfgProj (L := L) (L' := L')))
    (hFiber : ∀ g : ((Fin 4 → ZMod L) → ZMod L),
      ∑ g' ∈ Finset.univ.filter (fun g' => r394_cfgProj g' = g),
        Real.exp (-(β * famV L' g')) = c * Real.exp (-(β * famV L g))) :
    Measure.map (r394_cfgProj (L := L) (L' := L'))
        (r393_pmf famV β L').toMeasure
      = (r393_pmf famV β L).toMeasure := by
  rw [PMF.toMeasure_map _ _ hm, r394_gibbs_consistency famV β hFiber]

end GaugeCylinderMarginal
end
