/-
  R395 — THE PROJECTIVE SYSTEM STONE
  (THE SIXTY-FOURTH INFINITE-VOLUME STONE; 210TH MODULE).

  0. THE CAST IDENTITY (§0): `r395_cast_self`.
  1. THE EMBEDDING IDENTITY (§1): `r395_zmodE_self`.
  2. THE PROJECTION IDENTITY LAW (§2): `r395_cfgProj_id`.
  3. THE CAST COMPOSITION (§3): `r395_cast_comp`.
  4. THE EMBEDDING COMPOSITION (§4): `r395_zmodE_comp`.
  5. THE PROJECTION COMPOSITION LAW (§5): `r395_cfgProj_comp`.
  6. THE CYLINDER MARGINAL LAW (§6): `r395_cyl_marginal`.
  7. THE CYLINDER CONTENT WELL-DEFINEDNESS (§7): `r395_cyl_wellDefined`.

  Baseline: 479b348 (R394 GaugeCylinderMarginal green, 209/209, 0 warnings,
  3/3 notary clean). Target: 210/210.
-/

import YangMills.DualBook.CylinderZMod
import YangMills.DualBook.GaugeCylinderMeasure
import YangMills.DualBook.GaugeCylinderMarginal

noncomputable section
open scoped Classical
namespace GaugeCylinderProjective
open CylinderZMod GaugeCylinderMeasure GaugeCylinderMarginal MeasureTheory

/-! ### 0. The cast identity -/

theorem r395_cast_self {L : ℕ} [NeZero L] [Fact (L ∣ L)] (z : ZMod L) :
    ZMod.cast z = z := by
  rw [← ZMod.natCast_zmod_val z, ZMod.cast_natCast (Fact.out : L ∣ L)]

/-! ### 1. The embedding identity -/

theorem r395_zmodE_self {L : ℕ} [NeZero L] (x : Fin 4 → ZMod L) :
    zmodE (L' := L) x = x := by
  funext k
  exact ZMod.natCast_zmod_val (x k)

/-! ### 2. The projection identity law -/

theorem r395_cfgProj_id {L : ℕ} [NeZero L] [Fact (L ∣ L)] :
    r394_cfgProj (L := L) (L' := L) = id := by
  funext g x
  show ZMod.cast (g (zmodE (L' := L) x)) = g x
  rw [r395_zmodE_self]
  exact r395_cast_self (g x)

/-! ### 3. The cast composition -/

theorem r395_cast_comp {L L' L'' : ℕ} [NeZero L] [NeZero L'] [NeZero L'']
    [Fact (L ∣ L')] [Fact (L' ∣ L'')] [Fact (L ∣ L'')] (w : ZMod L'') :
    (ZMod.cast (ZMod.cast (w : ZMod L'') : ZMod L') : ZMod L)
      = (ZMod.cast (w : ZMod L'') : ZMod L) := by
  rw [← ZMod.natCast_zmod_val w, ZMod.cast_natCast (Fact.out : L' ∣ L''),
      ZMod.cast_natCast (Fact.out : L ∣ L'), ZMod.cast_natCast (Fact.out : L ∣ L'')]

/-! ### 4. The embedding composition -/

theorem r395_zmodE_comp {L L' L'' : ℕ} [NeZero L] [NeZero L'] [NeZero L'']
    [Fact (L ∣ L')] (x : Fin 4 → ZMod L) :
    zmodE (L := L') (L' := L'') (zmodE (L := L) (L' := L') x)
      = zmodE (L := L) (L' := L'') x := by
  have hLL' : L ≤ L' := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne L')) (Fact.out : L ∣ L')
  funext k
  show (((x k).val : ZMod L').val : ZMod L'') = ((x k).val : ZMod L'')
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (ZMod.val_lt (x k)) hLL')]

/-! ### 5. The projection composition law -/

theorem r395_cfgProj_comp {L L' L'' : ℕ} [NeZero L] [NeZero L'] [NeZero L'']
    [Fact (L ∣ L')] [Fact (L' ∣ L'')] [Fact (L ∣ L'')] :
    (r394_cfgProj (L := L) (L' := L')) ∘ (r394_cfgProj (L := L') (L' := L''))
      = r394_cfgProj (L := L) (L' := L'') := by
  funext g'' x
  show (ZMod.cast (ZMod.cast (g'' (zmodE (L := L') (L' := L'')
        (zmodE (L := L) (L' := L') x))) : ZMod L') : ZMod L)
      = (ZMod.cast (g'' (zmodE (L := L) (L' := L'') x)) : ZMod L)
  rw [r395_zmodE_comp (L := L) (L' := L') (L'' := L'') (x := x),
      r395_cast_comp (w := g'' (zmodE (L := L) (L' := L'') x))]

/-! ### 6. The cylinder marginal law -/

theorem r395_cyl_marginal
    (famV : (M : ℕ) → (((Fin 4 → ZMod M) → ZMod M) → ℝ))
    (β : ℝ) {L L' : ℕ} [NeZero L] [NeZero L'] [Fact (L ∣ L')] {c : ℝ}
    [MeasurableSpace ((Fin 4 → ZMod L) → ZMod L)]
    [MeasurableSpace ((Fin 4 → ZMod L') → ZMod L')]
    (hFiber : ∀ g : ((Fin 4 → ZMod L) → ZMod L),
      ∑ g' ∈ Finset.univ.filter (fun g' => r394_cfgProj g' = g),
        Real.exp (-(β * famV L' g')) = c * Real.exp (-(β * famV L g)))
    (hm : Measurable (r394_cfgProj (L := L) (L' := L')))
    {B : Set ((Fin 4 → ZMod L) → ZMod L)} (hB : MeasurableSet B) :
    (r393_pmf famV β L').toMeasure (r394_cfgProj (L := L) (L' := L') ⁻¹' B)
      = (r393_pmf famV β L).toMeasure B := by
  rw [← Measure.map_apply hm hB, r394_gibbs_marginal famV β hm hFiber]

/-! ### 7. The cylinder content well-definedness -/

theorem r395_cyl_wellDefined
    (famV : (M : ℕ) → (((Fin 4 → ZMod M) → ZMod M) → ℝ))
    (β : ℝ) {L L' L'' : ℕ} [NeZero L] [NeZero L'] [NeZero L'']
    [Fact (L ∣ L'')] [Fact (L' ∣ L'')] {c c' : ℝ}
    [MeasurableSpace ((Fin 4 → ZMod L) → ZMod L)]
    [MeasurableSpace ((Fin 4 → ZMod L') → ZMod L')]
    [MeasurableSpace ((Fin 4 → ZMod L'') → ZMod L'')]
    (hFiber : ∀ g : ((Fin 4 → ZMod L) → ZMod L),
      ∑ g' ∈ Finset.univ.filter (fun g' => r394_cfgProj (L := L) (L' := L'') g' = g),
        Real.exp (-(β * famV L'' g')) = c * Real.exp (-(β * famV L g)))
    (hFiber' : ∀ g' : ((Fin 4 → ZMod L') → ZMod L'),
      ∑ g'' ∈ Finset.univ.filter (fun g'' => r394_cfgProj (L := L') (L' := L'') g'' = g'),
        Real.exp (-(β * famV L'' g'')) = c' * Real.exp (-(β * famV L' g')))
    (hm : Measurable (r394_cfgProj (L := L) (L' := L'')))
    (hm' : Measurable (r394_cfgProj (L := L') (L' := L'')))
    {B : Set ((Fin 4 → ZMod L) → ZMod L)} (hB : MeasurableSet B)
    {B' : Set ((Fin 4 → ZMod L') → ZMod L')} (hB' : MeasurableSet B')
    (hEq : (r394_cfgProj (L := L) (L' := L'')) ⁻¹' B
      = (r394_cfgProj (L := L') (L' := L'')) ⁻¹' B') :
    (r393_pmf famV β L).toMeasure B = (r393_pmf famV β L').toMeasure B' := by
  have h1 := r395_cyl_marginal famV β hFiber hm hB
  have h2 := r395_cyl_marginal famV β hFiber' hm' hB'
  rw [← h1, ← h2, hEq]

end GaugeCylinderProjective
end
