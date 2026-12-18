/-
  R399 — THE CYLINDER INTERSECTION STONE
  (THE SIXTY-EIGHTH INFINITE-VOLUME STONE; 214TH MODULE).

  0. THE INTERSECTION LAW (§0): `r399_cyl_inter`.
  1. THE REFINEMENT DISJOINTNESS (§1): `r399_cyl_disj`.
  2. THE NESTED AGREEMENT (§2): `r399_cyl_inter_nested`.
  3. THE NESTED DISAGREEMENT (§3): `r399_cyl_inter_disagree`.
  4. THE REFINEMENT INSTANCE BOOKKEEPING (§4): `r399_prod_refinement`.

  Baseline: bd30ecc (R398 GaugeCylinderPremeasure green, 213/213, 0 warnings,
  4/4 notary clean). Target: 214/214.
-/

import YangMills.DualBook.GaugeCylinderPremeasure

noncomputable section
open scoped Classical
namespace GaugeCylinderInter
open GaugeThread GaugeCylinderMarginal GaugeCylinderPremeasure

/-! ### 0. The intersection law -/

theorem r399_cyl_inter {L L' M : ℕ} [NeZero L] [NeZero L'] [NeZero M]
    [Fact (L ∣ M)] [Fact (L' ∣ M)]
    (g : ((Fin 4 → ZMod L) → ZMod L)) (g' : ((Fin 4 → ZMod L') → ZMod L')) :
    r398_cyl g ∩ r398_cyl g' =
      ⋃ h : {h0 : ((Fin 4 → ZMod M) → ZMod M) //
          r394_cfgProj (L := L) (L' := M) h0 = g ∧
          r394_cfgProj (L := L') (L' := M) h0 = g'},
        r398_cyl (h : ((Fin 4 → ZMod M) → ZMod M)) := by
  ext t
  simp only [Set.mem_iUnion, Set.mem_inter_iff]
  constructor
  · rintro ⟨hL, hL'⟩
    refine ⟨⟨t.1 M, ⟨?_, ?_⟩⟩, ?_⟩
    · exact (t.2 L M).trans hL
    · exact (t.2 L' M).trans hL'
    · show t.1 M = t.1 M
      rfl
  · rintro ⟨h, hM⟩
    have hM2 : t.1 M = (h : ((Fin 4 → ZMod M) → ZMod M)) := hM
    have h1 := t.2 L M
    have h2 := t.2 L' M
    constructor
    · show t.1 L = g
      calc t.1 L = r394_cfgProj (t.1 M) := h1.symm
        _ = r394_cfgProj (h : ((Fin 4 → ZMod M) → ZMod M)) := by rw [hM2]
        _ = g := h.2.1
    · show t.1 L' = g'
      calc t.1 L' = r394_cfgProj (t.1 M) := h2.symm
        _ = r394_cfgProj (h : ((Fin 4 → ZMod M) → ZMod M)) := by rw [hM2]
        _ = g' := h.2.2

/-! ### 1. The refinement disjointness -/

theorem r399_cyl_disj {L : ℕ} [NeZero L]
    (g g' : ((Fin 4 → ZMod L) → ZMod L)) (h : g ≠ g') :
    Disjoint (r398_cyl g) (r398_cyl g') :=
  Set.disjoint_left.mpr fun _ ht1 ht2 => h (ht1.symm.trans ht2)

/-! ### 2. The nested agreement -/

theorem r399_cyl_inter_nested {L L' : ℕ} [NeZero L] [NeZero L'] [Fact (L ∣ L')]
    (g : ((Fin 4 → ZMod L) → ZMod L)) (g' : ((Fin 4 → ZMod L') → ZMod L'))
    (h : r394_cfgProj (L := L) (L' := L') g' = g) :
    r398_cyl g ∩ r398_cyl g' = r398_cyl g' := by
  ext t
  simp only [Set.mem_inter_iff]
  constructor
  · rintro ⟨_, h2⟩
    exact h2
  · intro ht
    exact ⟨r398_cyl_mono g g' h ht, ht⟩

/-! ### 3. The nested disagreement -/

theorem r399_cyl_inter_disagree {L L' : ℕ} [NeZero L] [NeZero L'] [Fact (L ∣ L')]
    (g : ((Fin 4 → ZMod L) → ZMod L)) (g' : ((Fin 4 → ZMod L') → ZMod L'))
    (h : r394_cfgProj (L := L) (L' := L') g' ≠ g) :
    r398_cyl g ∩ r398_cyl g' = ∅ := by
  ext t
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨h1, h2⟩
  have h1' : t.1 L = g := h1
  have h2' : t.1 L' = g' := h2
  have hp : r394_cfgProj (L := L) (L' := L') (t.1 L') = g :=
    (t.2 L L').trans h1'
  exact h ((congrArg (r394_cfgProj (L := L) (L' := L')) h2'.symm).trans hp)

/-! ### 4. The refinement instance bookkeeping -/

theorem r399_prod_refinement {L L' : ℕ} [NeZero L] [NeZero L'] :
    NeZero (L * L') ∧ Fact (L ∣ L * L') ∧ Fact (L' ∣ L * L') :=
  ⟨⟨fun h =>
      (Nat.mul_eq_zero.mp h).elim
        (fun h1 => absurd h1 (NeZero.ne L))
        (fun h2 => absurd h2 (NeZero.ne L'))⟩,
    ⟨⟨L', rfl⟩⟩,
    ⟨⟨L, Nat.mul_comm L L'⟩⟩⟩

end GaugeCylinderInter
end
