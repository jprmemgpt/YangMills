/-
  R400 — THE CYLINDER ALGEBRA STONE
  (THE SIXTY-NINTH INFINITE-VOLUME STONE; 215TH MODULE; THE MILESTONE 400TH STONE.)

  0. THE FINITE CYLINDER UNION (§0): `r400_cylUnion`.
  1. THE ALGEBRA MASS (§1): `r400_cylMass`.
  2. THE BRIDGE LAW (§2): `r400_mass_cyl`.
  3. THE PRESENTATION-INDEPENDENCE (§3): `r400_mass_refinement`.
  4. THE MEET-MASS LAW (§4): `r400_meet_mass`.
  5. THE DISJOINT ADDITIVITY (§5): `r400_cylUnion_disj`, `r400_mass_disj_union`.

  Baseline: a3ee401 (R399 GaugeCylinderInter green, 214/214, 0 warnings,
  5/5 notary clean). Target: 215/215.
-/

import YangMills.DualBook.GaugeCylinderInter

noncomputable section
open scoped Classical ENNReal
namespace GaugeCylinderAlgebra
open GaugeThread GaugeCylinderMarginal GaugeCylinderMeasure GaugeCylinderPremeasure
  GaugeCylinderInter GaugeCylinderProjective MeasureTheory

/-! ### 0. The finite cylinder union -/

def r400_cylUnion {M : ℕ} [NeZero M]
    (s : Finset ((Fin 4 → ZMod M) → ZMod M)) : Set r397_Thread :=
  ⋃ g ∈ s, r398_cyl g

/-! ### 1. The algebra mass -/

def r400_cylMass
    (famV : (M : ℕ) → (((Fin 4 → ZMod M) → ZMod M) → ℝ))
    (β : ℝ) {M : ℕ} [NeZero M]
    (s : Finset ((Fin 4 → ZMod M) → ZMod M)) : ℝ≥0∞ :=
  ∑ g ∈ s, (r393_pmf famV β M) g

/-! ### 2. The bridge law -/

theorem r400_mass_cyl
    (famV : (M : ℕ) → (((Fin 4 → ZMod M) → ZMod M) → ℝ))
    (β : ℝ) {L : ℕ} [NeZero L] (g : ((Fin 4 → ZMod L) → ZMod L)) :
    r400_cylMass famV β ({g} : Finset ((Fin 4 → ZMod L) → ZMod L))
      = r398_cylMass famV β g := by
  show ∑ g' ∈ ({g} : Finset ((Fin 4 → ZMod L) → ZMod L)),
      (r393_pmf famV β L) g' = (r393_pmf famV β L) g
  rw [Finset.sum_singleton]

/-! ### 3. The presentation-independence -/

theorem r400_mass_refinement
    (famV : (M : ℕ) → (((Fin 4 → ZMod M) → ZMod M) → ℝ))
    (β : ℝ) {M M' : ℕ} [NeZero M] [NeZero M'] [Fact (M ∣ M')] {c : ℝ}
    (hFiber : ∀ m : ((Fin 4 → ZMod M) → ZMod M),
      ∑ k ∈ Finset.univ.filter (fun k => r394_cfgProj (L := M) (L' := M') k = m),
        Real.exp (-(β * famV M' k)) = c * Real.exp (-(β * famV M m)))
    (s : Finset ((Fin 4 → ZMod M) → ZMod M)) :
    r400_cylMass famV β
        (Finset.univ.filter (fun k => r394_cfgProj (L := M) (L' := M') k ∈ s))
      = r400_cylMass famV β s := by
  have hL : ∀ m : ((Fin 4 → ZMod M) → ZMod M),
      (PMF.map (r394_cfgProj (L := M) (L' := M')) (r393_pmf famV β M')) m
        = ∑ k ∈ Finset.univ.filter
            (fun k => r394_cfgProj (L := M) (L' := M') k = m),
            (r393_pmf famV β M') k := by
    intro m
    rw [PMF.map_apply, tsum_fintype, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    by_cases h' : r394_cfgProj (L := M) (L' := M') k = m
    · simp [h']
    · simp [h', Ne.symm h']
  have h := r394_gibbs_consistency famV β hFiber
  have hMaps : ∀ k ∈ Finset.univ.filter
      (fun k => r394_cfgProj (L := M) (L' := M') k ∈ s),
      r394_cfgProj (L := M) (L' := M') k ∈ s := by
    intro k hk
    exact (Finset.mem_filter.mp hk).2
  have hfilEq : ∀ m ∈ s,
      (Finset.univ.filter (fun k => r394_cfgProj (L := M) (L' := M') k = m))
        = (Finset.univ.filter (fun k => r394_cfgProj (L := M) (L' := M') k ∈ s)).filter
            (fun k => r394_cfgProj (L := M) (L' := M') k = m) := by
    intro m hm
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      refine ⟨?_, h⟩
      rw [h]
      exact hm
    · intro hk
      exact hk.2
  show ∑ k ∈ Finset.univ.filter (fun k => r394_cfgProj (L := M) (L' := M') k ∈ s),
      (r393_pmf famV β M') k = ∑ m ∈ s, (r393_pmf famV β M) m
  calc ∑ k ∈ Finset.univ.filter (fun k => r394_cfgProj (L := M) (L' := M') k ∈ s),
          (r393_pmf famV β M') k
      = ∑ m ∈ s, ∑ k ∈ (Finset.univ.filter
            (fun k => r394_cfgProj (L := M) (L' := M') k ∈ s)).filter
            (fun k => r394_cfgProj (L := M) (L' := M') k = m),
            (r393_pmf famV β M') k :=
        (Finset.sum_fiberwise_of_maps_to hMaps
          (fun k => (r393_pmf famV β M') k)).symm
    _ = ∑ m ∈ s, ∑ k ∈ Finset.univ.filter
            (fun k => r394_cfgProj (L := M) (L' := M') k = m),
            (r393_pmf famV β M') k :=
        Finset.sum_congr rfl (fun m hm => by rw [← hfilEq m hm])
    _ = ∑ m ∈ s, (PMF.map (r394_cfgProj (L := M) (L' := M'))
          (r393_pmf famV β M')) m :=
        Finset.sum_congr rfl (fun m _ => (hL m).symm)
    _ = ∑ m ∈ s, (r393_pmf famV β M) m :=
        Finset.sum_congr rfl (fun m _ =>
          congrArg (fun p : PMF ((Fin 4 → ZMod M) → ZMod M) => p m) h)

/-! ### 4. The meet-mass law -/

theorem r400_meet_mass
    (famV : (M : ℕ) → (((Fin 4 → ZMod M) → ZMod M) → ℝ))
    (β : ℝ) {L L' M M' : ℕ} [NeZero L] [NeZero L'] [NeZero M] [NeZero M']
    [Fact (L ∣ M)] [Fact (L' ∣ M)] [Fact (M ∣ M')]
    [Fact (L ∣ M')] [Fact (L' ∣ M')] {c : ℝ}
    (hFiber : ∀ m : ((Fin 4 → ZMod M) → ZMod M),
      ∑ k ∈ Finset.univ.filter (fun k => r394_cfgProj (L := M) (L' := M') k = m),
        Real.exp (-(β * famV M' k)) = c * Real.exp (-(β * famV M m)))
    (g : ((Fin 4 → ZMod L) → ZMod L)) (g' : ((Fin 4 → ZMod L') → ZMod L')) :
    r400_cylMass famV β (Finset.univ.filter (fun k =>
        r394_cfgProj (L := L) (L' := M') k = g ∧
        r394_cfgProj (L := L') (L' := M') k = g'))
      = r400_cylMass famV β (Finset.univ.filter (fun h =>
          r394_cfgProj (L := L) (L' := M) h = g ∧
          r394_cfgProj (L := L') (L' := M) h = g')) := by
  have hc1 : ∀ k : ((Fin 4 → ZMod M') → ZMod M'),
      r394_cfgProj (L := L) (L' := M) (r394_cfgProj (L := M) (L' := M') k)
        = r394_cfgProj (L := L) (L' := M') k :=
    fun k => congrFun r395_cfgProj_comp k
  have hc2 : ∀ k : ((Fin 4 → ZMod M') → ZMod M'),
      r394_cfgProj (L := L') (L' := M) (r394_cfgProj (L := M) (L' := M') k)
        = r394_cfgProj (L := L') (L' := M') k :=
    fun k => congrFun r395_cfgProj_comp k
  have hfil :
      (Finset.univ.filter (fun k =>
          r394_cfgProj (L := L) (L' := M') k = g ∧
          r394_cfgProj (L := L') (L' := M') k = g'))
        = Finset.univ.filter (fun k =>
            r394_cfgProj (L := M) (L' := M') k ∈ Finset.univ.filter (fun h =>
              r394_cfgProj (L := L) (L' := M) h = g ∧
              r394_cfgProj (L := L') (L' := M) h = g')) := by
    ext k
    constructor
    · intro hk
      have h1 := (Finset.mem_filter.mp hk).2.1
      have h2 := (Finset.mem_filter.mp hk).2.2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hc1 k, hc2 k]
      exact ⟨h1, h2⟩
    · intro hk
      have hS := (Finset.mem_filter.mp hk).2
      have h1 := (Finset.mem_filter.mp hS).2.1
      have h2 := (Finset.mem_filter.mp hS).2.2
      rw [hc1 k] at h1
      rw [hc2 k] at h2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨h1, h2⟩⟩
  rw [hfil]
  exact r400_mass_refinement famV β hFiber (Finset.univ.filter (fun h =>
    r394_cfgProj (L := L) (L' := M) h = g ∧
    r394_cfgProj (L := L') (L' := M) h = g'))

/-! ### 5. The disjoint additivity -/

theorem r400_cylUnion_disj {M : ℕ} [NeZero M]
    (s t : Finset ((Fin 4 → ZMod M) → ZMod M)) (h : Disjoint s t) :
    Disjoint (r400_cylUnion s) (r400_cylUnion t) :=
  Set.disjoint_left.mpr fun x hx1 hx2 => by
    simp only [r400_cylUnion, Set.mem_iUnion] at hx1 hx2
    obtain ⟨g, hg, hxg⟩ := hx1
    obtain ⟨g', hg', hxg'⟩ := hx2
    refine Set.disjoint_left.mp (r399_cyl_disj g g' ?_) hxg hxg'
    intro heq
    have hg2 : g ∈ t := by
      rw [heq]
      exact hg'
    exact Finset.disjoint_left.mp h hg hg2

theorem r400_mass_disj_union
    (famV : (M : ℕ) → (((Fin 4 → ZMod M) → ZMod M) → ℝ))
    (β : ℝ) {M : ℕ} [NeZero M]
    (s t : Finset ((Fin 4 → ZMod M) → ZMod M)) (h : Disjoint s t) :
    r400_cylMass famV β (s ∪ t)
      = r400_cylMass famV β s + r400_cylMass famV β t := by
  show ∑ g ∈ s ∪ t, (r393_pmf famV β M) g
      = ∑ g ∈ s, (r393_pmf famV β M) g + ∑ g ∈ t, (r393_pmf famV β M) g
  exact Finset.sum_union h

end GaugeCylinderAlgebra
end
