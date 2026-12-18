/-
  R398 — THE CYLINDER PREMEASURE STONE
  (THE SIXTY-SEVENTH INFINITE-VOLUME STONE; 213TH MODULE).

  0. THE CYLINDER EVENT (§0): `r398_cyl`.
  1. THE NESTING LAW (§1): `r398_cyl_mono`.
  2. THE FIBER COVER (§2): `r398_cyl_cover`.
  3. THE COMPLEMENT LAW (§3): `r398_cyl_compl`.
  4. THE CYLINDER MASS (§4): `r398_cylMass`.
  5. THE KOLMOGOROV CONDITION (§5): `r398_cyl_consistency`.

  Baseline: 883afca (R397 GaugeThread green, 212/212, 0 warnings,
  5/5 notary clean). Target: 213/213.
-/

import YangMills.DualBook.GaugeThread

noncomputable section
open scoped Classical ENNReal
namespace GaugeCylinderPremeasure
open GaugeThread GaugeCylinderMarginal GaugeCylinderMeasure MeasureTheory

/-! ### 0. The cylinder event -/

def r398_cyl {L : ℕ} [NeZero L] (g : ((Fin 4 → ZMod L) → ZMod L)) :
    Set r397_Thread :=
  {t : r397_Thread | t.1 L = g}

/-! ### 1. The nesting law -/

theorem r398_cyl_mono {L L' : ℕ} [NeZero L] [NeZero L'] [Fact (L ∣ L')]
    (g : ((Fin 4 → ZMod L) → ZMod L)) (g' : ((Fin 4 → ZMod L') → ZMod L'))
    (hproj : r394_cfgProj (L := L) (L' := L') g' = g) :
    r398_cyl g' ⊆ r398_cyl g := by
  intro t ht
  change t.1 L' = g' at ht
  have hc := t.2 L L'
  show t.1 L = g
  calc t.1 L = r394_cfgProj (t.1 L') := hc.symm
    _ = r394_cfgProj g' := by rw [ht]
    _ = g := hproj

/-! ### 2. The fiber cover -/

theorem r398_cyl_cover {L L' : ℕ} [NeZero L] [NeZero L'] [Fact (L ∣ L')]
    (g : ((Fin 4 → ZMod L) → ZMod L)) :
    r398_cyl g = ⋃ g' : {g0 : ((Fin 4 → ZMod L') → ZMod L') //
        r394_cfgProj (L := L) (L' := L') g0 = g},
      r398_cyl (g' : ((Fin 4 → ZMod L') → ZMod L')) := by
  ext t
  simp only [Set.mem_iUnion]
  constructor
  · intro hmem
    have hmemL : t.1 L = g := hmem
    refine ⟨⟨t.1 L', ?_⟩, ?_⟩
    · rw [← hmemL]
      exact t.2 L L'
    · show t.1 L' = t.1 L'
      rfl
  · rintro ⟨g', hg'⟩
    have hc := t.2 L L'
    have hg2 : t.1 L' = (g' : ((Fin 4 → ZMod L') → ZMod L')) := hg'
    show t.1 L = g
    calc t.1 L = r394_cfgProj (t.1 L') := hc.symm
      _ = r394_cfgProj (g' : ((Fin 4 → ZMod L') → ZMod L')) := by rw [hg2]
      _ = g := g'.2

/-! ### 3. The complement law -/

theorem r398_cyl_compl {L : ℕ} [NeZero L] (g : ((Fin 4 → ZMod L) → ZMod L)) :
    (r398_cyl g)ᶜ = ⋃ g' : {g0 : ((Fin 4 → ZMod L) → ZMod L) // g0 ≠ g},
      r398_cyl (g' : ((Fin 4 → ZMod L) → ZMod L)) := by
  ext t
  simp only [Set.mem_iUnion, Set.mem_compl_iff]
  constructor
  · intro hne
    refine ⟨⟨t.1 L, hne⟩, ?_⟩
    show t.1 L = t.1 L
    rfl
  · rintro ⟨g', hg'⟩
    have hg2 : t.1 L = (g' : ((Fin 4 → ZMod L) → ZMod L)) := hg'
    exact fun h => g'.2 (hg2.symm.trans h)

/-! ### 4. The cylinder mass -/

def r398_cylMass
    (famV : (M : ℕ) → (((Fin 4 → ZMod M) → ZMod M) → ℝ))
    (β : ℝ) {L : ℕ} [NeZero L] (g : ((Fin 4 → ZMod L) → ZMod L)) :
    ℝ≥0∞ :=
  (r393_pmf famV β L) g

/-! ### 5. The Kolmogorov condition -/

theorem r398_cyl_consistency
    (famV : (M : ℕ) → (((Fin 4 → ZMod M) → ZMod M) → ℝ))
    (β : ℝ) {L L' : ℕ} [NeZero L] [NeZero L'] [Fact (L ∣ L')] {c : ℝ}
    (hFiber : ∀ g : ((Fin 4 → ZMod L) → ZMod L),
      ∑ g' ∈ Finset.univ.filter (fun g' => r394_cfgProj (L := L) (L' := L') g' = g),
        Real.exp (-(β * famV L' g')) = c * Real.exp (-(β * famV L g)))
    (g : ((Fin 4 → ZMod L) → ZMod L)) :
    r398_cylMass famV β g
      = ∑ g' ∈ Finset.univ.filter (fun g' => r394_cfgProj (L := L) (L' := L') g' = g),
          r398_cylMass famV β g' := by
  have h := r394_gibbs_consistency famV β hFiber
  have hL : (PMF.map (r394_cfgProj (L := L) (L' := L')) (r393_pmf famV β L')) g
      = ∑ g' ∈ Finset.univ.filter (fun g' => r394_cfgProj (L := L) (L' := L') g' = g),
          (r393_pmf famV β L') g' := by
    rw [PMF.map_apply, tsum_fintype, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun g' _ => ?_)
    by_cases h' : r394_cfgProj (L := L) (L' := L') g' = g
    · simp [h']
    · simp [h', Ne.symm h']
  unfold r398_cylMass
  show (r393_pmf famV β L) g = _
  calc (r393_pmf famV β L) g
      = (PMF.map (r394_cfgProj (L := L) (L' := L')) (r393_pmf famV β L')) g :=
        congrArg (fun p : PMF ((Fin 4 → ZMod L) → ZMod L) => p g) h.symm
    _ = ∑ g' ∈ Finset.univ.filter (fun g' => r394_cfgProj (L := L) (L' := L') g' = g),
          (r393_pmf famV β L') g' := hL

end GaugeCylinderPremeasure
end
