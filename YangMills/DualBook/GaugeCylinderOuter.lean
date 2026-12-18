/-
  R401 — THE CYLINDER OUTER MEASURE STONE
  (THE SEVENTIETH INFINITE-VOLUME STONE; 216TH MODULE.)

  0. THE CYLINDER FAMILY (§0): `r401_cylFamily`, `r401_cyl_mem`.
  1. THE CYLINDER σ-ALGEBRA (§1): `r401_sigma`, `r401_cyl_measurable`,
     `r401_sigma_le`.
  2. THE BOX BRIDGE (§2): `r401_box`, `r401_cylUnion_eq`, `r401_cyl_eq_box`,
     `r401_cylUnion_measurable`, `r401_box_measurable`.
  3. THE COVER MACHINERY (§3): `r401_Cover`, `r401_coverUnion`,
     `r401_coverSum`, `r401_coverSums`, `r401_outer`.
  4. THE OUTER LAWS (§4): `r401_outer_empty`, `r401_outer_mono`,
     `r401_outer_le_box`.
  5. THE AGREEMENT (§5): `r401_outer_box_eq`, `r401_outer_cyl_eq`.

  Baseline: 6633802 (R400 GaugeCylinderAlgebra green, 215/215, 0 warnings,
  5/5 notary clean). Target: 216/216.
-/

import YangMills.DualBook.GaugeCylinderAlgebra

noncomputable section
open scoped Classical ENNReal
namespace GaugeCylinderOuter
open GaugeThread GaugeCylinderMeasure GaugeCylinderPremeasure
  GaugeCylinderAlgebra

/-! ### 0. The cylinder family -/

def r401_cylFamily : Set (Set r397_Thread) :=
  {A : Set r397_Thread | ∃ (L : ℕ) (g : ((Fin 4 → ZMod L) → ZMod L)),
    A = {t : r397_Thread | t.1 L = g}}

theorem r401_cyl_mem {L : ℕ} [NeZero L]
    (g : ((Fin 4 → ZMod L) → ZMod L)) :
    r398_cyl g ∈ r401_cylFamily :=
  ⟨L, g, rfl⟩

/-! ### 1. The cylinder σ-algebra -/

@[instance_reducible]
def r401_sigma : MeasurableSpace r397_Thread :=
  MeasurableSpace.generateFrom r401_cylFamily

theorem r401_cyl_measurable {L : ℕ} [NeZero L]
    (g : ((Fin 4 → ZMod L) → ZMod L)) :
    @MeasurableSet r397_Thread r401_sigma (r398_cyl g) :=
  MeasurableSpace.measurableSet_generateFrom (r401_cyl_mem g)

theorem r401_sigma_le (ms : MeasurableSpace r397_Thread)
    (h : ∀ (L : ℕ) (g : ((Fin 4 → ZMod L) → ZMod L)),
      @MeasurableSet r397_Thread ms {t : r397_Thread | t.1 L = g}) :
    r401_sigma ≤ ms := by
  refine MeasurableSpace.generateFrom_le ?_
  rintro A ⟨L, g, rfl⟩
  exact h L g

/-! ### 2. The box bridge -/

def r401_box (M : ℕ) (s : Finset ((Fin 4 → ZMod M) → ZMod M)) :
    Set r397_Thread :=
  {t : r397_Thread | t.1 M ∈ s}

theorem r401_cylUnion_eq {M : ℕ} [NeZero M]
    (s : Finset ((Fin 4 → ZMod M) → ZMod M)) :
    r400_cylUnion s = r401_box M s := by
  ext t
  simp only [r400_cylUnion, Set.mem_iUnion]
  constructor
  · rintro ⟨g, hg, htg⟩
    show t.1 M ∈ s
    have h2 : t.1 M = g := htg
    rw [h2]
    exact hg
  · intro hts
    refine ⟨t.1 M, hts, ?_⟩
    show t.1 M = t.1 M
    rfl

theorem r401_cyl_eq_box {L : ℕ} [NeZero L]
    (g : ((Fin 4 → ZMod L) → ZMod L)) :
    r398_cyl g = r401_box L ({g} : Finset ((Fin 4 → ZMod L) → ZMod L)) := by
  ext t
  show t.1 L = g ↔ t.1 L ∈ ({g} : Finset ((Fin 4 → ZMod L) → ZMod L))
  simp [Finset.mem_singleton]

theorem r401_cylUnion_measurable {M : ℕ} [NeZero M]
    (s : Finset ((Fin 4 → ZMod M) → ZMod M)) :
    @MeasurableSet r397_Thread r401_sigma (r400_cylUnion s) := by
  let : MeasurableSpace r397_Thread := r401_sigma
  exact Finset.measurableSet_biUnion s (fun g _ => r401_cyl_measurable g)

theorem r401_box_measurable {M : ℕ} [NeZero M]
    (s : Finset ((Fin 4 → ZMod M) → ZMod M)) :
    @MeasurableSet r397_Thread r401_sigma (r401_box M s) := by
  rw [← r401_cylUnion_eq s]
  exact r401_cylUnion_measurable s

/-! ### 3. The cover machinery -/

structure r401_Cover where
  vol : ℕ → ℕ
  ne : ∀ i, NeZero (vol i)
  fam : (i : ℕ) → Finset ((Fin 4 → ZMod (vol i)) → ZMod (vol i))

def r401_coverUnion (C : r401_Cover) : Set r397_Thread :=
  ⋃ i, r401_box (C.vol i) (C.fam i)

def r401_coverSum
    (famV : (M : ℕ) → (((Fin 4 → ZMod M) → ZMod M) → ℝ)) (β : ℝ)
    (C : r401_Cover) : ℝ≥0∞ :=
  ∑' i, @r400_cylMass famV β (C.vol i) (C.ne i) (C.fam i)

def r401_coverSums
    (famV : (M : ℕ) → (((Fin 4 → ZMod M) → ZMod M) → ℝ)) (β : ℝ)
    (A : Set r397_Thread) : Set ℝ≥0∞ :=
  {r : ℝ≥0∞ | ∃ C : r401_Cover,
    A ⊆ r401_coverUnion C ∧ r = r401_coverSum famV β C}

def r401_outer
    (famV : (M : ℕ) → (((Fin 4 → ZMod M) → ZMod M) → ℝ)) (β : ℝ)
    (A : Set r397_Thread) : ℝ≥0∞ :=
  sInf (r401_coverSums famV β A)

/-! ### 4. The outer laws -/

theorem r401_outer_empty
    (famV : (M : ℕ) → (((Fin 4 → ZMod M) → ZMod M) → ℝ)) (β : ℝ) :
    r401_outer famV β ∅ = 0 := by
  refine le_antisymm ?_ ?_
  · refine sInf_le ⟨⟨fun _ => 1, fun _ => inferInstance, fun _ => ∅⟩,
      Set.empty_subset _, ?_⟩
    show (0 : ℝ≥0∞) =
      ∑' _ : ℕ, @r400_cylMass famV β 1 _ (∅ : Finset ((Fin 4 → ZMod 1) → ZMod 1))
    have hz : @r400_cylMass famV β 1 _
        (∅ : Finset ((Fin 4 → ZMod 1) → ZMod 1)) = (0 : ℝ≥0∞) := by
      show ∑ g ∈ (∅ : Finset ((Fin 4 → ZMod 1) → ZMod 1)),
          r393_pmf famV β 1 g = 0
      exact Finset.sum_empty
    simp only [hz]
    exact tsum_zero.symm
  · refine le_sInf ?_
    intro r _
    exact zero_le

theorem r401_outer_mono
    (famV : (M : ℕ) → (((Fin 4 → ZMod M) → ZMod M) → ℝ)) (β : ℝ)
    {A B : Set r397_Thread} (hAB : A ⊆ B) :
    r401_outer famV β A ≤ r401_outer famV β B := by
  refine sInf_le_sInf ?_
  rintro r ⟨C, hsub, rfl⟩
  exact ⟨C, hAB.trans hsub, rfl⟩

theorem r401_outer_le_box
    (famV : (M : ℕ) → (((Fin 4 → ZMod M) → ZMod M) → ℝ)) (β : ℝ)
    {M : ℕ} [NeZero M]
    (s : Finset ((Fin 4 → ZMod M) → ZMod M)) :
    r401_outer famV β (r401_box M s) ≤ r400_cylMass famV β s := by
  refine sInf_le ⟨⟨fun _ => M, fun _ => inferInstance,
    fun i => if i = 0 then s else ∅⟩, ?_, ?_⟩
  · intro t ht
    refine Set.mem_iUnion.mpr ⟨0, ?_⟩
    show t.1 M ∈ (if (0 : ℕ) = 0 then s else ∅)
    simp
    exact ht
  · show r400_cylMass famV β s =
      ∑' i, @r400_cylMass famV β M _ (if i = 0 then s else ∅)
    have hts : (∑' i, @r400_cylMass famV β M _ (if i = 0 then s else ∅))
        = @r400_cylMass famV β M _ (if (0 : ℕ) = 0 then s else ∅) := by
      refine tsum_eq_single 0 ?_
      intro b hb
      simp [hb, r400_cylMass]
    rw [hts]
    simp

/-! ### 5. The agreement -/

theorem r401_outer_box_eq
    (famV : (M : ℕ) → (((Fin 4 → ZMod M) → ZMod M) → ℝ)) (β : ℝ)
    {M : ℕ} [NeZero M] (s : Finset ((Fin 4 → ZMod M) → ZMod M))
    (hσ : ∀ (P : ℕ) [NeZero P] (a : Finset ((Fin 4 → ZMod P) → ZMod P))
        (C : r401_Cover), r401_box P a ⊆ r401_coverUnion C →
        r400_cylMass famV β a ≤ r401_coverSum famV β C) :
    r401_outer famV β (r401_box M s) = r400_cylMass famV β s := by
  refine le_antisymm (r401_outer_le_box famV β s) ?_
  refine le_sInf ?_
  rintro r ⟨C, hsub, rfl⟩
  exact hσ M s C hsub

theorem r401_outer_cyl_eq
    (famV : (M : ℕ) → (((Fin 4 → ZMod M) → ZMod M) → ℝ)) (β : ℝ)
    {L : ℕ} [NeZero L] (g : ((Fin 4 → ZMod L) → ZMod L))
    (hσ : ∀ (P : ℕ) [NeZero P] (a : Finset ((Fin 4 → ZMod P) → ZMod P))
        (C : r401_Cover), r401_box P a ⊆ r401_coverUnion C →
        r400_cylMass famV β a ≤ r401_coverSum famV β C) :
    r401_outer famV β (r398_cyl g) = r398_cylMass famV β g := by
  rw [r401_cyl_eq_box g, ← r400_mass_cyl famV β g]
  exact r401_outer_box_eq famV β ({g} : Finset ((Fin 4 → ZMod L) → ZMod L)) hσ

end GaugeCylinderOuter
end
