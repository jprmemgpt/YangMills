/-
  R404 — THE GIBBS RIDER STONE
  (THE SEVENTY-THIRD INFINITE-VOLUME STONE; 219TH MODULE.)

  1. THE POINTWISE MARGINAL (§1): `r404_pmf_fiber_sum`.
  2. THE MASS LIFT (§2): `r404_mass_lift`.
  3. THE TRANSPORT BOUNDS (§3): `r404_sum_union_le`, `r404_sum_biUnion_le`.
  4. THE σ-RIDER FOR INTERACTING GIBBS FAMILIES (§4): `r404_sigmaRider_gibbs`.
  5. THE UNCONDITIONAL EXTENSION (§5): `r404_mu_box_eq`, `r404_mu_cyl_eq`,
     `r404_mu_univ`, `r404_mu_unique`.
  6. THE UNIFORM COROLLARY (§6): `r404_sigmaRider_uniform`.

  Baseline: 10016b2 (R403 GaugeCylinderCompact green, 218/218, 0 warnings,
  10/10 notary clean). Target: 219/219.
-/

import YangMills.DualBook.GaugeCylinderCompact
import Mathlib

noncomputable section
open scoped Classical ENNReal
namespace GaugeCylinderGibbs
open GaugeThread GaugeCylinderMeasure GaugeCylinderMarginal
  GaugeCylinderFiber GaugeCylinderPremeasure GaugeCylinderAlgebra
  GaugeCylinderOuter GaugeCylinderCaratheodory GaugeCylinderCompact
  MeasureTheory

/-! ### 1. The pointwise marginal -/

theorem r404_pmf_fiber_sum
    (famV : (M : ℕ) → (((Fin 4 → ZMod M) → ZMod M) → ℝ)) (β : ℝ)
    {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (hFiber : r402_FiberRider famV β)
    (m : ((Fin 4 → ZMod P) → ZMod P)) :
    (r393_pmf famV β P) m
      = ∑ z ∈ Finset.univ.filter
          (fun z => r394_cfgProj (L := P) (L' := Q) z = m),
        (r393_pmf famV β Q) z := by
  obtain ⟨c, hc⟩ := hFiber P Q
  have hcons : PMF.map (r394_cfgProj (L := P) (L' := Q))
      (r393_pmf famV β Q) = r393_pmf famV β P :=
    r394_gibbs_consistency famV β (c := c) hc
  rw [← hcons]
  have hL : (PMF.map (r394_cfgProj (L := P) (L' := Q))
      (r393_pmf famV β Q)) m
      = ∑ z ∈ Finset.univ.filter
          (fun z => r394_cfgProj (L := P) (L' := Q) z = m),
        (r393_pmf famV β Q) z := by
    rw [PMF.map_apply, tsum_fintype, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    by_cases h : r394_cfgProj (L := P) (L' := Q) z = m
    · simp [h]
    · simp [h, Ne.symm h]
  rw [hL]

/-! ### 2. The mass lift -/

theorem r404_mass_lift
    (famV : (M : ℕ) → (((Fin 4 → ZMod M) → ZMod M) → ℝ)) (β : ℝ)
    {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (hFiber : r402_FiberRider famV β)
    (a : Finset ((Fin 4 → ZMod P) → ZMod P)) :
    r400_cylMass famV β a
      = ∑ z ∈ Finset.univ.filter
          (fun z => r394_cfgProj (L := P) (L' := Q) z ∈ a),
        (r393_pmf famV β Q) z := by
  classical
  show ∑ m ∈ a, (r393_pmf famV β P) m = _
  rw [Finset.sum_congr rfl
      (fun m _ => r404_pmf_fiber_sum famV β (Q := Q) hFiber m)]
  have hfib : ∑ z ∈ Finset.univ.filter
      (fun z => r394_cfgProj (L := P) (L' := Q) z ∈ a),
      (r393_pmf famV β Q) z
    = ∑ m ∈ a, ∑ z ∈ (Finset.univ.filter
        (fun z => r394_cfgProj (L := P) (L' := Q) z ∈ a)).filter
        (fun z => r394_cfgProj (L := P) (L' := Q) z = m),
      (r393_pmf famV β Q) z :=
    (Finset.sum_fiberwise_of_maps_to
      (fun z hz => (Finset.mem_filter.mp hz).2) _).symm
  rw [hfib]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  have hfeq : Finset.univ.filter
      (fun z => r394_cfgProj (L := P) (L' := Q) z = m)
    = (Finset.univ.filter
        (fun z => r394_cfgProj (L := P) (L' := Q) z ∈ a)).filter
        (fun z => r394_cfgProj (L := P) (L' := Q) z = m) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hzm
      exact ⟨by rw [hzm]; exact hm, hzm⟩
    · rintro ⟨_, hzm⟩
      exact hzm
  exact Finset.sum_congr hfeq (fun _ _ => rfl)

/-! ### 3. The transport bounds (private) -/

private theorem r404_sum_union_le {α : Type} [DecidableEq α]
    (A B : Finset α) (f : α → ℝ≥0∞) :
    ∑ z ∈ A ∪ B, f z ≤ ∑ z ∈ A, f z + ∑ z ∈ B, f z := by
  classical
  have hEq : A ∪ B = A ∪ (B \ A) := by
    ext z
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (hA | hB)
      · exact Or.inl hA
      · by_cases hA : z ∈ A
        · exact Or.inl hA
        · exact Or.inr ⟨hB, hA⟩
    · rintro (hA | ⟨hB, _⟩)
      · exact Or.inl hA
      · exact Or.inr hB
  have hdisj : Disjoint A (B \ A) :=
    Finset.disjoint_left.mpr
      fun z hA hzB => (Finset.mem_sdiff.mp hzB).2 hA
  rw [hEq, Finset.sum_union hdisj]
  exact add_le_add (le_refl _)
    (Finset.sum_le_sum_of_subset Finset.sdiff_subset)

private theorem r404_sum_biUnion_le {ι α : Type} [DecidableEq ι] [DecidableEq α]
    (F : Finset ι) (t : ι → Finset α) (f : α → ℝ≥0∞) :
    ∑ z ∈ F.biUnion t, f z ≤ ∑ i ∈ F, ∑ z ∈ t i, f z := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (r404_sum_union_le (t a) (s.biUnion t) f).trans
      (add_le_add (le_refl _) ih)

/-! ### 4. The σ-rider discharged for every Gibbs family -/

theorem r404_sigmaRider_gibbs
    (famV : (M : ℕ) → (((Fin 4 → ZMod M) → ZMod M) → ℝ)) (β : ℝ)
    (hFiber : r402_FiberRider famV β) :
    r402_SigmaRider famV β := by
  intro P _P a C hsub
  classical
  rcases Finset.eq_empty_or_nonempty a with ha | _
  · rw [ha]
    simp [r400_cylMass]
  have hPpos : 0 < P := Nat.pos_of_ne_zero (NeZero.ne P)
  have hvol : ∀ i, 0 < C.vol i :=
    fun i => Nat.pos_of_ne_zero (C.ne i).out
  obtain ⟨K, hK⟩ := r403_finite_subcover a C hsub
  set Q := r403_lad P C.vol (K + 1) with hQdef
  have hQpos : 0 < Q := by
    rw [hQdef]
    exact r403_lad_pos P C.vol hPpos hvol (K + 1)
  have hNQ : NeZero Q := ⟨hQpos.ne'⟩
  have hPQ : P ∣ Q := by
    rw [hQdef]
    exact Nat.dvd_trans (r403_lad_base P C.vol)
      (r403_lad_mono P C.vol (Nat.zero_le (K + 1)))
  have hViQ : ∀ (i : ℕ), i < K + 1 → C.vol i ∣ Q := by
    intro i hlt
    rw [hQdef]
    exact Nat.dvd_trans (r403_lad_vol P C.vol i)
      (r403_lad_mono P C.vol (by omega))
  have hFPQ : Fact (P ∣ Q) := ⟨hPQ⟩
  set A := Finset.univ.filter (fun z =>
      r394_cfgProj (L := P) (L' := Q) z ∈ a) with hAdef
  have hcof' : ∀ M : ℕ, 0 < M → ∃ k,
      M ∣ r403_lad P C.vol (K + 1 + k) := by
    intro M hM
    obtain ⟨m, hm⟩ := r403_lad_cofinal P C.vol M hM
    refine ⟨max m (K + 1) - (K + 1), ?_⟩
    have h1 : r403_lad P C.vol m ∣ r403_lad P C.vol (max m (K + 1)) :=
      r403_lad_mono P C.vol (Nat.le_max_left m (K + 1))
    have h2 : r403_lad P C.vol (max m (K + 1)) ∣
        r403_lad P C.vol (K + 1 + (max m (K + 1) - (K + 1))) :=
      r403_lad_mono P C.vol (by omega)
    exact Nat.dvd_trans hm (Nat.dvd_trans h1 h2)
  have hext : ∀ z : ((Fin 4 → ZMod Q) → ZMod Q),
      ∃ t : r397_Thread, t.1 Q = z := by
    intro z
    have hpos' : ∀ n, 0 < r403_lad P C.vol (K + 1 + n) :=
      fun n => r403_lad_pos P C.vol hPpos hvol _
    have hch' : ∀ n, r403_lad P C.vol (K + 1 + n) ∣
        r403_lad P C.vol (K + 1 + (n + 1)) :=
      fun n => r403_lad_chain P C.vol _
    exact r403_thread_of_config (fun n => r403_lad P C.vol (K + 1 + n))
      hpos' hch' hcof' Q hQpos (by simp [hQdef]) z
  have hcover : ∀ z ∈ A, ∃ (i : ℕ) (hlt : i < K + 1),
      @r394_cfgProj (C.vol i) Q (C.ne i) hNQ
        (Fact.mk (hViQ i hlt)) z ∈ C.fam i := by
    intro z hzA
    obtain ⟨t, ht⟩ := hext z
    have hta : t ∈ r401_box P a := by
      show t.1 P ∈ a
      rw [← r403_thread_proj (L := P) (L' := Q) t, ht]
      exact (Finset.mem_filter.mp hzA).2
    obtain ⟨i, hi1, hi2⟩ := Set.mem_iUnion₂.mp (hK hta)
    have hlt : i < K + 1 := Finset.mem_range.mp hi1
    refine ⟨i, hlt, ?_⟩
    have : NeZero (C.vol i) := C.ne i
    have : Fact (C.vol i ∣ Q) := ⟨hViQ i hlt⟩
    rw [← ht, r403_thread_proj (L := C.vol i) (L' := Q) t]
    exact hi2
  set t : ℕ → Finset ((Fin 4 → ZMod Q) → ZMod Q) := fun i =>
    if hlt : i < K + 1 then
      Finset.univ.filter (fun z => @r394_cfgProj (C.vol i) Q
        (C.ne i) hNQ (Fact.mk (hViQ i hlt)) z ∈ C.fam i)
    else ∅ with htdef
  have htval : ∀ (i : ℕ) (hlt : i < K + 1),
      t i = Finset.univ.filter (fun z =>
        @r394_cfgProj (C.vol i) Q (C.ne i) hNQ
          (Fact.mk (hViQ i hlt)) z ∈ C.fam i) :=
    fun i hlt => by rw [htdef]; exact dite_eq_left_of_eq_true (eq_true hlt)
  have hAU : A ⊆ (Finset.range (K + 1)).biUnion t := by
    intro z hz
    obtain ⟨i, hlt, hzi⟩ := hcover z hz
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hlt, ?_⟩
    rw [htval i hlt]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzi⟩
  have hliftA : r400_cylMass famV β a
      = ∑ z ∈ A, (r393_pmf famV β Q) z :=
    r404_mass_lift famV β hFiber a
  have hlifti : ∀ (i : ℕ) (hlt : i < K + 1),
      ∑ z ∈ t i, (r393_pmf famV β Q) z
        = @r400_cylMass famV β (C.vol i) (C.ne i) (C.fam i) := by
    intro i hlt
    have : NeZero (C.vol i) := C.ne i
    have : Fact (C.vol i ∣ Q) := ⟨hViQ i hlt⟩
    rw [htval i hlt]
    have h := (r404_mass_lift famV β (P := C.vol i) (Q := Q) hFiber (C.fam i)).symm
    refine (Finset.sum_congr ?_ (fun _ _ => rfl)).trans h
    ext z
    simp
  calc r400_cylMass famV β a
      = ∑ z ∈ A, (r393_pmf famV β Q) z := hliftA
    _ ≤ ∑ z ∈ (Finset.range (K + 1)).biUnion t,
        (r393_pmf famV β Q) z :=
        Finset.sum_le_sum_of_subset hAU
    _ ≤ ∑ i ∈ Finset.range (K + 1),
        ∑ z ∈ t i, (r393_pmf famV β Q) z :=
        r404_sum_biUnion_le _ _ _
    _ = ∑ i ∈ Finset.range (K + 1),
        @r400_cylMass famV β (C.vol i) (C.ne i) (C.fam i) :=
        Finset.sum_congr rfl
          (fun i hi => hlifti i (Finset.mem_range.mp hi))
    _ ≤ r401_coverSum famV β C :=
        sum_le_tsum _

/-! ### 5. The extension unconditional for every Gibbs family -/

theorem r404_mu_box_eq
    (famV : (M : ℕ) → (((Fin 4 → ZMod M) → ZMod M) → ℝ)) (β : ℝ)
    (hFiber : r402_FiberRider famV β) {M : ℕ} [NeZero M]
    (s : Finset ((Fin 4 → ZMod M) → ZMod M)) :
    r402_mu famV β (r401_box M s) = r400_cylMass famV β s :=
  r402_mu_box_eq famV β s
    (r404_sigmaRider_gibbs famV β hFiber) hFiber

theorem r404_mu_cyl_eq
    (famV : (M : ℕ) → (((Fin 4 → ZMod M) → ZMod M) → ℝ)) (β : ℝ)
    (hFiber : r402_FiberRider famV β) {L : ℕ} [NeZero L]
    (g : ((Fin 4 → ZMod L) → ZMod L)) :
    r402_mu famV β (r398_cyl g) = r398_cylMass famV β g :=
  r402_mu_cyl_eq famV β g
    (r404_sigmaRider_gibbs famV β hFiber) hFiber

theorem r404_mu_univ
    (famV : (M : ℕ) → (((Fin 4 → ZMod M) → ZMod M) → ℝ)) (β : ℝ)
    (hFiber : r402_FiberRider famV β) :
    r402_mu famV β (Set.univ : Set r397_Thread) = 1 := by
  have h := r404_mu_box_eq famV β hFiber
    (Finset.univ : Finset ((Fin 4 → ZMod 1) → ZMod 1))
  have hbox : (r401_box 1
      (Finset.univ : Finset ((Fin 4 → ZMod 1) → ZMod 1)))
      = Set.univ := by
    ext t
    exact ⟨fun _ => trivial, fun _ => Finset.mem_univ (t.1 1)⟩
  rw [hbox] at h
  exact h.trans (r402_mass_univ famV β)

theorem r404_mu_unique
    (famV : (M : ℕ) → (((Fin 4 → ZMod M) → ZMod M) → ℝ)) (β : ℝ)
    (hFiber : r402_FiberRider famV β)
    (ν : @Measure r397_Thread r402_sigmaPos)
    (hν : ∀ (M : ℕ) [NeZero M]
      (s : Finset ((Fin 4 → ZMod M) → ZMod M)),
      ν (r401_box M s) = r400_cylMass famV β s) :
    ∀ A, @MeasurableSet r397_Thread r402_sigmaPos A →
      ν A = r402_mu famV β A :=
  r402_mu_unique famV β
    (r404_sigmaRider_gibbs famV β hFiber) hFiber ν hν

/-! ### 6. The irreducibility demonstrated -/

theorem r404_sigmaRider_uniform (β : ℝ) :
    r402_SigmaRider r396_uniformV β :=
  r404_sigmaRider_gibbs r396_uniformV β (r403_fiberRider_uniform β)

end GaugeCylinderGibbs
end
