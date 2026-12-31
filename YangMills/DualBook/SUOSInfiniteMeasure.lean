/-
  IV2 — THE PACKAGING AND THE PROKHOROV STONE
  R441 stone 3 of 5, against IV1 green at ec0b4ca (SUOSInfiniteCfg.lean)
  and IV2b live at aa0d03b (SUOSInfiniteWrap.lean).

  Packages the finite-volume SU(N) Gibbs measure as a ProbabilityMeasure,
  pushes it forward to Ω via suWrap (T1), and extracts a weakly convergent
  subsequence by whole-space Prokhorov compactness + Urysohn/Lévy–Prokhorov
  metrizability (P1, P2, T3, T5).
-/

import YangMills.DualBook.SUOSInfiniteWrap
import Mathlib.MeasureTheory.Measure.Prokhorov

open MeasureTheory Filter Topology

namespace YangMills.DualBook

/-! ## The packaging: the torus Gibbs measure as a Measure -/

/-- The normalized Boltzmann density on the torus `SUCfg L N`. -/
noncomputable def suGibbsDensity {L N : ℕ} [NeZero L] (β : ℝ) (U : SUCfg L N) : ℝ :=
  suBoltzmann (L := L) (N := N) β U * (suPartition L N β)⁻¹

theorem suGibbsDensity_continuous {L N : ℕ} [NeZero L] (β : ℝ) :
    Continuous (suGibbsDensity (L := L) (N := N) β) :=
  (suBoltzmann_continuous (L := L) (N := N) β).mul continuous_const

theorem suGibbsDensity_nonneg {L N : ℕ} [NeZero L] (β : ℝ) (U : SUCfg L N) :
    0 ≤ suGibbsDensity (L := L) (N := N) β U :=
  mul_nonneg (le_of_lt (suBoltzmann_pos β U)) (le_of_lt (inv_pos.mpr (suPartition_pos L N β)))

/-- The torus Gibbs measure μ_L: the Haar product reweighted by the normalized
Boltzmann weight. `suExpect` IS this measure's integral (`suGibbs_int`). -/
noncomputable def suGibbsMeasure {L N : ℕ} [NeZero L] (β : ℝ) : Measure (SUCfg L N) :=
  (suHaarProd L N).withDensity (fun U => ENNReal.ofReal (suGibbsDensity (L := L) (N := N) β U))

/-- The total Boltzmann mass equals `suPartition L N β`. -/
theorem suBoltzmann_total {L N : ℕ} [NeZero L] (β : ℝ) :
    ∫ U, suBoltzmann (L := L) (N := N) β U ∂(suHaarProd L N) = suPartition L N β := by
  have h1 : (suPartition L N β)⁻¹ * ∫ U, suBoltzmann (L := L) (N := N) β U ∂(suHaarProd L N) = 1 := by
    have h := suExpect_one (L := L) (N := N) β
    simpa only [suExpect, one_mul] using h
  have hp : suPartition L N β ≠ 0 := ne_of_gt (suPartition_pos L N β)
  rw [← mul_one (suPartition L N β), ← h1, ← mul_assoc, mul_inv_cancel₀ hp, one_mul]

/-- The packaged torus Gibbs measure is a probability measure. -/
instance suGibbs_isProbabilityMeasure {L N : ℕ} [NeZero L] (β : ℝ) :
    IsProbabilityMeasure (suGibbsMeasure (L := L) (N := N) β) := by
  constructor
  rw [suGibbsMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : Integrable (suGibbsDensity (L := L) (N := N) β) (suHaarProd L N) :=
    (suGibbsDensity_continuous (L := L) (N := N) β).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall (suGibbsDensity_nonneg (L := L) (N := N) β))]
  have hmass : ∫ U, suGibbsDensity (L := L) (N := N) β U ∂(suHaarProd L N) = 1 := by
    simp only [suGibbsDensity, integral_mul_const, suBoltzmann_total]
    exact mul_inv_cancel₀ (ne_of_gt (suPartition_pos L N β))
  rw [hmass, ENNReal.ofReal_one]

/-- The lift to `ProbabilityMeasure (SUCfg L N)`. -/
noncomputable def suGibbs {L N : ℕ} [NeZero L] (β : ℝ) : ProbabilityMeasure (SUCfg L N) :=
  ⟨suGibbsMeasure (L := L) (N := N) β, suGibbs_isProbabilityMeasure β⟩

/-- THE PACKAGING CERTIFICATE: integrating against `suGibbsMeasure` equals `suExpect`. -/
theorem suGibbs_int {L N : ℕ} [NeZero L] (β : ℝ) (F : SUCfg L N → ℝ) :
    ∫ U, F U ∂(suGibbsMeasure (L := L) (N := N) β) = suExpect (L := L) (N := N) β F := by
  rw [suGibbsMeasure,
      integral_withDensity_eq_integral_toReal_smul
        ((suGibbsDensity_continuous (L := L) (N := N) β).measurable.ennreal_ofReal)
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul, suExpect]
  have hpt : ∀ U : SUCfg L N,
      (ENNReal.ofReal (suGibbsDensity (L := L) (N := N) β U)).toReal * F U =
        (suPartition L N β)⁻¹ * (F U * suBoltzmann (L := L) (N := N) β U) := by
    intro U
    rw [ENNReal.toReal_ofReal (suGibbsDensity_nonneg (L := L) (N := N) β U), suGibbsDensity]
    ring
  simp_rw [hpt]
  rw [integral_const_mul]

/-! ## The pushforward (T1: torus → infinite) -/

/-- ν_M: the wrapped torus Gibbs measure on the infinite lattice Ω. -/
noncomputable def iv2_nuM {M N : ℕ} [NeZero (2 * M)] (β : ℝ) :
    ProbabilityMeasure (IOSCfg N) :=
  (suGibbs (L := 2 * M) (N := N) β).map (suWrap (M := M) (N := N))

/-- THE IV2→IV3 BRIDGE: integrating a continuous infinite-lattice observable
against `iv2_nuM` equals `suExpect` of the wrapped observable on the torus. -/
theorem iv2_nuM_int {M N : ℕ} [NeZero (2 * M)] (β : ℝ)
    {G : IOSCfg N → ℝ} (hG : Continuous G) :
    ∫ X, G X ∂((iv2_nuM (M := M) (N := N) β : Measure (IOSCfg N)))
      = suExpect (L := 2 * M) (N := N) β (fun U => G (suWrap U)) := by
  have hcoe : ((iv2_nuM (M := M) (N := N) β : Measure (IOSCfg N)))
      = Measure.map (suWrap (M := M) (N := N)) (suGibbsMeasure (L := 2 * M) (N := N) β) :=
    ProbabilityMeasure.toMeasure_map _
  rw [hcoe, integral_map iv2b_wrap_cont.measurable.aemeasurable hG.aestronglyMeasurable]
  exact suGibbs_int (L := 2 * M) (N := N) β (fun U => G (suWrap U))

/-! ## The compactness-and-subsequence stone -/

/-- Item 1: `ProbabilityMeasure (IOSCfg N)` is compact by synthesis (P1 + IV1). -/
theorem iv2_pmspace_compact {N : ℕ} :
    CompactSpace (ProbabilityMeasure (IOSCfg N)) := inferInstance

/-- Item 2: `ProbabilityMeasure (IOSCfg N)` is metrizable by synthesis (P2). -/
theorem iv2_pmspace_metrizable {N : ℕ} :
    TopologicalSpace.MetrizableSpace (ProbabilityMeasure (IOSCfg N)) := inferInstance

/-- Item 4: any limit point, coerced to `Measure (IOSCfg N)`, is a probability measure. -/
theorem iv2_mu_inf_probability {N : ℕ} (ν : ProbabilityMeasure (IOSCfg N)) :
    IsProbabilityMeasure (ν : Measure (IOSCfg N)) := ν.property

/-- The wrapped-Gibbs sequence indexed by `k : ℕ` (box side `2 * (k + 1)`). -/
noncomputable def iv2_nuM_seq (N : ℕ) (β : ℝ) (k : ℕ) : ProbabilityMeasure (IOSCfg N) := by
  haveI : NeZero (2 * (k + 1)) := ⟨by positivity⟩
  exact iv2_nuM (M := k + 1) (N := N) β

/-- Item 3, THE PROKHOROV STONE: the sequence of wrapped torus Gibbs measures
has a weakly convergent subsequence (T3: one limit point along one subsequence,
no uniqueness or rate claimed; T5: compactness, never `infinitePi`). -/
theorem iv2_subseq_exists (N : ℕ) (β : ℝ) :
    ∃ (ν : ProbabilityMeasure (IOSCfg N)) (φ : ℕ → ℕ),
      StrictMono φ ∧
      Tendsto (fun k => iv2_nuM_seq N β (φ k)) atTop (𝓝 ν) := by
  obtain ⟨ν, -, φ, hφ, hconv⟩ :=
    isCompact_univ.tendsto_subseq (fun k => Set.mem_univ (iv2_nuM_seq N β k))
  exact ⟨ν, φ, hφ, hconv⟩

/-- Analytic face (P2): along the convergent subsequence, integrals of every
bounded continuous observable converge to the limit measure's integral. -/
theorem iv2_subseq_integral {N : ℕ} {β : ℝ}
    {ν : ProbabilityMeasure (IOSCfg N)} {φ : ℕ → ℕ}
    (hconv : Tendsto (fun k => iv2_nuM_seq N β (φ k)) atTop (𝓝 ν))
    (F : BoundedContinuousFunction (IOSCfg N) ℝ) :
    Tendsto (fun k => ∫ X, F X ∂((iv2_nuM_seq N β (φ k) : Measure (IOSCfg N)))) atTop
      (𝓝 (∫ X, F X ∂((ν : Measure (IOSCfg N))))) :=
  (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hconv) F

end YangMills.DualBook
