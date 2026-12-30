import YangMills.DualBook.NonabelianWilson
import YangMills.DualBook.WilsonRegularityDischarge

/-! # Step 2: 4D SU(N) Wilson Lattice Measure (Haar Product & Partition Function) -/

namespace YangMills.DualBook

open MeasureTheory Matrix NonabelianWilson

/-- The special unitary group `SU(N)` as a subgroup of `Matrix.unitaryGroup (Fin N) ℂ`. -/
def SUN (N : ℕ) : Subgroup (Matrix.unitaryGroup (Fin N) ℂ) where
  carrier := {U | U.1.det = 1}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    simp [Matrix.det_mul, ha, hb]
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    have hmul : a.1 * (a⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel a)
    have hdet : a.1.det * (a⁻¹).1.det = 1 := by rw [← Matrix.det_mul, hmul, Matrix.det_one]
    rw [ha, one_mul] at hdet
    exact hdet

private theorem unitary_entry_norm_le_one {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) (i j : Fin N) :
    ‖U.1 i j‖ ≤ 1 := by
  have hmem : U.1ᴴ * U.1 = 1 := by simpa [Matrix.star_eq_conjTranspose] using U.2.1
  have hdiag : (U.1ᴴ * U.1) j j = 1 := by rw [hmem]; simp
  have hsum : ∑ k : Fin N, ‖U.1 k j‖ ^ 2 = 1 := by
    have hre := congrArg Complex.re hdiag
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum,
      Complex.one_re] at hre
    convert hre using 1
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have hmul : (star (U.1 k j) * U.1 k j).re = ‖U.1 k j‖ ^ 2 := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    exact hmul.symm
  have hle : ‖U.1 i j‖ ^ 2 ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun k _ => sq_nonneg ‖U.1 k j‖) (Finset.mem_univ i)
  nlinarith [norm_nonneg (U.1 i j)]

instance sun_compactSpace (N : ℕ) : CompactSpace (SUN N) := by
  let S : Set (Matrix (Fin N) (Fin N) ℂ) := {M | (Mᴴ * M = 1 ∧ M * Mᴴ = 1) ∧ M.det = 1}
  have hclosed : IsClosed S := by
    have hc1 : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => Mᴴ * M) :=
      continuous_star.mul continuous_id
    have hc2 : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M * Mᴴ) :=
      continuous_id.mul continuous_star
    have hc3 : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M.det) :=
      continuous_id.matrix_det
    exact ((isClosed_eq hc1 continuous_const).inter (isClosed_eq hc2 continuous_const)).inter
      (isClosed_eq hc3 continuous_const)
  let B : Set (Matrix (Fin N) (Fin N) ℂ) :=
    Set.univ.pi fun _ : Fin N => Set.univ.pi fun _ : Fin N => Metric.closedBall (0 : ℂ) 1
  have hB : IsCompact B :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) 1
  have hsub : S ⊆ B := by
    intro M hM i _ j _
    rw [Metric.mem_closedBall, dist_zero_right]
    exact unitary_entry_norm_le_one ⟨M, hM.1⟩ i j
  have hcomp : IsCompact S := hB.of_isClosed_subset hclosed hsub
  let e : SUN N ≃ₜ S :=
    { toFun := fun U => ⟨U.1.1, U.1.2, U.2⟩
      invFun := fun M => ⟨⟨M.1, M.2.1⟩, M.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
      continuous_invFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _ }
  have : CompactSpace S := isCompact_iff_compactSpace.mp hcomp
  exact e.symm.compactSpace

abbrev Edge (L : ℕ) := (Fin 4 → ZMod L) × Fin 4
abbrev SUCfg (L N : ℕ) := Edge L → SUN N

/-- Borel measurable space on `SUN N` (inherited from its compact topology). -/
instance sun_secondCountable (N : ℕ) : SecondCountableTopology (SUN N) := by
  have : SecondCountableTopology (Matrix (Fin N) (Fin N) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin N → Fin N → ℂ))
  have h : Topology.IsInducing (fun U : SUN N => U.1.1) :=
    Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
  exact h.secondCountableTopology

noncomputable instance sun_measurableSpace (N : ℕ) : MeasurableSpace (SUN N) := borel (SUN N)
instance sun_borelSpace (N : ℕ) : BorelSpace (SUN N) := ⟨rfl⟩

/-- `Set.univ` as a `PositiveCompacts` in `SU(N)` for normalizing Haar measure. -/
noncomputable def sunUnivPC (N : ℕ) : TopologicalSpace.PositiveCompacts (SUN N) where
  carrier := Set.univ
  isCompact' := isCompact_univ
  interior_nonempty' := by simp

/-- Normalized Haar probability measure on `SU(N)`. -/
noncomputable def sunHaar (N : ℕ) : Measure (SUN N) :=
  Measure.haarMeasure (sunUnivPC N)

instance sunHaar_isProbability (N : ℕ) : IsProbabilityMeasure (sunHaar N) := by
  constructor
  simpa [sunHaar, sunUnivPC] using Measure.haarMeasure_self (K₀ := sunUnivPC N)

/-- Product Haar probability measure on 4D `SU(N)` link configurations. -/
noncomputable def suHaarProd (L N : ℕ) [NeZero L] : Measure (SUCfg L N) :=
  Measure.pi (fun _ : Edge L => sunHaar N)

instance suHaarProd_isProbability (L N : ℕ) [NeZero L] :
    IsProbabilityMeasure (suHaarProd L N) := by
  unfold suHaarProd
  infer_instance

/-- Embed an `SU(N)` link configuration into `(U, Uinv)` matrix configurations. -/
def suToLinks {L N : ℕ} (U : SUCfg L N) :
    ((Fin 4 → ZMod L) → Fin 4 → Matrix (Fin N) (Fin N) ℂ) ×
    ((Fin 4 → ZMod L) → Fin 4 → Matrix (Fin N) (Fin N) ℂ) :=
  (fun x μ => (U (x, μ)).1.1, fun x μ => ((U (x, μ))⁻¹).1.1)

theorem suToLinks_continuous {L N : ℕ} : Continuous (suToLinks (L := L) (N := N)) := by
  refine Continuous.prodMk ?_ ?_
  · refine continuous_pi fun x => continuous_pi fun μ => ?_
    exact (continuous_subtypeVal.comp continuous_subtypeVal).comp (continuous_apply (x, μ))
  · refine continuous_pi fun x => continuous_pi fun μ => ?_
    exact (continuous_subtypeVal.comp continuous_subtypeVal).comp
      (continuous_inv.comp (continuous_apply (x, μ)))

/-- 4D `SU(N)` Wilson action on `SUCfg L N`. -/
noncomputable def suAction {L : ℕ} [NeZero L] {N : ℕ} (β : ℝ) (U : SUCfg L N) : ℝ :=
  NonabelianWilson.action (suToLinks U).1 (suToLinks U).2 β

/-- 4D `SU(N)` Wilson Boltzmann weight `exp(-S_W(U))`. -/
noncomputable def suBoltzmann {L : ℕ} [NeZero L] {N : ℕ} (β : ℝ) (U : SUCfg L N) : ℝ :=
  Real.exp (-(suAction β U))

theorem suBoltzmann_continuous {L : ℕ} [NeZero L] {N : ℕ} (β : ℝ) :
    Continuous (suBoltzmann (L := L) (N := N) β) :=
  (wilson_boltzmann_continuous (L := L) (N := N) β).comp suToLinks_continuous

theorem suBoltzmann_pos {L : ℕ} [NeZero L] {N : ℕ} (β : ℝ) (U : SUCfg L N) :
    0 < suBoltzmann β U :=
  Real.exp_pos _

/-- 4D `SU(N)` Wilson partition function `Z_{L,N}(β) = ∫ exp(-S_W(U)) dμ_Haar(U)`. -/
noncomputable def suPartition (L N : ℕ) [NeZero L] (β : ℝ) : ℝ :=
  ∫ U, suBoltzmann (L := L) (N := N) β U ∂(suHaarProd L N)

/-- The 4D `SU(N)` Wilson partition function is strictly positive for all `β : ℝ`. -/
theorem suPartition_pos (L N : ℕ) [NeZero L] (β : ℝ) :
    0 < suPartition L N β := by
  obtain ⟨U₀, _, hmin⟩ :=
    isCompact_univ.exists_isMinOn Set.univ_nonempty (suBoltzmann_continuous (L := L) (N := N) β).continuousOn
  have : BorelSpace (SUCfg L N) := Pi.borelSpace
  have hint : Integrable (suBoltzmann (L := L) (N := N) β) (suHaarProd L N) :=
    (suBoltzmann_continuous (L := L) (N := N) β).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hle : ∫ _ : SUCfg L N, suBoltzmann (L := L) (N := N) β U₀ ∂(suHaarProd L N) ≤
      suPartition L N β :=
    integral_mono (integrable_const _) hint (fun U => hmin (Set.mem_univ U))
  have hconst : ∫ _ : SUCfg L N, suBoltzmann (L := L) (N := N) β U₀ ∂(suHaarProd L N) =
      suBoltzmann (L := L) (N := N) β U₀ := by
    simp [integral_const]
  linarith [suBoltzmann_pos (L := L) (N := N) β U₀]


end YangMills.DualBook
