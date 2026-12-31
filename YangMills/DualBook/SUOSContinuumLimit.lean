import YangMills.DualBook.SUOSContinuumClustering

/-!
# SUOSContinuumLimit — C2.1: The `htend` Cauchy / Convergence Dock

**Status: Parallel C2 dock mating the physical one-loop trajectory with a
pointwise Cauchy convergence certificate (`htend`).**

Given a `PhysicalCauchyCertificate` bounding `|(S.B m).B x y - (S.B n).B x y|`
by a vanishing modulus `eps x y n → 0`, completeness of `ℝ` produces the
limit bilinear form `Binf x y` and discharges `htend` directly into
`physical_gap_from_margin_cert`.
-/

open MeasureTheory Filter Topology YangMills RunningCoupling

namespace YangMills.DualBook

noncomputable section

/-- Pointwise Cauchy convergence certificate along the physical one-loop SU(N)
    scaling trajectory, matched to the dyadic RG rungs `n`. -/
structure PhysicalCauchyCertificate {N : ℕ} [NeZero N]
    (a0 : ℝ) (ha0 : 0 < a0)
    (beta0 : ℝ) (hbeta0 : 0 < beta0)
    (νseq : ℕ → ProbabilityMeasure (IOSCfg N))
    (φ : ℕ → ℕ → ℕ)
    (hφ : ∀ n, StrictMono (φ n))
    (hconv : ∀ n, Tendsto (fun k => iv2_nuM_seq N (r421_beta beta0 (oneLoopB N) n) (φ n k))
      atTop (𝓝 (νseq n))) where
  eps : PosCylSpace N → PosCylSpace N → ℕ → ℝ
  heps_tendsto : ∀ x y, Tendsto (eps x y) atTop (𝓝 0)
  hdiff : ∀ x y m n, m ≤ n →
    let S := mkPhysicalScalingSequence a0 ha0 beta0 hbeta0 νseq φ hφ hconv
    |(S.B n).B x y - (S.B m).B x y| ≤ eps x y m

/-- Completeness of `ℝ` upgrades a `PhysicalCauchyCertificate` into a genuine
    pointwise limit `Binf` along the physical one-loop trajectory. -/
theorem exists_Binf_of_cauchy_cert {N : ℕ} [NeZero N]
    (a0 : ℝ) (ha0 : 0 < a0)
    (beta0 : ℝ) (hbeta0 : 0 < beta0)
    (νseq : ℕ → ProbabilityMeasure (IOSCfg N))
    (φ : ℕ → ℕ → ℕ)
    (hφ : ∀ n, StrictMono (φ n))
    (hconv : ∀ n, Tendsto (fun k => iv2_nuM_seq N (r421_beta beta0 (oneLoopB N) n) (φ n k))
      atTop (𝓝 (νseq n)))
    (ccert : PhysicalCauchyCertificate a0 ha0 beta0 hbeta0 νseq φ hφ hconv) :
    let S := mkPhysicalScalingSequence a0 ha0 beta0 hbeta0 νseq φ hφ hconv
    ∃ Binf : PosCylSpace N → PosCylSpace N → ℝ,
      ∀ x y : PosCylSpace N,
        Tendsto (fun n => (S.B n).B x y) atTop (𝓝 (Binf x y)) := by
  intro S
  have hpoint : ∀ x y : PosCylSpace N,
      ∃ L : ℝ, Tendsto (fun n => (S.B n).B x y) atTop (𝓝 L) := by
    intro x y
    apply cauchySeq_tendsto_of_complete
    rw [Metric.cauchySeq_iff]
    intro δ hδ
    have hev : ∀ᶠ m in atTop, ccert.eps x y m < δ :=
      (ccert.heps_tendsto x y).eventually (gt_mem_nhds hδ)
    obtain ⟨M, hM⟩ := eventually_atTop.mp hev
    refine ⟨M, fun n hn m hm => ?_⟩
    rw [Real.dist_eq]
    rcases le_total m n with hmn | hnm
    · exact lt_of_le_of_lt (ccert.hdiff x y m n hmn) (hM m hm)
    · rw [abs_sub_comm]
      exact lt_of_le_of_lt (ccert.hdiff x y n m hnm) (hM n hn)
  choose Binf hBinf using hpoint
  exact ⟨Binf, hBinf⟩

/-- Twin-dock reduction: given both a `PhysicalCauchyCertificate` (`htend`) and a
    `PhysicalMarginCertificate` (`hclust`), the continuum transfer operator
    satisfies the exponential mass-gap contraction on the physical one-loop trajectory. -/
theorem physical_gap_from_both_certs {N : ℕ} [NeZero N]
    (a0 : ℝ) (ha0 : 0 < a0)
    (beta0 : ℝ) (hbeta0 : 0 < beta0)
    (νseq : ℕ → ProbabilityMeasure (IOSCfg N))
    (φ : ℕ → ℕ → ℕ)
    (hφ : ∀ n, StrictMono (φ n))
    (hconv : ∀ n, Tendsto (fun k => iv2_nuM_seq N (r421_beta beta0 (oneLoopB N) n) (φ n k))
      atTop (𝓝 (νseq n)))
    (ccert : PhysicalCauchyCertificate a0 ha0 beta0 hbeta0 νseq φ hφ hconv)
    (Binf : PosCylSpace N → PosCylSpace N → ℝ)
    (htend : ∀ x y : PosCylSpace N,
      let S := mkPhysicalScalingSequence a0 ha0 beta0 hbeta0 νseq φ hφ hconv
      Tendsto (fun n => (S.B n).B x y) atTop (𝓝 (Binf x y)))
    (T : ℕ → PosCylSpace N → PosCylSpace N)
    (T_zero : ∀ x, T 0 x = x)
    (T_add : ∀ s t x, T (s + t) x = T s (T t x))
    (T_add_vec : ∀ t x y, T t (x + y) = T t x + T t y)
    (T_smul_vec : ∀ t (c : ℝ) x, T t (c • x) = c • T t x)
    (T_symm : ∀ n t x y,
      let S := mkPhysicalScalingSequence a0 ha0 beta0 hbeta0 νseq φ hφ hconv
      (S.B n).B (T t x) y = (S.B n).B x (T t y))
    (hbound :
      let S := mkPhysicalScalingSequence a0 ha0 beta0 hbeta0 νseq φ hφ hconv
      (continuumTransferSemigroup S.B Binf htend
        T T_zero T_add T_add_vec T_smul_vec T_symm).UniformlyBounded)
    (x : PosCylSpace N)
    (mcert : PhysicalMarginCertificate a0 ha0 beta0 hbeta0 νseq φ hφ hconv T x) :
    let S := mkPhysicalScalingSequence a0 ha0 beta0 hbeta0 νseq φ hφ hconv
    let Lc := continuumOSBilinearSpace S.B Binf htend
    let Gc := continuumTransferSemigroup S.B Binf htend
      T T_zero T_add T_add_vec T_smul_vec T_symm
    ‖Gc.quotientTransferOp hbound (osMk Lc x)‖ ≤ Real.exp (-mcert.m0) * ‖osMk Lc x‖ :=
  physical_gap_from_margin_cert a0 ha0 beta0 hbeta0 νseq φ hφ hconv
    Binf htend T T_zero T_add T_add_vec T_smul_vec T_symm hbound x mcert

end

end YangMills.DualBook
