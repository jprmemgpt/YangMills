import YangMills.DualBook.SUOSContinuumPhysical

/-!
# SUOSContinuumClustering — C2: Uniform Weak-Coupling Clustering Margin (`hclust`)

**Status: C2 entry stone mating the physical one-loop trajectory with a uniform
exponential clustering margin certificate (`m0 > 0`).**

Given a `PhysicalMarginCertificate` holding `0 < m0` uniformly across every
dyadic RG rung `n` along `(continuum_a a0 n, r421_beta beta0 (oneLoopB N) n)`,
this module discharges `hclust` and hands straight into
`physical_continuum_gap_reduction` on the standard axioms only.
-/

open MeasureTheory Filter Topology YangMills RunningCoupling

namespace YangMills.DualBook

noncomputable section

/-- Uniform exponential clustering margin certificate along the physical
    one-loop SU(N) scaling trajectory, matched to the dyadic RG rungs `n`. -/
structure PhysicalMarginCertificate {N : ℕ} [NeZero N]
    (a0 : ℝ) (ha0 : 0 < a0)
    (beta0 : ℝ) (hbeta0 : 0 < beta0)
    (νseq : ℕ → ProbabilityMeasure (IOSCfg N))
    (φ : ℕ → ℕ → ℕ)
    (hφ : ∀ n, StrictMono (φ n))
    (hconv : ∀ n, Tendsto (fun k => iv2_nuM_seq N (r421_beta beta0 (oneLoopB N) n) (φ n k))
      atTop (𝓝 (νseq n)))
    (T : ℕ → PosCylSpace N → PosCylSpace N)
    (x : PosCylSpace N) where
  C : ℝ
  hC : 0 ≤ C
  m0 : ℝ
  hm0 : 0 < m0
  bound : ∀ n t : ℕ,
    let S := mkPhysicalScalingSequence a0 ha0 beta0 hbeta0 νseq φ hφ hconv
    (S.B n).B (T t x) (T t x) ≤ C * Real.exp (-2 * m0 * (t : ℝ))

/-- Any rung-uniform lower bound `m0 ≤ m n` yields the uniform `m0` clustering bound. -/
theorem uniform_floor_clustering {N : ℕ} [NeZero N]
    (S : ScalingSequence N)
    (T : ℕ → PosCylSpace N → PosCylSpace N)
    (x : PosCylSpace N)
    (C m0 : ℝ) (hC : 0 ≤ C)
    (m : ℕ → ℝ) (hm_floor : ∀ n, m0 ≤ m n)
    (hbound_n : ∀ n t : ℕ, (S.B n).B (T t x) (T t x) ≤ C * Real.exp (-2 * m n * (t : ℝ))) :
    ∀ n t : ℕ, (S.B n).B (T t x) (T t x) ≤ C * Real.exp (-2 * m0 * (t : ℝ)) := by
  intro n t
  refine le_trans (hbound_n n t) ?_
  apply mul_le_mul_of_nonneg_left _ hC
  apply Real.exp_le_exp.mpr
  have ht : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
  nlinarith [hm_floor n]

/-- Physical continuum mass-gap reduction discharged from a `PhysicalMarginCertificate`. -/
theorem physical_gap_from_margin_cert {N : ℕ} [NeZero N]
    (a0 : ℝ) (ha0 : 0 < a0)
    (beta0 : ℝ) (hbeta0 : 0 < beta0)
    (νseq : ℕ → ProbabilityMeasure (IOSCfg N))
    (φ : ℕ → ℕ → ℕ)
    (hφ : ∀ n, StrictMono (φ n))
    (hconv : ∀ n, Tendsto (fun k => iv2_nuM_seq N (r421_beta beta0 (oneLoopB N) n) (φ n k))
      atTop (𝓝 (νseq n)))
    (Binf : PosCylSpace N → PosCylSpace N → ℝ)
    (htend : ∀ x y : PosCylSpace N,
      let S := mkPhysicalScalingSequence a0 ha0 beta0 hbeta0 νseq φ hφ hconv
      Filter.Tendsto (fun n => (S.B n).B x y) Filter.atTop (nhds (Binf x y)))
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
    (cert : PhysicalMarginCertificate a0 ha0 beta0 hbeta0 νseq φ hφ hconv T x) :
    let S := mkPhysicalScalingSequence a0 ha0 beta0 hbeta0 νseq φ hφ hconv
    let Lc := continuumOSBilinearSpace S.B Binf htend
    let Gc := continuumTransferSemigroup S.B Binf htend
      T T_zero T_add T_add_vec T_smul_vec T_symm
    ‖Gc.quotientTransferOp hbound (osMk Lc x)‖ ≤ Real.exp (-cert.m0) * ‖osMk Lc x‖ :=
  physical_continuum_gap_reduction a0 ha0 beta0 hbeta0 νseq φ hφ hconv
    Binf htend T T_zero T_add T_add_vec T_smul_vec T_symm hbound x cert.C cert.m0 cert.hC cert.bound

end

end YangMills.DualBook
