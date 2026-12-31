import YangMills.DualBook.SUOSContinuumWightman

/-!
# SUOSCertMargin — Room 1: Constructor for `PhysicalMarginCertificate`

Builds a `PhysicalMarginCertificate` from a rung-uniform positive mass floor
`m0 ≤ m n` (the exact target of the Arb/FLINT cell-level R77D / strip-positivity rig).
-/

open MeasureTheory Filter Topology YangMills RunningCoupling

namespace YangMills.DualBook

noncomputable section

/-- Build a `PhysicalMarginCertificate` from rung-wise exponential bounds with a
    uniform positive floor `0 < m0 ≤ m n`. -/
def mkPhysicalMarginCertificate {N : ℕ} [NeZero N]
    (a0 : ℝ) (ha0 : 0 < a0)
    (beta0 : ℝ) (hbeta0 : 0 < beta0)
    (νseq : ℕ → ProbabilityMeasure (IOSCfg N))
    (φ : ℕ → ℕ → ℕ)
    (hφ : ∀ n, StrictMono (φ n))
    (hconv : ∀ n, Tendsto (fun k => iv2_nuM_seq N (r421_beta beta0 (oneLoopB N) n) (φ n k))
      atTop (𝓝 (νseq n)))
    (T : ℕ → PosCylSpace N → PosCylSpace N)
    (x : PosCylSpace N)
    (C m0 : ℝ) (hC : 0 ≤ C) (hm0 : 0 < m0)
    (m : ℕ → ℝ) (hm_floor : ∀ n, m0 ≤ m n)
    (hbound_n : ∀ n t : ℕ,
      let S := mkPhysicalScalingSequence a0 ha0 beta0 hbeta0 νseq φ hφ hconv
      (S.B n).B (T t x) (T t x) ≤ C * Real.exp (-2 * m n * (t : ℝ))) :
    PhysicalMarginCertificate a0 ha0 beta0 hbeta0 νseq φ hφ hconv T x where
  C := C
  hC := hC
  m0 := m0
  hm0 := hm0
  bound := uniform_floor_clustering
    (mkPhysicalScalingSequence a0 ha0 beta0 hbeta0 νseq φ hφ hconv)
    T x C m0 hC m hm_floor hbound_n

end

end YangMills.DualBook
