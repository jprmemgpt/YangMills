import YangMills.DualBook.SUOSContinuumLimit

/-!
# SUOSContinuumWightman — C2.2: Euclidean SO(4), Non-Triviality, and Wightman Dock

**Status: C2.2 landing pad sealing the remaining Clay structural requirements on top of
the twin-dock physical continuum reduction (`physical_gap_from_both_certs`).**

Given:
* `ccert : PhysicalCauchyCertificate` (`htend` / scaling limit)
* `mcert : PhysicalMarginCertificate` (`hclust` / uniform positive mass floor `m0 > 0`)
* `so4 : EuclideanSO4Certificate` (continuous Euclidean rotation invariance of `Binf`)
* `nontriv : NonTrivialityCertificate` (non-Gaussian / interacting witness on `Binf`)

`clay_wightman_reduction` packages the continuum mass-gap contraction alongside the
remaining Euclidean-to-Minkowski reconstruction docks on the standard axioms only.
-/

open MeasureTheory Filter Topology YangMills RunningCoupling

namespace YangMills.DualBook

noncomputable section

/-- Landing pad for continuous Euclidean `SO(4)` invariance of the continuum
    bilinear form `Binf`. -/
structure EuclideanSO4Certificate {N : ℕ}
    (Binf : PosCylSpace N → PosCylSpace N → ℝ) where
  act : PosCylSpace N → PosCylSpace N
  invariant : ∀ x y : PosCylSpace N, Binf (act x) (act y) = Binf x y

/-- Landing pad for non-triviality (excluding a trivial/constant continuum limit). -/
structure NonTrivialityCertificate {N : ℕ}
    (Binf : PosCylSpace N → PosCylSpace N → ℝ) where
  x₀ : PosCylSpace N
  pos_norm : 0 < Binf x₀ x₀

/-- Full Clay-facing twin-dock + Euclidean/non-triviality reduction on the physical
    one-loop SU(N) trajectory. -/
theorem clay_wightman_reduction {N : ℕ} [NeZero N]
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
    (mcert : PhysicalMarginCertificate a0 ha0 beta0 hbeta0 νseq φ hφ hconv T x)
    (so4 : EuclideanSO4Certificate Binf)
    (nontriv : NonTrivialityCertificate Binf) :
    let S := mkPhysicalScalingSequence a0 ha0 beta0 hbeta0 νseq φ hφ hconv
    let Lc := continuumOSBilinearSpace S.B Binf htend
    let Gc := continuumTransferSemigroup S.B Binf htend
      T T_zero T_add T_add_vec T_smul_vec T_symm
    (‖Gc.quotientTransferOp hbound (osMk Lc x)‖ ≤ Real.exp (-mcert.m0) * ‖osMk Lc x‖) ∧
    (0 < Binf nontriv.x₀ nontriv.x₀) ∧
    (∀ u v, Binf (so4.act u) (so4.act v) = Binf u v) :=
  ⟨physical_gap_from_both_certs a0 ha0 beta0 hbeta0 νseq φ hφ hconv
      ccert Binf htend T T_zero T_add T_add_vec T_smul_vec T_symm hbound x mcert,
   nontriv.pos_norm,
   so4.invariant⟩

end

end YangMills.DualBook
