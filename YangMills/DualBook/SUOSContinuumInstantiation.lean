import YangMills.DualBook.SUOSContinuumScaling

/-!
# SUOSContinuumInstantiation — C1.2: Concrete R441 Scaling Sequence

**Status: Instantiation stone closing the open `νseq` / `hrefl` / `hposlaw` seats in `ScalingSequence N`.**

Given a family of infinite-volume measures `νseq n` obtained as subsequential weak limits
of `iv2_nuM_seq N (r421_beta beta0 b n)` via `hφ n` and `hconv n`, this module discharges
both `hrefl` and `hposlaw` directly from `iv5_wiring_reflect` and `iv5_wiring_pos`
and hands the resulting concrete `ScalingSequence N` straight into
`scaling_continuum_gap_reduction`.
-/

open MeasureTheory Filter Topology YangMills RunningCoupling

namespace YangMills.DualBook

noncomputable section

/-- Concrete `ScalingSequence N` built from R441 infinite-volume subsequential weak limits
    along the `(continuum_a a0 n, r421_beta beta0 b n)` trajectory. -/
def mkScalingSequence {N : ℕ}
    (a0 : ℝ) (ha0 : 0 < a0)
    (beta0 : ℝ) (hbeta0 : 0 < beta0)
    (b : ℝ) (hb : 0 < b)
    (νseq : ℕ → ProbabilityMeasure (IOSCfg N))
    (φ : ℕ → ℕ → ℕ)
    (hφ : ∀ n, StrictMono (φ n))
    (hconv : ∀ n, Tendsto (fun k => iv2_nuM_seq N (r421_beta beta0 b n) (φ n k))
      atTop (𝓝 (νseq n))) :
    ScalingSequence N where
  a0 := a0
  ha0 := ha0
  beta0 := beta0
  hbeta0 := hbeta0
  b := b
  hb := hb
  νseq := νseq
  hrefl n := iv5_wiring_reflect (hφ n) (hconv n)
  hposlaw n := iv5_wiring_pos (r421_beta_pos beta0 b hbeta0 hb n).le (hφ n) (hconv n)

/-- Continuum mass-gap reduction instantiated on the concrete R441 scaling sequence. -/
theorem r441_continuum_gap_reduction {N : ℕ}
    (a0 : ℝ) (ha0 : 0 < a0)
    (beta0 : ℝ) (hbeta0 : 0 < beta0)
    (b : ℝ) (hb : 0 < b)
    (νseq : ℕ → ProbabilityMeasure (IOSCfg N))
    (φ : ℕ → ℕ → ℕ)
    (hφ : ∀ n, StrictMono (φ n))
    (hconv : ∀ n, Tendsto (fun k => iv2_nuM_seq N (r421_beta beta0 b n) (φ n k))
      atTop (𝓝 (νseq n)))
    (Binf : PosCylSpace N → PosCylSpace N → ℝ)
    (htend : ∀ x y : PosCylSpace N,
      let S := mkScalingSequence a0 ha0 beta0 hbeta0 b hb νseq φ hφ hconv
      Filter.Tendsto (fun n => (S.B n).B x y) Filter.atTop (nhds (Binf x y)))
    (T : ℕ → PosCylSpace N → PosCylSpace N)
    (T_zero : ∀ x, T 0 x = x)
    (T_add : ∀ s t x, T (s + t) x = T s (T t x))
    (T_add_vec : ∀ t x y, T t (x + y) = T t x + T t y)
    (T_smul_vec : ∀ t (c : ℝ) x, T t (c • x) = c • T t x)
    (T_symm : ∀ n t x y,
      let S := mkScalingSequence a0 ha0 beta0 hbeta0 b hb νseq φ hφ hconv
      (S.B n).B (T t x) y = (S.B n).B x (T t y))
    (hbound :
      let S := mkScalingSequence a0 ha0 beta0 hbeta0 b hb νseq φ hφ hconv
      (continuumTransferSemigroup S.B Binf htend
        T T_zero T_add T_add_vec T_smul_vec T_symm).UniformlyBounded)
    (x : PosCylSpace N) (C m0 : ℝ) (hC : 0 ≤ C)
    (hclust : ∀ n t : ℕ,
      let S := mkScalingSequence a0 ha0 beta0 hbeta0 b hb νseq φ hφ hconv
      (S.B n).B (T t x) (T t x) ≤ C * Real.exp (-2 * m0 * (t : ℝ))) :
    let S := mkScalingSequence a0 ha0 beta0 hbeta0 b hb νseq φ hφ hconv
    let Lc := continuumOSBilinearSpace S.B Binf htend
    let Gc := continuumTransferSemigroup S.B Binf htend
      T T_zero T_add T_add_vec T_smul_vec T_symm
    ‖Gc.quotientTransferOp hbound (osMk Lc x)‖ ≤ Real.exp (-m0) * ‖osMk Lc x‖ :=
  scaling_continuum_gap_reduction
    (mkScalingSequence a0 ha0 beta0 hbeta0 b hb νseq φ hφ hconv)
    Binf htend T T_zero T_add T_add_vec T_smul_vec T_symm hbound x C m0 hC hclust

end

end YangMills.DualBook
