import YangMills.DualBook.SUOSContinuumInstantiation

/-!
# SUOSContinuumPhysical — C1.3: Physical One-Loop Asymptotic-Freedom Specialization

Freezes the running-coupling step `b` in `mkScalingSequence` to the 4D SU(N)
one-loop asymptotic-freedom coefficient along the dyadic lattice ladder
`a_n = a0 * 2^(-n)`:

  `oneLoopB N := (11 * (N : ℝ) / (24 * Real.pi ^ 2)) * Real.log 2`

For `N ≥ 1` (`[NeZero N]`), `0 < oneLoopB N` is proved unconditionally, yielding
`mkPhysicalScalingSequence` and `physical_continuum_gap_reduction` on the exact
standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

open MeasureTheory Filter Topology YangMills RunningCoupling

namespace YangMills.DualBook

noncomputable section

/-- One-loop asymptotic-freedom coupling step per dyadic blocking (`a_n → a_n / 2`)
    for 4D pure SU(N) Yang–Mills theory. -/
def oneLoopB (N : ℕ) : ℝ :=
  (11 * (N : ℝ) / (24 * Real.pi ^ 2)) * Real.log 2

theorem oneLoopB_pos (N : ℕ) [NeZero N] : 0 < oneLoopB N := by
  unfold oneLoopB
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  positivity

/-- Concrete `ScalingSequence N` specialized to the one-loop asymptotic-freedom
    trajectory `β_n = beta0 + oneLoopB N * n` along `a_n = a0 * 2^(-n)`. -/
def mkPhysicalScalingSequence {N : ℕ} [NeZero N]
    (a0 : ℝ) (ha0 : 0 < a0)
    (beta0 : ℝ) (hbeta0 : 0 < beta0)
    (νseq : ℕ → ProbabilityMeasure (IOSCfg N))
    (φ : ℕ → ℕ → ℕ)
    (hφ : ∀ n, StrictMono (φ n))
    (hconv : ∀ n, Tendsto (fun k => iv2_nuM_seq N (r421_beta beta0 (oneLoopB N) n) (φ n k))
      atTop (𝓝 (νseq n))) :
    ScalingSequence N :=
  mkScalingSequence a0 ha0 beta0 hbeta0 (oneLoopB N) (oneLoopB_pos N) νseq φ hφ hconv

/-- Continuum mass-gap reduction specialized to the physical one-loop SU(N) trajectory. -/
theorem physical_continuum_gap_reduction {N : ℕ} [NeZero N]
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
    (x : PosCylSpace N) (C m0 : ℝ) (hC : 0 ≤ C)
    (hclust : ∀ n t : ℕ,
      let S := mkPhysicalScalingSequence a0 ha0 beta0 hbeta0 νseq φ hφ hconv
      (S.B n).B (T t x) (T t x) ≤ C * Real.exp (-2 * m0 * (t : ℝ))) :
    let S := mkPhysicalScalingSequence a0 ha0 beta0 hbeta0 νseq φ hφ hconv
    let Lc := continuumOSBilinearSpace S.B Binf htend
    let Gc := continuumTransferSemigroup S.B Binf htend
      T T_zero T_add T_add_vec T_smul_vec T_symm
    ‖Gc.quotientTransferOp hbound (osMk Lc x)‖ ≤ Real.exp (-m0) * ‖osMk Lc x‖ :=
  r441_continuum_gap_reduction a0 ha0 beta0 hbeta0 (oneLoopB N) (oneLoopB_pos N)
    νseq φ hφ hconv Binf htend T T_zero T_add T_add_vec T_smul_vec T_symm hbound x C m0 hC hclust

end

end YangMills.DualBook
