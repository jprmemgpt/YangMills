import YangMills.DualBook.SUOSContinuumBridge
import YangMills.DualBook.RunningCoupling

/-!
# SUOSContinuumScaling — C1: The Explicit Scaling-Sequence Coordinates

**Status: Coordinate & packaging stone for the continuum arc.**

## What C1 introduces
R441 proved the infinite-volume limit at fixed lattice spacing (`a = 1`
implicit in `IEdge`). C1 introduces the explicit dyadic RG spacing ladder
`a_n = a0 * 2^(-n)` paired with the existing `RunningCoupling.r421_beta`
trajectory (`β_n = beta0 + b * n → ∞`), and packages them into
`ScalingSequence` feeding straight into `iv5_continuum_gap_reduction`.

## Docked side (unchanged from `b931d15`)
* `htend`: pointwise convergence of the OS bilinear forms along `(a_n, β_n)`.
* `hclust`: uniform weak-coupling exponential clustering with mass floor `m0 > 0`.
-/

open MeasureTheory Filter Topology YangMills RunningCoupling

namespace YangMills.DualBook

noncomputable section

/-- Dyadic RG lattice spacing ladder `a_n = a0 * 2^(-n)`. -/
def continuum_a (a0 : ℝ) (n : ℕ) : ℝ :=
  a0 * ((1 / 2 : ℝ) ^ n)

theorem continuum_a_pos {a0 : ℝ} (ha0 : 0 < a0) (n : ℕ) :
    0 < continuum_a a0 n := by
  unfold continuum_a
  exact mul_pos ha0 (pow_pos (by norm_num) n)

theorem continuum_a_strictAnti {a0 : ℝ} (ha0 : 0 < a0) :
    StrictAnti (continuum_a a0) := by
  intro m n hmn
  unfold continuum_a
  exact mul_lt_mul_of_pos_left (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hmn) ha0

theorem continuum_a_tendsto_zero (a0 : ℝ) :
    Filter.Tendsto (continuum_a a0) Filter.atTop (nhds 0) := by
  unfold continuum_a
  have hpow : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using hpow.const_mul a0

/-- Running-coupling trajectory diverges as `n → ∞` for `b > 0`. -/
theorem r421_beta_tendsto_atTop (beta0 b : ℝ) (hb : 0 < b) :
    Filter.Tendsto (r421_beta beta0 b) Filter.atTop Filter.atTop := by
  have heq : r421_beta beta0 b = fun n : ℕ => beta0 + b * (n : ℝ) := by
    funext n
    exact r421_beta_closed beta0 b n
  rw [heq]
  exact tendsto_const_nhds.add_atTop
    (Filter.Tendsto.const_mul_atTop hb tendsto_natCast_atTop_atTop)

/-- Concrete scaling sequence pairing `(a_n, r421_beta n)` with infinite-volume
    measures `νseq n` satisfying reflection invariance and OS positivity. -/
structure ScalingSequence (N : ℕ) where
  a0 : ℝ
  ha0 : 0 < a0
  beta0 : ℝ
  hbeta0 : 0 < beta0
  b : ℝ
  hb : 0 < b
  νseq : ℕ → ProbabilityMeasure (IOSCfg N)
  hrefl : ∀ n {s : Finset IEdge} {F : IOSCfg N → ℝ},
    Continuous F → IsCylinderOn N s F →
    ∫ W, F (suIReflect W) ∂(νseq n : Measure (IOSCfg N)) =
    ∫ W, F W ∂(νseq n : Measure (IOSCfg N))
  hposlaw : ∀ n {s : Finset IEdge} {F : IOSCfg N → ℝ},
    Continuous F → IsCylinderOn N s F → PosTimeSupport s →
    0 ≤ ∫ W, F W * F (suIReflect W) ∂(νseq n : Measure (IOSCfg N))

/-- Bilinear form at RG step `n` along a `ScalingSequence`. -/
def ScalingSequence.B {N : ℕ} (S : ScalingSequence N) (n : ℕ) :
    LinearOSBilinearSpace (PosCylSpace N) :=
  iv5_toLinearOSBilinear (S.νseq n) (S.hrefl n) (S.hposlaw n)

/-- Continuum mass-gap reduction along an explicit `(a_n → 0, β_n → ∞)` scaling sequence. -/
theorem scaling_continuum_gap_reduction {N : ℕ} (S : ScalingSequence N)
    (Binf : PosCylSpace N → PosCylSpace N → ℝ)
    (htend : ∀ x y : PosCylSpace N,
      Filter.Tendsto (fun n => (S.B n).B x y) Filter.atTop (nhds (Binf x y)))
    (T : ℕ → PosCylSpace N → PosCylSpace N)
    (T_zero : ∀ x, T 0 x = x)
    (T_add : ∀ s t x, T (s + t) x = T s (T t x))
    (T_add_vec : ∀ t x y, T t (x + y) = T t x + T t y)
    (T_smul_vec : ∀ t (c : ℝ) x, T t (c • x) = c • T t x)
    (T_symm : ∀ n t x y, (S.B n).B (T t x) y = (S.B n).B x (T t y))
    (hb : (continuumTransferSemigroup S.B Binf htend
      T T_zero T_add T_add_vec T_smul_vec T_symm).UniformlyBounded)
    (x : PosCylSpace N) (C m0 : ℝ) (hC : 0 ≤ C)
    (hclust : ∀ n t : ℕ, (S.B n).B (T t x) (T t x) ≤ C * Real.exp (-2 * m0 * (t : ℝ))) :
    let Lc := continuumOSBilinearSpace S.B Binf htend
    let Gc := continuumTransferSemigroup S.B Binf htend
      T T_zero T_add T_add_vec T_smul_vec T_symm
    ‖Gc.quotientTransferOp hb (osMk Lc x)‖ ≤ Real.exp (-m0) * ‖osMk Lc x‖ :=
  iv5_continuum_gap_reduction S.νseq S.hrefl S.hposlaw Binf htend
    T T_zero T_add T_add_vec T_smul_vec T_symm hb x C m0 hC hclust

end

end YangMills.DualBook
