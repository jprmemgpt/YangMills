import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Bucket A Discharge: `TraceTest.amplitudePositive`

Proves `0 < 3 * finrank ℝ g / π^4` for any nontrivial finite-dimensional
real Lie algebra `g`, plus the `SU(N)` specialization (`dim su(N) = N^2 - 1`
for `N ≥ 2`), depending only on standard Lean axioms.
-/

namespace YangMills.DualBook

/-- Bucket A discharge of `TraceTest.amplitudePositive` (general form):
    For any nontrivial finite-dimensional real Lie algebra `g`,
    `0 < 3 * finrank ℝ g / π^4`. -/
theorem traceTest_amplitudePositive
    (g : Type*) [AddCommGroup g] [Module ℝ g] [Module.Finite ℝ g] [Nontrivial g] :
    (0 : ℝ) < 3 * (Module.finrank ℝ g : ℝ) / Real.pi ^ 4 := by
  have hdim : 0 < Module.finrank ℝ g := Module.finrank_pos
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- Bucket A discharge of `TraceTest.amplitudePositive` (`SU(N)` specialization,
    `dim su(N) = N^2 - 1` for `N ≥ 2`). -/
theorem traceTest_amplitudePositive_suN (N : ℕ) (hN : 2 ≤ N) :
    (0 : ℝ) < 3 * ((N ^ 2 - 1 : ℕ) : ℝ) / Real.pi ^ 4 := by
  have hdim : 0 < N ^ 2 - 1 := by
    have : 4 ≤ N ^ 2 := by nlinarith
    omega
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

end YangMills.DualBook
