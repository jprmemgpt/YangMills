import YangMills.DualBook.SUOSInfiniteTransfer
import YangMills.ContinuumOS

/-!
# SUOSContinuumBridge — Reduction Stone for the Continuum Arc

**Status: Reduction stone, not a proof stone.**

## Proven side (compiled at `e3cdb1f`, `v1.3.0`)
1. Packaging of the infinite-volume OS pairing `iv4_inner ν` into
   `LinearOSBilinearSpace` via `B(F, G) := (iv4_inner ν F G).re`
   (`symm` via `iv4_inner_conj_symm` + `hrefl`, `add_left` via `iv4_inner_add_left`,
   `smul_left` via `iv4_inner_smul_left`, `pos_semidef` via `iv4_positivity` + `hposlaw`).
2. Packaging of the shift semigroup `iv5_T` into `LinearOSTransferSemigroup`
   via `iv5_semigroup` and `iv5_inner_shift`.
3. Discharge of `UniformlyBounded` (`hb`) using `iv5_contraction`
   (with uniform bound `C := L.B x x` for every `n : ℕ`).

## Docked side (honest remainders for the continuum arc)
* `htend`: pointwise convergence
  `∀ x y, Filter.Tendsto (fun n => (Lseq n).B x y) Filter.atTop (nhds (Binf x y))`
  along the scaling sequence `β_n = r421_beta / r422_beta → ∞` (the Balaban-class wall).
* `hclust`: uniform exponential clustering with a positive mass floor `m0`
  `∀ n t : ℕ, (Lseq n).B (T t x) (T t x) ≤ C * Real.exp (-2 * m0 * (t : ℝ))`
  — **the deepest dock** (weak-coupling regime `β(a) → ∞`).
-/

open MeasureTheory Filter Topology YangMills

namespace YangMills.DualBook

noncomputable section

variable {N : ℕ}

/-- Real-part OS bilinear form on `PosCylSpace N` induced by `iv4_inner ν`. -/
def iv5_toLinearOSBilinear (ν : ProbabilityMeasure (IOSCfg N))
    (hrefl : ∀ {s : Finset IEdge} {F : IOSCfg N → ℝ},
      Continuous F → IsCylinderOn N s F →
      ∫ W, F (suIReflect W) ∂(ν : Measure (IOSCfg N)) = ∫ W, F W ∂(ν : Measure (IOSCfg N)))
    (hposlaw : ∀ {s : Finset IEdge} {F : IOSCfg N → ℝ},
      Continuous F → IsCylinderOn N s F → PosTimeSupport s →
      0 ≤ ∫ W, F W * F (suIReflect W) ∂(ν : Measure (IOSCfg N))) :
    LinearOSBilinearSpace (PosCylSpace N) where
  B x y := (iv4_inner ν x.1 y.1).re
  symm x y := by
    have h := iv4_inner_conj_symm (ν := ν) hrefl x.2 y.2
    simpa [Complex.conj_re] using congrArg Complex.re h
  add_left x y z := by
    have h := iv4_inner_add_left (ν := ν) x.2 y.2 z.2
    simpa [Complex.add_re] using congrArg Complex.re h
  smul_left c x y := by
    have h := iv4_inner_smul_left (ν := ν) (c : ℂ) x.2 y.2
    simpa [Complex.mul_re] using congrArg Complex.re h
  pos_semidef x := iv4_positivity (ν := ν) hposlaw x.2

/-- Continuum mass-gap reduction stone: given a sequence of infinite-volume
    measures `νseq` along a scaling trajectory (e.g. `r421_beta` / `r422_beta`),
    their reflection-invariance and OS-positivity witnesses, pointwise convergence
    `htend`, uniform boundedness `hb`, and uniform clustering `hclust`,
    `continuum_transfer_mass_gap` yields the continuum transfer-operator norm
    decay `≤ exp(-m0)`. -/
theorem iv5_continuum_gap_reduction
    (νseq : ℕ → ProbabilityMeasure (IOSCfg N))
    (hrefl : ∀ n {s : Finset IEdge} {F : IOSCfg N → ℝ},
      Continuous F → IsCylinderOn N s F →
      ∫ W, F (suIReflect W) ∂(νseq n : Measure (IOSCfg N)) =
      ∫ W, F W ∂(νseq n : Measure (IOSCfg N)))
    (hposlaw : ∀ n {s : Finset IEdge} {F : IOSCfg N → ℝ},
      Continuous F → IsCylinderOn N s F → PosTimeSupport s →
      0 ≤ ∫ W, F W * F (suIReflect W) ∂(νseq n : Measure (IOSCfg N)))
    (Binf : PosCylSpace N → PosCylSpace N → ℝ)
    (htend : ∀ x y : PosCylSpace N,
      Filter.Tendsto
        (fun n => (iv5_toLinearOSBilinear (νseq n) (hrefl n) (hposlaw n)).B x y)
        Filter.atTop (nhds (Binf x y)))
    (T : ℕ → PosCylSpace N → PosCylSpace N)
    (T_zero : ∀ x, T 0 x = x)
    (T_add : ∀ s t x, T (s + t) x = T s (T t x))
    (T_add_vec : ∀ t x y, T t (x + y) = T t x + T t y)
    (T_smul_vec : ∀ t (c : ℝ) x, T t (c • x) = c • T t x)
    (T_symm : ∀ n t x y,
      (iv5_toLinearOSBilinear (νseq n) (hrefl n) (hposlaw n)).B (T t x) y =
      (iv5_toLinearOSBilinear (νseq n) (hrefl n) (hposlaw n)).B x (T t y))
    (hb : (continuumTransferSemigroup
      (fun n => iv5_toLinearOSBilinear (νseq n) (hrefl n) (hposlaw n))
      Binf htend T T_zero T_add T_add_vec T_smul_vec T_symm).UniformlyBounded)
    (x : PosCylSpace N) (C m0 : ℝ) (hC : 0 ≤ C)
    (hclust : ∀ n t : ℕ,
      (iv5_toLinearOSBilinear (νseq n) (hrefl n) (hposlaw n)).B (T t x) (T t x) ≤
      C * Real.exp (-2 * m0 * (t : ℝ))) :
    let Lc := continuumOSBilinearSpace
      (fun n => iv5_toLinearOSBilinear (νseq n) (hrefl n) (hposlaw n)) Binf htend
    let Gc := continuumTransferSemigroup
      (fun n => iv5_toLinearOSBilinear (νseq n) (hrefl n) (hposlaw n))
      Binf htend T T_zero T_add T_add_vec T_smul_vec T_symm
    ‖Gc.quotientTransferOp hb (osMk Lc x)‖ ≤ Real.exp (-m0) * ‖osMk Lc x‖ :=
  continuum_transfer_mass_gap
    (fun n => iv5_toLinearOSBilinear (νseq n) (hrefl n) (hposlaw n)) Binf htend
    T T_zero T_add T_add_vec T_smul_vec T_symm
    hb x C m0 hC hclust

end

end YangMills.DualBook
