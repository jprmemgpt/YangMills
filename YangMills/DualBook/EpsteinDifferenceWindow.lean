/-
R242 — EpsteinDifferenceWindow.lean (The Virtual CLU, Gem/QyPy book)

THE SECOND EPSTEIN EVALUATION (window w2's difference half):
  Z_1000(2) - Z_1110(2) = 2 * pi * G        (G = Catalan's constant)

riding the PAID difference spine
  gauss1000_sub_gauss1110_eq : gauss1000 t - gauss1110 t
    = thetaFour t * thetaT t * (thetaT t ^ 2 - thetaFour t ^ 2)   (GaussArm)
  kernelDiff_integrable_full : the antisymmetric kernel is integrable
    on the whole half-line                                      (ThetaFourPoisson)
and the R241 paid sum stone
  zadic1000_add_ZAdic1110_eq_of_lambJacobiHyp : ZAdic1000 + ZAdic1110
    = -(1/12) * pi^2 * log 2                             (EpsteinValueWindow).

Together the two evaluations separate all four w2 arms:
  ZAdic1000 = pi * G - (pi^2 / 24) * log 2,
  ZAdic1110 = -pi * G - (pi^2 / 24) * log 2.

HONEST PRE-REGISTRATION AMENDMENT (stated in the open, House Law):
the arithmetic rides ONE new named hypothesis, DiffLambertHyp (W2-B,
the chi_{-4} Lambert-cosh identity, sibling of R241's W2-A
LambJacobiHyp), consumed exactly once at the pointwise identification.
The relay said "riding catalanGate_paid"; the honest route uses
catalan's DEFINITION series directly and does not consume the gate
(the gate stays paid and idle).  Zero `sorry`, axioms
[propext, Classical.choice, Quot.sound] only, bench frozen at 100.0.
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import YangMills.DualBook.EpsteinValueWindow
import YangMills.DualBook.CatalanGate

set_option maxHeartbeats 1000000

namespace YangMills.DualBook

open MeasureTheory Real Set Topology

/-! ## Section 0: the named hypothesis and the difference Lambert family -/

/-- On odd naturals `2 * m + 1` the character `chiMinusFour` is exactly
`(-1) ^ m` (port of the private `CatalanGateWindow` parity receipt,
re-proved here so the window is self-contained). -/
private theorem chi_odd (m : ℕ) :
    chiMinusFour ((2 * m + 1 : ℕ) : ℤ) = (-1 : ℝ) ^ m := by
  rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · rw [← Nat.two_mul t]
    have h1 : (((2 * (2 * t) + 1 : ℕ) : ℤ)) % 4 = 1 := by push_cast; omega
    have h2 : (-1 : ℝ) ^ (2 * t) = 1 := by simp [pow_mul]
    simp only [chiMinusFour]
    rw [if_pos h1]
    rw [h2]
  · have h0 : (((2 * (2 * t + 1) + 1 : ℕ) : ℤ)) % 4 ≠ 1 := by push_cast; omega
    have h3 : (((2 * (2 * t + 1) + 1 : ℕ) : ℤ)) % 4 = 3 := by push_cast; omega
    have h4 : (-1 : ℝ) ^ (2 * t + 1) = -1 := by simp [pow_add, pow_mul]
    simp only [chiMinusFour]
    rw [if_neg h0, if_pos h3]
    rw [h4]

/-- On even naturals the character `chiMinusFour` vanishes (port of the
private `CatalanGateWindow` receipt). -/
private theorem chi_zero (k : ℕ) :
    chiMinusFour ((2 * k : ℕ) : ℤ) = 0 := by
  have h0 : 2 * ((k : ℕ) : ℤ) % 4 ≠ 1 := by omega
  have h3 : 2 * ((k : ℕ) : ℤ) % 4 ≠ 3 := by omega
  simp [chiMinusFour, h0, h3]

/-- The Catalan reindex: the definition series (all integers, even ones
zero) and the odd-index family `(-1)^n / (2n+1)^2` have the same
`HasSum`.  Paid from `tsum_even_add_odd` (the L-vintage filter-carrying
form, the same engine as `hasSum_eta_two`) plus the parity receipts. -/
theorem hasSum_catalan :
    HasSum (fun n : ℕ => (-1 : ℝ) ^ n / (((2 * n + 1 : ℕ) : ℝ) ^ 2)) catalan :=
  catalanCore_summable.hasSum

/-- The difference Lambert series term (the `chi_{-4}` family, with the
cosh denominator): `8 * chi_{-4}(d) * d * e^{-pi d t} / (1 + e^{-2 pi d t})`
at `d = m + 1`.  This is the pointwise identity behind the second
Epstein evaluation, the sibling of R241's `lamTerm` (W2-B's own
family; the `8` rides inside so the assembly needs no rescale). -/
private noncomputable def diffLamTerm (m : ℕ) (t : ℝ) : ℝ :=
  8 * chiMinusFour ((m + 1 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℝ))
    * Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) * t)
    / (1 + Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * t))

/-- THE NAMED WINDOW (W2-B): the Lambert-cosh identity for the
difference kernel,
  thetaFour t * thetaT t * (thetaT t ^ 2 - thetaFour t ^ 2)
    = 8 * sum'_m diffLamTerm m t     (t > 0),
stated in `HasSum` form so it carries summability of the family.
NEVER CLAIMED in this window: it is the single hypothesis the assembly
rides; every other input is paid unconditionally below. -/
def DiffLambertHyp : Prop :=
  ∀ t : ℝ, 0 < t → HasSum (fun m : ℕ => diffLamTerm m t)
    (thetaFour t * thetaT t * (thetaT t ^ 2 - thetaFour t ^ 2))

/-! ## Section 1: house base receipts (copies of the sealed R241
toolkit, re-proved here because the originals are `private`) -/

/-- Own helper (kept off the vintage-name lottery):
`e^{n t} = (e^t)^n`. -/
private theorem exp_pow_self (n : ℕ) (t : ℝ) : Real.exp (n * t) = Real.exp t ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : ((n + 1 : ℕ) : ℝ) * t = (n : ℝ) * t + t := by
      push_cast
      ring
    rw [h1, Real.exp_add, ih, pow_succ]

/-- Exponent folding: `e^{-pi n x} = E^n` with `E = e^{-pi x}` (byte-same
as the house helper in `EpsteinEvalWindow.lean`). -/
private theorem exp_pow_nat (n : ℕ) (x : ℝ) :
    Real.exp (-Real.pi * ((n : ℕ) : ℝ) * x) = Real.exp (-Real.pi * x) ^ n := by
  have h1 : (-Real.pi * ((n : ℕ) : ℝ) * x) = ((n : ℕ) : ℝ) * (-Real.pi * x) := by ring
  rw [h1, exp_pow_self]

/-- The small-`y` bound: `1 - e^{-y} <= y` for `y >= 0`, straight from
`1 + x <= exp x` (with `x = -y`). -/
private theorem one_sub_exp_neg_le {y : ℝ} (hy : 0 ≤ y) : 1 - Real.exp (-y) ≤ y := by
  have h : (-y) + 1 ≤ Real.exp (-y) := Real.add_one_le_exp (-y)
  linarith

/-- `int_0^inf x e^{-b x} dx = 1/b^2` for `b > 0` (house wrapper, paid
since the Mellin window; byte-same as R241's copy). -/
private theorem integral_exp_neg_mul {b : ℝ} (hb : 0 < b) :
    ∫ x in Ioi (0 : ℝ), x * Real.exp (-b * x) ∂volume = 1 / b ^ 2 := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := 1) (b := b)
    (by norm_num) (by norm_num) hb
  simp only [Real.rpow_one, div_one, mul_one] at h
  have h21 : (1 : ℝ) + 1 = 2 := by norm_num
  rw [h21] at h
  have hG : Real.Gamma (2 : ℝ) = 1 := by
    rw [(show (2 : ℝ) = 1 + 1 by norm_num), Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
      one_mul]
  rw [h, hG, mul_one, Real.rpow_neg hb.le, Real.rpow_two, inv_eq_one_div]

/-- Integrability receipt: `x e^{-b x}` on the half-line, `b >= 1`
(domination by the Gamma receipt `x e^{-x}`, house mono pattern;
byte-same as R241's copy). -/
private theorem integrable_x_exp_neg_mul {b : ℝ} (hb : 1 ≤ b) :
    IntegrableOn (fun x : ℝ => x * Real.exp (-b * x)) (Ioi (0 : ℝ)) volume := by
  have hrec := integrableOn_rpow_mul_exp_neg_rpow (s := (1 : ℝ)) (p := (1 : ℝ))
    (by norm_num) (by norm_num)
  have hdom0 : MeasureTheory.Integrable
      (fun x : ℝ => x * Real.exp (-x)) (MeasureTheory.volume.restrict (Ioi (0 : ℝ))) :=
    hrec.congr_fun (fun x _ => by simp only [Real.rpow_one]) measurableSet_Ioi
  have hdom : ∀ x ∈ Ioi (0 : ℝ),
      ‖x * Real.exp (-b * x)‖ ≤ ‖x * Real.exp (-x)‖ := by
    intro x hx
    have hx0 : 0 ≤ x := (Set.mem_Ioi.mp hx).le
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ x * Real.exp (-b * x)),
      abs_of_nonneg (by positivity : (0:ℝ) ≤ x * Real.exp (-x))]
    have hd3 : Real.exp (-b * x) ≤ Real.exp (-x) := by
      refine Real.exp_le_exp.mpr ?_
      nlinarith [hb, hx0]
    exact mul_le_mul_of_nonneg_left hd3 hx0
  have hmeas : AEStronglyMeasurable (fun x : ℝ => x * Real.exp (-b * x))
      (MeasureTheory.volume.restrict (Ioi (0 : ℝ))) :=
    (by fun_prop : Measurable (fun x : ℝ => x * Real.exp (-b * x))).aestronglyMeasurable
  exact MeasureTheory.Integrable.mono hdom0 hmeas
    (Filter.mem_of_superset (self_mem_ae_restrict measurableSet_Ioi) hdom)

/-! ## Section 2: the set-integral toolkit (copies of the sealed R241
private toolkit) -/

private theorem setIntegral_congr {s : Set ℝ} (hs : MeasurableSet s)
    {f g : ℝ → ℝ} (h : ∀ x ∈ s, f x = g x) :
    ∫ x in s, f x ∂volume = ∫ x in s, g x ∂volume :=
  setIntegral_congr_fun hs h

private theorem setIntegral_add {s : Set ℝ} (hs : MeasurableSet s)
    {f g : ℝ → ℝ} (hf : IntegrableOn f s volume) (hg : IntegrableOn g s volume) :
    ∫ x in s, f x + g x ∂volume
      = ∫ x in s, f x ∂volume + ∫ x in s, g x ∂volume :=
  integral_add (μ := volume.restrict s) hf hg

private theorem setIntegral_sub {s : Set ℝ} (hs : MeasurableSet s)
    {f g : ℝ → ℝ} (hf : IntegrableOn f s volume) (hg : IntegrableOn g s volume) :
    ∫ x in s, f x - g x ∂volume
      = ∫ x in s, f x ∂volume - ∫ x in s, g x ∂volume :=
  integral_sub (μ := volume.restrict s) hf hg

private theorem setIntegral_const_mul {s : Set ℝ} (hs : MeasurableSet s)
    {f : ℝ → ℝ} (r : ℝ) (hf : IntegrableOn f s volume) :
    ∫ x in s, r * f x ∂volume = r * ∫ x in s, f x ∂volume :=
  integral_const_mul (μ := volume.restrict s) r f

private theorem setIntegral_abs_le {s : Set ℝ} (hs : MeasurableSet s)
    {f : ℝ → ℝ} (hf : IntegrableOn f s volume) :
    |∫ x in s, f x ∂volume| ≤ ∫ x in s, |f x| ∂volume := by
  have h1 : ‖∫ x in s, f x ∂volume‖ ≤ ∫ x in s, ‖f x‖ ∂volume :=
    norm_integral_le_integral_norm (μ := volume.restrict s) f
  simp only [Real.norm_eq_abs] at h1
  exact h1

private theorem setIntegral_mono {s : Set ℝ} (hs : MeasurableSet s)
    {f g : ℝ → ℝ} (hf : IntegrableOn f s volume) (hg : IntegrableOn g s volume)
    (hle : ∀ x ∈ s, f x ≤ g x) :
    ∫ x in s, f x ∂volume ≤ ∫ x in s, g x ∂volume :=
  setIntegral_mono_on hf hg hs hle

private theorem integrableOn_sum_range {s : Set ℝ} (hs : MeasurableSet s)
    {N : ℕ} {F : ℕ → ℝ → ℝ} (hF : ∀ m < N, IntegrableOn (F m) s volume) :
    IntegrableOn (fun x => ∑ m ∈ Finset.range N, F m x) s volume := by
  induction N with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact integrableOn_zero
  | succ N ih =>
    have hF' : ∀ m < N, IntegrableOn (F m) s volume :=
      fun m hm => hF m (by omega)
    have hFN : IntegrableOn (F N) s volume := hF N (Nat.lt_succ_self N)
    have hFS : IntegrableOn (fun x => ∑ m ∈ Finset.range N, F m x) s volume := ih hF'
    have heq : (fun x => ∑ m ∈ Finset.range (N + 1), F m x)
        = fun x => (∑ m ∈ Finset.range N, F m x) + F N x := by
      funext x
      rw [Finset.sum_range_succ]
    rw [heq]
    exact hFS.add hFN

private theorem setIntegral_sum_range {s : Set ℝ} (hs : MeasurableSet s)
    {N : ℕ} {F : ℕ → ℝ → ℝ} (hF : ∀ m < N, IntegrableOn (F m) s volume) :
    ∫ x in s, ∑ m ∈ Finset.range N, F m x ∂volume
      = ∑ m ∈ Finset.range N, ∫ x in s, F m x ∂volume := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hF' : ∀ m < N, IntegrableOn (F m) s volume :=
      fun m hm => hF m (by omega)
    have hFN : IntegrableOn (F N) s volume := hF N (Nat.lt_succ_self N)
    have hFS : IntegrableOn (fun x => ∑ m ∈ Finset.range N, F m x) s volume :=
      integrableOn_sum_range hs hF'
    have hkey : ∀ x ∈ s, ∑ m ∈ Finset.range (N + 1), F m x
        = (∑ m ∈ Finset.range N, F m x) + F N x := fun x _ => Finset.sum_range_succ ..
    rw [setIntegral_congr hs hkey, setIntegral_add hs hFS hFN, ih hF',
      Finset.sum_range_succ]

/-! ## Section 3: the cosh per-piece stone —
`int_0^inf x e^{-pi d x} / (1 + e^{-2 pi d x}) = catalan / (pi d)^2`
via the alternating geometric expansion and Mathlib's dominated
exchange (`hasSum_integral_of_dominated_convergence`), the R240
`integral_exp_div_one_add` engine ported to the cosh denominator. -/

/-- `0 < 1 - e^{-y}` for `y > 0` (self-supplied; the private R240
receipt is not importable). -/
private theorem one_sub_exp_pos {y : ℝ} (hy : 0 < y) : 0 < 1 - Real.exp (-y) := by
  have h : Real.exp (-y) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
  simpa using h

/-- The small-`y` bound: `1/(1 - e^{-y}) <= (1+y)/y` (port of the
private R240 receipt). -/
private theorem inv_one_sub_exp_neg_le {y : ℝ} (hy : 0 < y) :
    1 / (1 - Real.exp (-y)) ≤ (1 + y) / y := by
  have hy' : 0 < 1 - Real.exp (-y) := one_sub_exp_pos hy
  have hy2 : 0 < y + 1 := by linarith
  have h3 : y + 1 ≤ Real.exp y := Real.add_one_le_exp y
  have hkey : Real.exp (-y) * (y + 1) ≤ 1 := by
    have h5 : Real.exp (-y) * Real.exp y = 1 := by
      rw [← Real.exp_add]
      simp
    have h6 : Real.exp (-y) * (y + 1) ≤ Real.exp (-y) * Real.exp y :=
      mul_le_mul_of_nonneg_left h3 (Real.exp_pos (-y)).le
    exact h6.trans_eq h5
  field_simp
  nlinarith [hkey]

/-- The large-`y` bound: `1/(1 - e^{-y}) <= 2` once `y >= 1` (port of
the private R240 receipt). -/
private theorem inv_one_sub_exp_neg_le' {y : ℝ} (hy : 1 ≤ y) :
    1 / (1 - Real.exp (-y)) ≤ 2 := by
  have hy' : 0 < 1 - Real.exp (-y) := one_sub_exp_pos (by linarith)
  have h1 : Real.exp (-y) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (-1) ≤ 1 / 2 := by
    have h3 : (2 : ℝ) ≤ Real.exp 1 := by
      have h := Real.add_one_le_exp 1
      linarith
    have h5 : Real.exp (-1) * 2 ≤ 1 := by
      have h6 : Real.exp (-1) * Real.exp 1 = 1 := by
        rw [← Real.exp_add]
        simp
      have h7 : Real.exp (-1) * 2 ≤ Real.exp (-1) * Real.exp 1 :=
        mul_le_mul_of_nonneg_left h3 (Real.exp_pos (-1)).le
      exact h7.trans_eq h6
    rw [le_div_iff₀ (show (0 : ℝ) < 2 by norm_num)]
    exact h5
  have h3 : Real.exp (-y) ≤ 1 / 2 := h1.trans h2
  have h4 : 1 - Real.exp (-y) ≥ 1 / 2 := by linarith
  rw [div_le_iff₀ hy']
  linarith

/-- Exponent folding for the cosh family: `e^{-pi (2k+1) d x}` is the
`(2k+1)`-st power of `E = e^{-pi d x}`. -/
private theorem coshExp_pow (d k : ℕ) (x : ℝ) :
    Real.exp (-Real.pi * ((2 * k + 1 : ℕ) : ℝ) * ((d : ℕ) : ℝ) * x)
      = Real.exp (-Real.pi * ((d : ℕ) : ℝ) * x) ^ (2 * k + 1) := by
  have he : (-Real.pi * ((2 * k + 1 : ℕ) : ℝ) * ((d : ℕ) : ℝ) * x)
      = ((2 * k + 1 : ℕ) : ℝ) * (-Real.pi * ((d : ℕ) : ℝ) * x) := by ring
  rw [he, exp_pow_self]

/-- The positive cosh family equals the scaled geometric family with
ratio `e^{-2 pi d x}`:
`x e^{-pi (2k+1) d x} = (x e^{-pi d x}) * (e^{-2 pi d x})^k`. -/
private theorem coshGeoFam_eq (d : ℕ) (x : ℝ) (k : ℕ) :
    x * Real.exp (-Real.pi * ((2 * k + 1 : ℕ) : ℝ) * ((d : ℕ) : ℝ) * x)
      = (x * Real.exp (-Real.pi * ((d : ℕ) : ℝ) * x))
        * Real.exp (-2 * Real.pi * ((d : ℕ) : ℝ) * x) ^ k := by
  rw [coshExp_pow d k x]
  have h1 : (2 * k + 1) = 2 * k + 1 := rfl
  rw [pow_succ']
  have h2 : Real.exp (-Real.pi * ((d : ℕ) : ℝ) * x) ^ (2 * k)
      = (Real.exp (-Real.pi * ((d : ℕ) : ℝ) * x)
        * Real.exp (-Real.pi * ((d : ℕ) : ℝ) * x)) ^ k := by
    rw [pow_mul, sq]
  rw [h2, ← Real.exp_add]
  ring_nf

/-- `|e^{-2 pi d x}| < 1` for `x > 0`, `d > 0`. -/
private theorem abs_exp_neg_two_pi_lt_one {d : ℕ} (hd : 0 < d) {x : ℝ} (hx : 0 < x) :
    |Real.exp (-2 * Real.pi * ((d : ℕ) : ℝ) * x)| < 1 := by
  rw [abs_of_pos (Real.exp_pos _)]
  have h1 : (0 : ℝ) < 2 * Real.pi * ((d : ℕ) : ℝ) * x := by positivity
  have h0 : (-2 * Real.pi * ((d : ℕ) : ℝ) * x) < 0 := by linarith
  have h2 := Real.exp_lt_exp.mpr h0
  simpa using h2

/-- The alternating cosh family equals the scaled alternating geometric
family with ratio `-e^{-2 pi d x}`. -/
private theorem coshGeoAltFam_eq (d : ℕ) (x : ℝ) (k : ℕ) :
    (-1 : ℝ) ^ k * (x * Real.exp (-Real.pi * ((2 * k + 1 : ℕ) : ℝ) * ((d : ℕ) : ℝ) * x))
      = (x * Real.exp (-Real.pi * ((d : ℕ) : ℝ) * x))
        * (-Real.exp (-2 * Real.pi * ((d : ℕ) : ℝ) * x)) ^ k := by
  have h0 := coshGeoFam_eq d x k
  rw [h0, neg_pow]
  ring

/-- The pointwise alternating geometric sum: the cosh quotient. -/
private theorem coshGeoAlt_hasSum {d : ℕ} (hd : 0 < d) {x : ℝ} (hx : 0 < x) :
    HasSum (fun k : ℕ => (-1 : ℝ) ^ k
        * (x * Real.exp (-Real.pi * ((2 * k + 1 : ℕ) : ℝ) * ((d : ℕ) : ℝ) * x)))
      (x * Real.exp (-Real.pi * ((d : ℕ) : ℝ) * x)
        / (1 + Real.exp (-2 * Real.pi * ((d : ℕ) : ℝ) * x))) := by
  have hq : |-Real.exp (-2 * Real.pi * ((d : ℕ) : ℝ) * x)| < 1 := by
    rw [abs_neg]
    exact abs_exp_neg_two_pi_lt_one hd hx
  have hgeo := hasSum_geometric_of_abs_lt_one hq
  have hfam : ∀ k : ℕ,
      (-1 : ℝ) ^ k
        * (x * Real.exp (-Real.pi * ((2 * k + 1 : ℕ) : ℝ) * ((d : ℕ) : ℝ) * x))
      = (x * Real.exp (-Real.pi * ((d : ℕ) : ℝ) * x))
        • (-Real.exp (-2 * Real.pi * ((d : ℕ) : ℝ) * x)) ^ k := by
    intro k
    rw [smul_eq_mul]
    exact coshGeoAltFam_eq d x k
  have hs := (hgeo.const_smul (x * Real.exp (-Real.pi * ((d : ℕ) : ℝ) * x))).congr_fun hfam
  have hval : (x * Real.exp (-Real.pi * ((d : ℕ) : ℝ) * x))
      • (1 - (-Real.exp (-2 * Real.pi * ((d : ℕ) : ℝ) * x)))⁻¹
      = x * Real.exp (-Real.pi * ((d : ℕ) : ℝ) * x)
        / (1 + Real.exp (-2 * Real.pi * ((d : ℕ) : ℝ) * x)) := by
    rw [smul_eq_mul, sub_neg_eq_add, div_eq_mul_inv]
  rwa [hval] at hs

/-- The pointwise positive geometric sum (the DC bound family's value). -/
private theorem coshGeo_hasSum {d : ℕ} (hd : 0 < d) {x : ℝ} (hx : 0 < x) :
    HasSum (fun k : ℕ =>
        x * Real.exp (-Real.pi * ((2 * k + 1 : ℕ) : ℝ) * ((d : ℕ) : ℝ) * x))
      (x * Real.exp (-Real.pi * ((d : ℕ) : ℝ) * x)
        / (1 - Real.exp (-2 * Real.pi * ((d : ℕ) : ℝ) * x))) := by
  have hq : |Real.exp (-2 * Real.pi * ((d : ℕ) : ℝ) * x)| < 1 :=
    abs_exp_neg_two_pi_lt_one hd hx
  have hgeo := hasSum_geometric_of_abs_lt_one hq
  have hfam : ∀ k : ℕ,
      x * Real.exp (-Real.pi * ((2 * k + 1 : ℕ) : ℝ) * ((d : ℕ) : ℝ) * x)
      = (x * Real.exp (-Real.pi * ((d : ℕ) : ℝ) * x))
        • Real.exp (-2 * Real.pi * ((d : ℕ) : ℝ) * x) ^ k := by
    intro k
    rw [smul_eq_mul]
    exact coshGeoFam_eq d x k
  have hs := (hgeo.const_smul (x * Real.exp (-Real.pi * ((d : ℕ) : ℝ) * x))).congr_fun hfam
  have hval : (x * Real.exp (-Real.pi * ((d : ℕ) : ℝ) * x))
      • (1 - Real.exp (-2 * Real.pi * ((d : ℕ) : ℝ) * x))⁻¹
      = x * Real.exp (-Real.pi * ((d : ℕ) : ℝ) * x)
        / (1 - Real.exp (-2 * Real.pi * ((d : ℕ) : ℝ) * x)) := by
    rw [smul_eq_mul, div_eq_mul_inv]
  rwa [hval] at hs

/-- The summed DC bound `G x = x e^{-pi d x}/(1 - e^{-2 pi d x})` is
integrable on `(0, inf)`: the two-region split at `1/(2 pi d)`
(port of the private R240 `integrable_lamBound`). -/
private theorem integrable_coshBound {d : ℕ} (hd : 0 < d) :
    IntegrableOn (fun x => x * Real.exp (-Real.pi * ((d : ℕ) : ℝ) * x)
      / (1 - Real.exp (-2 * Real.pi * ((d : ℕ) : ℝ) * x))) (Ioi (0 : ℝ)) volume := by
  have hd' : (0 : ℝ) < ((d : ℕ) : ℝ) := by exact_mod_cast hd
  have hc : (0 : ℝ) < Real.pi * ((d : ℕ) : ℝ) := mul_pos Real.pi_pos hd'
  have hπ1 : (1 : ℝ) ≤ Real.pi := by
    have h := pi_gt_three
    linarith
  have hc1 : (1 : ℝ) ≤ Real.pi * ((d : ℕ) : ℝ) := by
    have hd1 : (1 : ℝ) ≤ ((d : ℕ) : ℝ) := by exact_mod_cast hd
    simpa only [one_mul] using mul_le_mul hπ1 hd1 zero_le_one Real.pi_pos.le
  have hmeas : ∀ s : Set ℝ, MeasurableSet s → AEStronglyMeasurable
      (fun x => x * Real.exp (-Real.pi * ((d : ℕ) : ℝ) * x)
        / (1 - Real.exp (-2 * Real.pi * ((d : ℕ) : ℝ) * x)))
      (MeasureTheory.volume.restrict s) := by
    intro s _
    exact (by fun_prop : Measurable (fun x => x * Real.exp (-Real.pi * ((d : ℕ) : ℝ) * x)
        / (1 - Real.exp (-2 * Real.pi * ((d : ℕ) : ℝ) * x)))).aestronglyMeasurable
  -- region 1: Ioc 0 (1/(2c)), bounded by 1/c
  have hR1 : IntegrableOn (fun x => x * Real.exp (-Real.pi * ((d : ℕ) : ℝ) * x)
      / (1 - Real.exp (-2 * Real.pi * ((d : ℕ) : ℝ) * x)))
      (Set.Ioc (0 : ℝ) (1 / (2 * (Real.pi * ((d : ℕ) : ℝ))))) volume := by
    have hvol : volume (Set.Ioc (0 : ℝ) (1 / (2 * (Real.pi * ((d : ℕ) : ℝ))))) < ⊤ :=
      measure_Ioc_lt_top
    have hmeas1 : AEStronglyMeasurable (fun x => x * Real.exp (-Real.pi * ((d : ℕ) : ℝ) * x)
        / (1 - Real.exp (-2 * Real.pi * ((d : ℕ) : ℝ) * x)))
        (MeasureTheory.volume.restrict
          (Set.Ioc (0 : ℝ) (1 / (2 * (Real.pi * ((d : ℕ) : ℝ)))))) :=
      hmeas _ measurableSet_Ioc
    have hbdd : ∀ x ∈ Set.Ioc (0 : ℝ) (1 / (2 * (Real.pi * ((d : ℕ) : ℝ)))),
        ‖x * Real.exp (-Real.pi * ((d : ℕ) : ℝ) * x)
          / (1 - Real.exp (-2 * Real.pi * ((d : ℕ) : ℝ) * x))‖
        ≤ 1 / (Real.pi * ((d : ℕ) : ℝ)) := by
      intro x hx
      have hx0 : 0 < x := (Set.mem_Ioc.mp hx).1
      have hq : 0 < Real.exp (-Real.pi * ((d : ℕ) : ℝ) * x) := Real.exp_pos _
      have hq1 : Real.exp (-Real.pi * ((d : ℕ) : ℝ) * x) ≤ 1 := by
        have h := Real.exp_le_exp.mpr (by
          have h1 : (0 : ℝ) < Real.pi * ((d : ℕ) : ℝ) * x := mul_pos hc hx0
          have h0 : (-Real.pi * ((d : ℕ) : ℝ) * x) < 0 := by linarith
          exact h0.le)
        simpa using h
      have hy : 0 < 2 * Real.pi * ((d : ℕ) : ℝ) * x := by positivity
      have hEshape : Real.exp (-(2 * Real.pi * ((d : ℕ) : ℝ) * x))
          = Real.exp (-2 * Real.pi * ((d : ℕ) : ℝ) * x) := by congr 1; ring
      have hy1 : 2 * Real.pi * ((d : ℕ) : ℝ) * x ≤ 1 := by
        have h1 := (Set.mem_Ioc.mp hx).2
        rw [le_div_iff₀ (by
          have : (0 : ℝ) < 2 * (Real.pi * ((d : ℕ) : ℝ)) :=
            mul_pos (by norm_num) hc
          positivity)] at h1
        linarith
      have hsplit : x * Real.exp (-Real.pi * ((d : ℕ) : ℝ) * x)
          / (1 - Real.exp (-2 * Real.pi * ((d : ℕ) : ℝ) * x))
          = (x * Real.exp (-Real.pi * ((d : ℕ) : ℝ) * x))
            * (1 / (1 - Real.exp (-2 * Real.pi * ((d : ℕ) : ℝ) * x))) := by
        rw [div_eq_mul_inv, inv_eq_one_div]
      rw [hsplit]
      have hpos1 : 0 < 1 - Real.exp (-2 * Real.pi * ((d : ℕ) : ℝ) * x) := by
        rw [← hEshape]; exact one_sub_exp_pos hy
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hx0.le hq.le) (by positivity))]
      have hb1 : 1 / (1 - Real.exp (-2 * Real.pi * ((d : ℕ) : ℝ) * x))
          ≤ (1 + 2 * Real.pi * ((d : ℕ) : ℝ) * x) / (2 * Real.pi * ((d : ℕ) : ℝ) * x) := by
        rw [← hEshape]; exact inv_one_sub_exp_neg_le hy
      calc (x * Real.exp (-Real.pi * ((d : ℕ) : ℝ) * x))
            * (1 / (1 - Real.exp (-2 * Real.pi * ((d : ℕ) : ℝ) * x)))
          ≤ (x * Real.exp (-Real.pi * ((d : ℕ) : ℝ) * x))
            * ((1 + 2 * Real.pi * ((d : ℕ) : ℝ) * x)
              / (2 * Real.pi * ((d : ℕ) : ℝ) * x)) :=
            mul_le_mul_of_nonneg_left hb1 (mul_nonneg hx0.le hq.le)
        _ = Real.exp (-Real.pi * ((d : ℕ) : ℝ) * x) * (1 + 2 * Real.pi * ((d : ℕ) : ℝ) * x)
              / (2 * (Real.pi * ((d : ℕ) : ℝ))) := by
            field_simp
        _ ≤ (1 + 2 * Real.pi * ((d : ℕ) : ℝ) * x) / (2 * (Real.pi * ((d : ℕ) : ℝ))) := by
            have hnn2 : 0 ≤ 1 + 2 * Real.pi * ((d : ℕ) : ℝ) * x := by positivity
            have hinner : Real.exp (-Real.pi * ((d : ℕ) : ℝ) * x)
                * (1 + 2 * Real.pi * ((d : ℕ) : ℝ) * x)
                ≤ 1 + 2 * Real.pi * ((d : ℕ) : ℝ) * x := by
              simpa only [one_mul] using mul_le_mul_of_nonneg_right hq1 hnn2
            exact div_le_div_of_nonneg_right hinner (by positivity)
        _ ≤ 1 / (Real.pi * ((d : ℕ) : ℝ)) := by
            rw [div_le_div_iff₀ (by positivity) hc]
            nlinarith [hy1, hc]
    exact IntegrableOn.of_bound hvol hmeas1 (1 / (Real.pi * ((d : ℕ) : ℝ)))
      (Filter.mem_of_superset (self_mem_ae_restrict measurableSet_Ioc) hbdd)
  -- region 2: Ioi (1/(2c)), dominated by 2 * (x e^{-c x})
  have hR2 : IntegrableOn (fun x => x * Real.exp (-Real.pi * ((d : ℕ) : ℝ) * x)
      / (1 - Real.exp (-2 * Real.pi * ((d : ℕ) : ℝ) * x)))
      (Set.Ioi (1 / (2 * (Real.pi * ((d : ℕ) : ℝ))))) volume := by
    have hG1 : IntegrableOn (fun x => x * Real.exp (-Real.pi * ((d : ℕ) : ℝ) * x))
        (Ioi (0 : ℝ)) volume :=
      (integrable_x_exp_neg_mul hc1).congr_fun
        (fun x _ => by dsimp only; congr 1; apply congrArg Real.exp; ring)
        measurableSet_Ioi
    have hG2 : IntegrableOn (fun x => 2 * (x * Real.exp (-Real.pi * ((d : ℕ) : ℝ) * x)))
        (Ioi (0 : ℝ)) volume := hG1.const_mul 2
    have hg2 : MeasureTheory.Integrable
        (fun x => 2 * (x * Real.exp (-Real.pi * ((d : ℕ) : ℝ) * x)))
        (MeasureTheory.volume.restrict
          (Set.Ioi (1 / (2 * (Real.pi * ((d : ℕ) : ℝ)))))) :=
      hG2.mono_set (Ioi_subset_Ioi (by positivity))
    have hmeas2 : AEStronglyMeasurable
        (fun x => x * Real.exp (-Real.pi * ((d : ℕ) : ℝ) * x)
          / (1 - Real.exp (-2 * Real.pi * ((d : ℕ) : ℝ) * x)))
        (MeasureTheory.volume.restrict
          (Set.Ioi (1 / (2 * (Real.pi * ((d : ℕ) : ℝ)))))) :=
      hmeas _ measurableSet_Ioi
    have hbdd2 : ∀ x ∈ Set.Ioi (1 / (2 * (Real.pi * ((d : ℕ) : ℝ)))),
        ‖x * Real.exp (-Real.pi * ((d : ℕ) : ℝ) * x)
          / (1 - Real.exp (-2 * Real.pi * ((d : ℕ) : ℝ) * x))‖
        ≤ ‖2 * (x * Real.exp (-Real.pi * ((d : ℕ) : ℝ) * x))‖ := by
      intro x hx
      have hx1 : 1 / (2 * (Real.pi * ((d : ℕ) : ℝ))) < x := Set.mem_Ioi.mp hx
      have hx0 : 0 < x := lt_trans (by positivity) hx1
      have hy1 : 1 ≤ 2 * Real.pi * ((d : ℕ) : ℝ) * x := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (Real.pi * ((d : ℕ) : ℝ)))] at hx1
        linarith
      have hEshape : Real.exp (-(2 * Real.pi * ((d : ℕ) : ℝ) * x))
          = Real.exp (-2 * Real.pi * ((d : ℕ) : ℝ) * x) := by congr 1; ring
      have hp : 0 < 1 - Real.exp (-2 * Real.pi * ((d : ℕ) : ℝ) * x) := by
        rw [← hEshape]; exact one_sub_exp_pos (by linarith)
      have hb : 1 / (1 - Real.exp (-2 * Real.pi * ((d : ℕ) : ℝ) * x)) ≤ 2 := by
        rw [← hEshape]; exact inv_one_sub_exp_neg_le' hy1
      have hnn2 : 0 ≤ x * Real.exp (-Real.pi * ((d : ℕ) : ℝ) * x) := by positivity
      have hsplit : x * Real.exp (-Real.pi * ((d : ℕ) : ℝ) * x)
          / (1 - Real.exp (-2 * Real.pi * ((d : ℕ) : ℝ) * x))
          = (1 / (1 - Real.exp (-2 * Real.pi * ((d : ℕ) : ℝ) * x)))
            * (x * Real.exp (-Real.pi * ((d : ℕ) : ℝ) * x)) := by ring
      rw [hsplit, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (by positivity) hnn2),
        abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right hb hnn2
    exact MeasureTheory.Integrable.mono hg2 hmeas2
      (Filter.mem_of_superset (self_mem_ae_restrict measurableSet_Ioi) hbdd2)
  have hun := (integrableOn_union).mpr ⟨hR1, hR2⟩
  rw [Set.Ioc_union_Ioi_eq_Ioi (by
    have : (0 : ℝ) < 2 * (Real.pi * ((d : ℕ) : ℝ)) := mul_pos (by norm_num) hc
    positivity)] at hun
  exact hun

/-- The summed DC bound (indicatored `x e^{-pi (2k+1) d x}`) is
integrable: pointwise the indicatored `G`, which is integrable
(port of the private R240 `integrable_tsum_bound`). -/
private theorem integrable_cosh_tsum {d : ℕ} (hd : 0 < d) :
    Integrable (fun a => ∑' k, (Set.Ioi (0 : ℝ)).indicator
      (fun x => x * Real.exp (-Real.pi * ((2 * k + 1 : ℕ) : ℝ) * ((d : ℕ) : ℝ) * x)) a)
      volume := by
  have hGint := integrable_coshBound hd
  have hind := (integrable_indicator_iff measurableSet_Ioi).mpr hGint
  have hptw : ∀ a : ℝ,
      (Set.Ioi (0 : ℝ)).indicator (fun x => x * Real.exp (-Real.pi * ((d : ℕ) : ℝ) * x)
        / (1 - Real.exp (-2 * Real.pi * ((d : ℕ) : ℝ) * x))) a
      = ∑' k, (Set.Ioi (0 : ℝ)).indicator
        (fun x => x * Real.exp (-Real.pi * ((2 * k + 1 : ℕ) : ℝ) * ((d : ℕ) : ℝ) * x)) a := by
    intro a
    by_cases ha : a ∈ Set.Ioi (0 : ℝ)
    · simp only [Set.indicator_of_mem ha]
      exact (coshGeo_hasSum hd (Set.mem_Ioi.mp ha)).tsum_eq.symm
    · simp only [Set.indicator_of_notMem ha]
      simp
  exact hind.congr (Filter.Eventually.of_forall hptw)

/-- The dominated-convergence swap for the cosh integral (port of the
private R240 `lamDC_hasSum`): the indicatored alternating family
`HasSum`s onto the indicatored cosh value. -/
private theorem coshDC_hasSum {d : ℕ} (hd : 0 < d) :
    HasSum (fun k : ℕ => ∫ a : ℝ, (Set.Ioi (0 : ℝ)).indicator
      (fun x => (-1 : ℝ) ^ k
        * (x * Real.exp (-Real.pi * ((2 * k + 1 : ℕ) : ℝ) * ((d : ℕ) : ℝ) * x))) a ∂volume)
      (∫ a : ℝ, (Set.Ioi (0 : ℝ)).indicator
      (fun x => x * Real.exp (-Real.pi * ((d : ℕ) : ℝ) * x)
        / (1 + Real.exp (-2 * Real.pi * ((d : ℕ) : ℝ) * x))) a ∂volume) := by
  have hFmeas : ∀ k : ℕ, AEStronglyMeasurable ((Set.Ioi (0 : ℝ)).indicator
      (fun x => (-1 : ℝ) ^ k
        * (x * Real.exp (-Real.pi * ((2 * k + 1 : ℕ) : ℝ) * ((d : ℕ) : ℝ) * x))))
      volume := by
    intro k
    exact (Measurable.indicator (by fun_prop) measurableSet_Ioi).aestronglyMeasurable
  have hbound : ∀ k : ℕ, ∀ᵐ a ∂volume,
      ‖((Set.Ioi (0 : ℝ)).indicator
      (fun x => (-1 : ℝ) ^ k
        * (x * Real.exp (-Real.pi * ((2 * k + 1 : ℕ) : ℝ) * ((d : ℕ) : ℝ) * x)))) a‖
      ≤ ((Set.Ioi (0 : ℝ)).indicator
      (fun x => x * Real.exp (-Real.pi * ((2 * k + 1 : ℕ) : ℝ) * ((d : ℕ) : ℝ) * x))) a := by
    intro k
    refine Filter.Eventually.of_forall (fun a => ?_)
    have habs1 : |((-1 : ℝ) ^ k)| = 1 := by
      rw [abs_pow, abs_neg, abs_one, one_pow]
    by_cases ha : a ∈ Set.Ioi (0 : ℝ)
    · have ha0 : 0 < a := Set.mem_Ioi.mp ha
      rw [Set.indicator_of_mem ha, Set.indicator_of_mem ha, Real.norm_eq_abs, abs_mul,
        habs1, one_mul, abs_of_nonneg
        (mul_nonneg ha0.le (Real.exp_nonneg
          (-Real.pi * ((2 * k + 1 : ℕ) : ℝ) * ((d : ℕ) : ℝ) * a)))]
    · rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem ha]
      simp
  have hsumm : ∀ᵐ a ∂volume, Summable fun k =>
      ((Set.Ioi (0 : ℝ)).indicator
      (fun x => x * Real.exp (-Real.pi * ((2 * k + 1 : ℕ) : ℝ) * ((d : ℕ) : ℝ) * x))) a := by
    refine Filter.Eventually.of_forall (fun a => ?_)
    by_cases ha : a ∈ Set.Ioi (0 : ℝ)
    · simp only [Set.indicator_of_mem ha]
      exact (coshGeo_hasSum hd (Set.mem_Ioi.mp ha)).summable
    · simp only [Set.indicator_of_notMem ha]
      exact summable_zero
  have hInt := integrable_cosh_tsum hd
  have hlim : ∀ᵐ a ∂volume, HasSum (fun k : ℕ =>
      ((Set.Ioi (0 : ℝ)).indicator
      (fun x => (-1 : ℝ) ^ k
        * (x * Real.exp (-Real.pi * ((2 * k + 1 : ℕ) : ℝ) * ((d : ℕ) : ℝ) * x)))) a)
      (((Set.Ioi (0 : ℝ)).indicator
      (fun x => x * Real.exp (-Real.pi * ((d : ℕ) : ℝ) * x)
        / (1 + Real.exp (-2 * Real.pi * ((d : ℕ) : ℝ) * x)))) a) := by
    refine Filter.Eventually.of_forall (fun a => ?_)
    by_cases ha : a ∈ Set.Ioi (0 : ℝ)
    · simp only [Set.indicator_of_mem ha]
      exact coshGeoAlt_hasSum hd (Set.mem_Ioi.mp ha)
    · simp only [Set.indicator_of_notMem ha]
      exact hasSum_zero
  exact hasSum_integral_of_dominated_convergence
    (bound := fun k => (Set.Ioi (0 : ℝ)).indicator
      (fun x => x * Real.exp (-Real.pi * ((2 * k + 1 : ℕ) : ℝ) * ((d : ℕ) : ℝ) * x)))
    hFmeas hbound hsumm hInt hlim

/-- Each indicatored cosh piece integrates exactly (port of the private
R240 `lamFam_integral`). -/
private theorem coshFam_integral {d : ℕ} (hd : 0 < d) (k : ℕ) :
    ∫ a : ℝ, (Set.Ioi (0 : ℝ)).indicator
      (fun x => (-1 : ℝ) ^ k
        * (x * Real.exp (-Real.pi * ((2 * k + 1 : ℕ) : ℝ) * ((d : ℕ) : ℝ) * x))) a ∂volume
      = (-1 : ℝ) ^ k / (Real.pi * ((2 * k + 1 : ℕ) : ℝ) * ((d : ℕ) : ℝ)) ^ 2 := by
  have hb : (0 : ℝ) < Real.pi * ((2 * k + 1 : ℕ) : ℝ) * ((d : ℕ) : ℝ) :=
    mul_pos (mul_pos Real.pi_pos
      (by exact_mod_cast (show 0 < 2 * k + 1 by omega))) (by exact_mod_cast hd)
  have hπ1 : (1 : ℝ) ≤ Real.pi := by
    have h := pi_gt_three
    linarith
  have hle : (1 : ℝ) ≤ Real.pi * ((2 * k + 1 : ℕ) : ℝ) * ((d : ℕ) : ℝ) := by
    have hk1 : (1 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * k + 1)
    have hd1 : (1 : ℝ) ≤ ((d : ℕ) : ℝ) := by exact_mod_cast hd
    have h1 : (1 : ℝ) ≤ Real.pi * ((2 * k + 1 : ℕ) : ℝ) := by nlinarith
    nlinarith
  have hI : IntegrableOn
      (fun x : ℝ => x * Real.exp (-Real.pi * ((2 * k + 1 : ℕ) : ℝ) * ((d : ℕ) : ℝ) * x))
      (Set.Ioi (0 : ℝ)) volume :=
    (integrable_x_exp_neg_mul hle).congr_fun
      (fun x _ => by dsimp only; congr 1; apply congrArg Real.exp; ring)
      measurableSet_Ioi
  have h1 : ∫ a : ℝ, (Set.Ioi (0 : ℝ)).indicator
      (fun x => (-1 : ℝ) ^ k
        * (x * Real.exp (-Real.pi * ((2 * k + 1 : ℕ) : ℝ) * ((d : ℕ) : ℝ) * x))) a ∂volume
      = ∫ x in Set.Ioi (0 : ℝ), (-1 : ℝ) ^ k
        * (x * Real.exp (-Real.pi * ((2 * k + 1 : ℕ) : ℝ) * ((d : ℕ) : ℝ) * x)) ∂volume :=
    integral_indicator measurableSet_Ioi
  rw [h1, setIntegral_const_mul measurableSet_Ioi _ hI]
  have h2 : (∫ x in Set.Ioi (0 : ℝ), x
      * Real.exp (-Real.pi * ((2 * k + 1 : ℕ) : ℝ) * ((d : ℕ) : ℝ) * x) ∂volume)
      = 1 / (Real.pi * ((2 * k + 1 : ℕ) : ℝ) * ((d : ℕ) : ℝ)) ^ 2 := by
    have hcongr : ∀ x ∈ Set.Ioi (0 : ℝ),
        x * Real.exp (-Real.pi * ((2 * k + 1 : ℕ) : ℝ) * ((d : ℕ) : ℝ) * x)
        = x * Real.exp (-(Real.pi * ((2 * k + 1 : ℕ) : ℝ) * ((d : ℕ) : ℝ)) * x) :=
      fun x hx => by congr 1; ring
    rw [setIntegral_congr measurableSet_Ioi hcongr]
    exact integral_exp_neg_mul hb
  rw [h2]
  ring

/-- **THE PER-PIECE STONE**: the cosh quotient integrates to the scaled
Catalan value,
`int_0^inf x e^{-pi d x}/(1 + e^{-2 pi d x}) = catalan / (pi d)^2`.
Paid unconditionally; the R240 `integral_exp_div_one_add` engine with
`eta(2)` replaced by the catalan reindex. -/
theorem integral_cosh_piece {d : ℕ} (hd : 0 < d) :
    ∫ x in Ioi (0 : ℝ), x * Real.exp (-Real.pi * ((d : ℕ) : ℝ) * x)
      / (1 + Real.exp (-2 * Real.pi * ((d : ℕ) : ℝ) * x)) ∂volume
      = catalan / (Real.pi * ((d : ℕ) : ℝ)) ^ 2 := by
  have hDC := coshDC_hasSum hd
  have hvalsplit : (∫ a : ℝ, (Set.Ioi (0 : ℝ)).indicator
      (fun x => x * Real.exp (-Real.pi * ((d : ℕ) : ℝ) * x)
        / (1 + Real.exp (-2 * Real.pi * ((d : ℕ) : ℝ) * x))) a ∂volume)
      = ∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-Real.pi * ((d : ℕ) : ℝ) * x)
        / (1 + Real.exp (-2 * Real.pi * ((d : ℕ) : ℝ) * x)) ∂volume :=
    integral_indicator measurableSet_Ioi
  rw [hvalsplit] at hDC
  -- the integral family in closed form
  have hfamconv : ∀ k : ℕ,
      (-1 : ℝ) ^ k / (Real.pi * ((2 * k + 1 : ℕ) : ℝ) * ((d : ℕ) : ℝ)) ^ 2
      = ∫ a : ℝ, (Set.Ioi (0 : ℝ)).indicator
      (fun x => (-1 : ℝ) ^ k
        * (x * Real.exp (-Real.pi * ((2 * k + 1 : ℕ) : ℝ) * ((d : ℕ) : ℝ) * x))) a ∂volume :=
    fun k => (coshFam_integral hd k).symm
  have hDC2 := hDC.congr_fun hfamconv
  -- the scaled catalan HasSum
  have hcs := hasSum_catalan.const_smul (1 / (Real.pi * ((d : ℕ) : ℝ)) ^ 2)
  have hmem : ∀ k : ℕ,
      (-1 : ℝ) ^ k / (Real.pi * ((2 * k + 1 : ℕ) : ℝ) * ((d : ℕ) : ℝ)) ^ 2
      = (1 / (Real.pi * ((d : ℕ) : ℝ)) ^ 2) • ((-1 : ℝ) ^ k
        / (((2 * k + 1 : ℕ) : ℝ) ^ 2)) := by
    intro k
    have hkne : (((2 * k + 1 : ℕ) : ℝ)) ≠ 0 := by exact_mod_cast (show (2*k+1 : ℕ) ≠ 0 by omega)
    have hdne : ((d : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    have hπne : Real.pi * ((d : ℕ) : ℝ) ≠ 0 := mul_ne_zero Real.pi_pos.ne' hdne
    rw [smul_eq_mul]
    field_simp
  have hval : (1 / (Real.pi * ((d : ℕ) : ℝ)) ^ 2) • catalan
      = catalan / (Real.pi * ((d : ℕ) : ℝ)) ^ 2 := by
    rw [smul_eq_mul]; ring
  have hscale : HasSum
      (fun k : ℕ => (-1 : ℝ) ^ k
        / (Real.pi * ((2 * k + 1 : ℕ) : ℝ) * ((d : ℕ) : ℝ)) ^ 2)
      ((1 / (Real.pi * ((d : ℕ) : ℝ)) ^ 2) • catalan) :=
    hcs.congr_fun hmem
  rw [hval] at hscale
  exact (HasSum.unique hscale hDC2).symm

/-! ## Section 4: the difference family's integrals — per-term, per-pair -/

/-- Integrability receipt: `x e^{-pi d x}/(1+e^{-2 pi d x})` on the
half-line — the denominator exceeds 1, so the cosh quotient is
dominated by `x e^{-pi d x}` with `pi d >= 1`. -/
private theorem integrable_x_cosh_quot {d : ℕ} (hd : 0 < d) :
    IntegrableOn (fun x : ℝ => x * Real.exp (-Real.pi * ((d : ℕ) : ℝ) * x)
      / (1 + Real.exp (-2 * Real.pi * ((d : ℕ) : ℝ) * x))) (Ioi (0 : ℝ)) volume := by
  have hd' : (0 : ℝ) < ((d : ℕ) : ℝ) := by exact_mod_cast hd
  have hc1 : (1 : ℝ) ≤ Real.pi * ((d : ℕ) : ℝ) := by
    have hπ1 : (1 : ℝ) ≤ Real.pi := by
      have h := pi_gt_three
      linarith
    have hd1 : (1 : ℝ) ≤ ((d : ℕ) : ℝ) := by exact_mod_cast hd
    simpa only [one_mul] using mul_le_mul hπ1 hd1 zero_le_one Real.pi_pos.le
  have hdom0 : MeasureTheory.Integrable
      (fun x : ℝ => x * Real.exp (-Real.pi * ((d : ℕ) : ℝ) * x))
      (MeasureTheory.volume.restrict (Ioi (0 : ℝ))) :=
    (integrable_x_exp_neg_mul hc1).congr_fun
      (fun x _ => by dsimp only; congr 1; apply congrArg Real.exp; ring)
      measurableSet_Ioi
  have hmeas : AEStronglyMeasurable (fun x : ℝ => x * Real.exp (-Real.pi * ((d : ℕ) : ℝ) * x)
      / (1 + Real.exp (-2 * Real.pi * ((d : ℕ) : ℝ) * x)))
      (MeasureTheory.volume.restrict (Ioi (0 : ℝ))) :=
    (by fun_prop : Measurable (fun x : ℝ => x * Real.exp (-Real.pi * ((d : ℕ) : ℝ) * x)
      / (1 + Real.exp (-2 * Real.pi * ((d : ℕ) : ℝ) * x)))).aestronglyMeasurable
  have hdom : ∀ x ∈ Ioi (0 : ℝ),
      ‖x * Real.exp (-Real.pi * ((d : ℕ) : ℝ) * x)
        / (1 + Real.exp (-2 * Real.pi * ((d : ℕ) : ℝ) * x))‖
      ≤ ‖x * Real.exp (-Real.pi * ((d : ℕ) : ℝ) * x)‖ := by
    intro x hx
    have hx0 : 0 ≤ x := (Set.mem_Ioi.mp hx).le
    have hq1 : (1 : ℝ) ≤ 1 + Real.exp (-2 * Real.pi * ((d : ℕ) : ℝ) * x) := by
      linarith [Real.exp_nonneg (-2 * Real.pi * ((d : ℕ) : ℝ) * x)]
    have hq : 0 < 1 + Real.exp (-2 * Real.pi * ((d : ℕ) : ℝ) * x) := by linarith
    have hnn : 0 ≤ x * Real.exp (-Real.pi * ((d : ℕ) : ℝ) * x) := by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hnn hq.le), abs_of_nonneg hnn, div_le_iff₀ hq]
    nlinarith [hnn, hq1]
  exact MeasureTheory.Integrable.mono hdom0 hmeas
    (Filter.mem_of_superset (self_mem_ae_restrict measurableSet_Ioi) hdom)

/-- Integrability of the scaled difference term: `x * diffLamTerm m x` —
the character is bounded by 1 (CatalanGate) and the denominator by 1. -/
private theorem integrable_x_mul_diffLamTerm (m : ℕ) :
    IntegrableOn (fun x : ℝ => x * diffLamTerm m x) (Ioi (0 : ℝ)) volume := by
  have hbase := (integrable_x_cosh_quot (Nat.succ_pos m)).const_mul
    (8 * chiMinusFour ((m + 1 : ℕ) : ℤ) * ((m + 1 : ℕ) : ℝ))
  exact MeasureTheory.IntegrableOn.congr_fun hbase (fun x _ => by
    show (8 * chiMinusFour ((m + 1 : ℕ) : ℤ) * ((m + 1 : ℕ) : ℝ))
      * (x * Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) * x)
        / (1 + Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * x)))
      = x * diffLamTerm m x
    unfold diffLamTerm; ring) measurableSet_Ioi

/-- The exact value of the difference term's integral: the scaled
per-piece stone with the character weight,
`int x diffLamTerm m x = 8 * chi_{-4}(m+1) * catalan / (pi^2 (m+1))`. -/
private theorem integral_x_mul_diffLamTerm (m : ℕ) :
    ∫ x in Ioi (0 : ℝ), x * diffLamTerm m x ∂volume
      = 8 * chiMinusFour ((m + 1 : ℕ) : ℤ) * catalan
        / (Real.pi ^ 2 * ((m + 1 : ℕ) : ℝ)) := by
  have hd : 0 < m + 1 := Nat.succ_pos m
  have hI : IntegrableOn
      (fun x : ℝ => x * Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) * x)
        / (1 + Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * x)))
      (Ioi (0 : ℝ)) volume := integrable_x_cosh_quot hd
  have hcongr : ∀ x ∈ Ioi (0 : ℝ), x * diffLamTerm m x
      = (8 * chiMinusFour ((m + 1 : ℕ) : ℤ) * ((m + 1 : ℕ) : ℝ))
        * (x * Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) * x)
          / (1 + Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * x))) :=
    fun x hx => by unfold diffLamTerm; ring
  rw [setIntegral_congr measurableSet_Ioi hcongr,
    setIntegral_const_mul measurableSet_Ioi _ hI, integral_cosh_piece hd]
  have hdne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero m)
  have hπne : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_pos.ne'
  field_simp

/-- The pair family: the two odd-index Lambert terms of each block of
four — `d = 4p+1` and `d = 4p+3`, the χ₋₄-consecutive pair whose
integral norms telescope like `1/p^2` (the swap's license). -/
private noncomputable def pairQ (p : ℕ) (x : ℝ) : ℝ :=
  diffLamTerm (4 * p) x + diffLamTerm (4 * p + 2) x

/-- The pair-slot characters: `chi_{-4}(4p+1) = 1`. -/
private theorem chi_four_p_one (p : ℕ) :
    chiMinusFour ((4 * p + 1 : ℕ) : ℤ) = 1 := by
  have h := chi_odd (2 * p)
  have hcast : ((2 * (2 * p) + 1 : ℕ) : ℤ) = ((4 * p + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [hcast] at h
  have h2 : (-1 : ℝ) ^ (2 * p) = 1 := by
    rw [pow_mul]
    simp
  rw [h, h2]

/-- The pair-slot characters: `chi_{-4}(4p+3) = -1`. -/
private theorem chi_four_p_three (p : ℕ) :
    chiMinusFour ((4 * p + 3 : ℕ) : ℤ) = -1 := by
  have h := chi_odd (2 * p + 1)
  have hcast : ((2 * (2 * p + 1) + 1 : ℕ) : ℤ) = ((4 * p + 3 : ℕ) : ℤ) := by push_cast; ring
  rw [hcast] at h
  have h2 : (-1 : ℝ) ^ (2 * p + 1) = -1 := by
    rw [pow_add, pow_mul]
    simp
  rw [h, h2]

/-- Integrability of the pair integrand: the sum of the two term
receipts. -/
private theorem integrable_x_mul_pairQ (p : ℕ) :
    IntegrableOn (fun x : ℝ => x * pairQ p x) (Ioi (0 : ℝ)) volume := by
  have hI1 := integrable_x_mul_diffLamTerm (4 * p)
  have hI2 := integrable_x_mul_diffLamTerm (4 * p + 2)
  exact (hI1.add hI2).congr_fun (fun x _ => by
    show x * diffLamTerm (4 * p) x + x * diffLamTerm (4 * p + 2) x = x * pairQ p x
    unfold pairQ; ring) measurableSet_Ioi

/-- The exact value of the pair integral: the Leibniz-pair weight,
`int x pairQ p x = (8 catalan / pi^2) * (1/(4p+1) - 1/(4p+3))`. -/
private theorem integral_x_pairQ (p : ℕ) :
    ∫ x in Ioi (0 : ℝ), x * pairQ p x ∂volume
      = (8 * catalan / Real.pi ^ 2)
        * (1 / ((4 * p + 1 : ℕ) : ℝ) - 1 / ((4 * p + 3 : ℕ) : ℝ)) := by
  have hI1 := integrable_x_mul_diffLamTerm (4 * p)
  have hI2 := integrable_x_mul_diffLamTerm (4 * p + 2)
  have hcongr : ∀ x ∈ Ioi (0 : ℝ), x * pairQ p x
      = x * diffLamTerm (4 * p) x + x * diffLamTerm (4 * p + 2) x :=
    fun x hx => by unfold pairQ; ring
  rw [setIntegral_congr measurableSet_Ioi hcongr,
    setIntegral_add measurableSet_Ioi hI1 hI2,
    integral_x_mul_diffLamTerm (4 * p), integral_x_mul_diffLamTerm (4 * p + 2),
    chi_four_p_one p, chi_four_p_three p]
  have hdne1 : ((4 * p + 1 : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (show (4*p+1 : ℕ) ≠ 0 by omega)
  have hdne3 : ((4 * p + 3 : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (show (4*p+3 : ℕ) ≠ 0 by omega)
  have hπpos : (0 : ℝ) < Real.pi ^ 2 := by positivity
  field_simp
  ring

/-! ## Section 5: Leibniz — the pi/4 pair weight, paid unconditionally -/

/-- The even-slot sign: `(-1)^(2p) = 1` (port of the sealed R241
private receipt). -/
private theorem neg_one_pow_two_mul (p : ℕ) : (-1 : ℝ) ^ (2 * p) = 1 := by
  rw [pow_mul]
  simp

/-- The odd-slot sign: `(-1)^(2p+1) = -1` (port). -/
private theorem neg_one_pow_two_mul_add_one (p : ℕ) :
    (-1 : ℝ) ^ (2 * p + 1) = -1 := by
  rw [pow_add, pow_mul]
  simp

/-- The unit-interval power bound: `x ^ N <= 1` on `[0, 1]`
(self-supplied, two-step multiplication induction). -/
private theorem pow_le_one_of_le_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (N : ℕ) :
    x ^ N ≤ 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    calc x ^ (N + 1) = x ^ N * x := by ring
      _ ≤ 1 * x := mul_le_mul_of_nonneg_right ih hx0
      _ ≤ 1 := by nlinarith

/-- The doubling map tends to infinity (port of the sealed R241
self-supplied receipt). -/
private theorem tendsto_two_mul : Filter.Tendsto (fun K : ℕ => 2 * K) Filter.atTop
    Filter.atTop :=
  (Filter.tendsto_atTop_atTop).mpr (fun b => ⟨b, fun a ha => by omega⟩)

/-- The alternating-geometric partial bound on the unit interval:
`|sum_{n<N} (-1)^n x^(2n)| <= 2`, from the finite geometric identity
`Finset.geom_sum_eq` at ratio `-x^2` (never 1). -/
private theorem leibniz_partial_bound (N : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * x ^ (2 * n)| ≤ 2 := by
  have hrne : (-x ^ 2) ≠ 1 := by nlinarith [sq_nonneg x]
  have hcongr : ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * x ^ (2 * n)
      = ∑ n ∈ Finset.range N, (-x ^ 2) ^ n := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [show (-x ^ 2) = (-1 : ℝ) * x ^ 2 from by ring, mul_pow, ← pow_mul x 2 n]
  rw [hcongr, geom_sum_eq hrne N]
  have hx2 : x ^ 2 ≤ 1 := by nlinarith [sq_nonneg x]
  have hnum : |(-x ^ 2) ^ N - 1| ≤ 2 := by
    have hx2N : x ^ (2 * N) ≤ 1 := by
      rw [pow_mul x 2 N]
      exact pow_le_one_of_le_one (sq_nonneg x) hx2 N
    have habsN : |(-x ^ 2) ^ N| = x ^ (2 * N) := by
      rw [abs_pow, abs_neg, abs_of_nonneg (sq_nonneg x), ← pow_mul x 2 N]
    calc |(-x ^ 2) ^ N - 1| = |(-x ^ 2) ^ N + (-1)| := by rw [sub_eq_add_neg]
      _ ≤ |(-x ^ 2) ^ N| + |(-1 : ℝ)| := abs_add_le _ _
      _ = |(-x ^ 2) ^ N| + 1 := by rw [abs_neg, abs_one]
      _ ≤ 2 := by rw [habsN]; linarith
  rw [abs_div]
  have hden : |-x ^ 2 - 1| = x ^ 2 + 1 := by
    rw [show -x ^ 2 - 1 = -(x ^ 2 + 1) from by ring, abs_neg, abs_of_nonneg (by positivity)]
  rw [hden, div_le_iff₀ (by positivity : (0 : ℝ) < x ^ 2 + 1)]
  nlinarith [hnum, sq_nonneg x]

/-- The pointwise geometric limit: for `x in (0,1)` the alternating
powers sum to the arctan integrand `1/(1+x^2)`. -/
private theorem leibniz_pointwise {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    HasSum (fun n : ℕ => (-1 : ℝ) ^ n * x ^ (2 * n)) (1 / (1 + x ^ 2)) := by
  have hx2 : x ^ 2 < 1 := by nlinarith
  have habs : |-x ^ 2| < 1 := by
    rw [abs_neg, abs_of_nonneg (sq_nonneg x)]
    exact hx2
  have hgeo := hasSum_geometric_of_abs_lt_one habs
  have hfam : ∀ n : ℕ, (-x ^ 2) ^ n = (-1 : ℝ) ^ n * x ^ (2 * n) := by
    intro n
    rw [show (-x ^ 2) = (-1 : ℝ) * x ^ 2 from by ring, mul_pow, ← pow_mul x 2 n]
  have hs := hgeo.congr_fun (fun n => (hfam n).symm)
  rw [sub_neg_eq_add, inv_eq_one_div] at hs
  exact hs

/-- `int_0^1 x^(2n) = 1/(2n+1)` (FTC on the antiderivative, the
`integral_deriv_eq_sub'` receipt; no vintage `integral_pow` exists). -/
private theorem integral_zero_one_pow (n : ℕ) :
    ∫ x in 0..1, x ^ (2 * n) ∂MeasureTheory.volume
      = 1 / ((2 * n + 1 : ℕ) : ℝ) := by
  set c : ℝ := ((2 * n + 1 : ℕ) : ℝ) with hc
  have hc0 : 0 < c := by positivity
  have hdiff : ∀ x ∈ uIcc (0 : ℝ) 1, DifferentiableAt ℝ
      (fun x : ℝ => x ^ (2 * n + 1) / c) x := by
    intro x _
    exact ((hasDerivAt_pow (2 * n + 1) x).div_const c).differentiableAt
  have hderiv : deriv (fun x : ℝ => x ^ (2 * n + 1) / c)
      = fun x : ℝ => x ^ (2 * n) := by
    funext x
    have hd := (hasDerivAt_pow (2 * n + 1) x).div_const c
    rw [HasDerivAt.deriv hd]
    simp only [Nat.add_sub_cancel]
    have hcast : ((2 * n + 1 : ℕ) : ℝ) = c := rfl
    have hcne : c ≠ 0 := hc0.ne'
    rw [hcast]
    field_simp
  have hcont : ContinuousOn (fun x : ℝ => x ^ (2 * n)) (uIcc (0 : ℝ) 1) :=
    (continuous_pow (2 * n)).continuousOn
  have hFTC := intervalIntegral.integral_deriv_eq_sub' (fun x : ℝ => x ^ (2 * n + 1) / c)
    hderiv hdiff hcont
  rw [hFTC]
  simp [hc]

/-- The bridge lemma: the open-interval integral equals the oriented
interval integral (the uIoc bridge, endpoints null). -/
private theorem integral_Ioo_eq_interval {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ x in Set.Ioo (0 : ℝ) 1, g x ∂volume = ∫ x in 0..1, g x ∂volume := by
  have h1 : ∫ x in Set.Ioo (0 : ℝ) 1, g x ∂volume
      = ∫ x in Set.Ioc (0 : ℝ) 1, g x ∂volume :=
    (integral_Ioc_eq_integral_Ioo).symm
  have h2 : ∫ x in Set.Ioc (0 : ℝ) 1, g x ∂volume
      = ∫ x in 0..1, g x ∂volume :=
    (intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)).symm
  rw [h1, h2]

/-- **The arctan value**: `int_{(0,1)} 1/(1+x^2) = pi/4` (FTC on
arctan). -/
private theorem integral_arctan_piece :
    ∫ x in Set.Ioo (0 : ℝ) 1, 1 / (1 + x ^ 2) ∂volume = Real.pi / 4 := by
  rw [integral_Ioo_eq_interval (by fun_prop)]
  have hdiff : ∀ x ∈ uIcc (0 : ℝ) 1, DifferentiableAt ℝ Real.arctan x :=
    fun x _ => Real.differentiableAt_arctan x
  have hderiv : deriv Real.arctan = fun x : ℝ => 1 / (1 + x ^ 2) := Real.deriv_arctan
  have hcont : ContinuousOn (fun x : ℝ => 1 / (1 + x ^ 2)) (uIcc (0 : ℝ) 1) :=
    (continuous_const.div (continuous_const.add (continuous_id.pow 2))
      (fun x => (by positivity : (0 : ℝ) < 1 + x ^ 2).ne')).continuousOn
  have hFTC := intervalIntegral.integral_deriv_eq_sub' Real.arctan hderiv hdiff hcont
  rw [hFTC, Real.arctan_one, Real.arctan_zero]
  ring

/-- The partial-integral identity: the integral of the N-th partial
equals the N-th Leibniz partial sum. -/
private theorem leibniz_partial_integral (N : ℕ) :
    ∫ x in Set.Ioo (0 : ℝ) 1, ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * x ^ (2 * n) ∂volume
      = ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / ((2 * n + 1 : ℕ) : ℝ) := by
  have hvol : volume (Set.Ioo (0 : ℝ) 1) < ⊤ :=
    lt_of_le_of_lt (MeasureTheory.measure_mono Set.Ioo_subset_Ioc_self) measure_Ioc_lt_top
  have hFn : ∀ n < N, IntegrableOn (fun x : ℝ => (-1 : ℝ) ^ n * x ^ (2 * n))
      (Set.Ioo (0 : ℝ) 1) volume := by
    intro n _
    have hmeas : AEStronglyMeasurable (fun x : ℝ => (-1 : ℝ) ^ n * x ^ (2 * n))
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      (by fun_prop : Measurable (fun x : ℝ => (-1 : ℝ) ^ n * x ^ (2 * n))).aestronglyMeasurable
    have hbdd : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        ‖(-1 : ℝ) ^ n * x ^ (2 * n)‖ ≤ 1 := by
      intro x hx
      have hx0 : 0 ≤ x := (Set.mem_Ioo.mp hx).1.le
      have hx1 : x ≤ 1 := (Set.mem_Ioo.mp hx).2.le
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (pow_nonneg hx0 _)]
      exact pow_le_one_of_le_one hx0 hx1 _
    exact IntegrableOn.of_bound hvol hmeas 1
      (Filter.mem_of_superset (self_mem_ae_restrict measurableSet_Ioo) hbdd)
  rw [setIntegral_sum_range measurableSet_Ioo hFn]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hpowInt : IntegrableOn (fun x : ℝ => x ^ (2 * n)) (Set.Ioo (0 : ℝ) 1) volume :=
    ((continuous_pow (2 * n)).continuousOn.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  rw [setIntegral_const_mul measurableSet_Ioo _ hpowInt,
    integral_Ioo_eq_interval (by fun_prop), integral_zero_one_pow n]
  ring

/-- **THE LEIBNIZ TENDSTO**: the ordered partial sums of the
alternating odd-inverse family tend to `pi/4` — the dominated arctan
route (DCT on the geometric partials, FTC value of the arctan
integral).  No `HasSum` is claimed for the conditional family; the
PAIR form below carries the absolute summability. -/
theorem tendsto_leibniz :
    Filter.Tendsto (fun N : ℕ =>
      ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / ((2 * n + 1 : ℕ) : ℝ))
      Filter.atTop (𝓝 (Real.pi / 4)) := by
  set F : ℕ → ℝ → ℝ := fun N a => (Set.Ioo (0 : ℝ) 1).indicator
    (fun x => ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * x ^ (2 * n)) a with hF
  set f : ℝ → ℝ := fun a => (Set.Ioo (0 : ℝ) 1).indicator
    (fun x => 1 / (1 + x ^ 2)) a with hf
  have hFmeas : ∀ N : ℕ, AEStronglyMeasurable (F N)
      (MeasureTheory.volume) := by
    intro N
    exact (Measurable.indicator (by fun_prop : Measurable
      (fun x => ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * x ^ (2 * n)))
      measurableSet_Ioo).aestronglyMeasurable
  -- the bound: 2 * indicator of the open unit interval
  have hBint : MeasureTheory.Integrable
      (fun a => 2 * (Set.Ioo (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) a)
      MeasureTheory.volume := by
    have h1 : MeasureTheory.Integrable ((Set.Ioo (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)))
        MeasureTheory.volume :=
      (integrable_indicator_iff measurableSet_Ioo).mpr
        (integrableOn_const (hs := (lt_of_le_of_lt (MeasureTheory.measure_mono Set.Ioo_subset_Ioc_self)
          measure_Ioc_lt_top).ne))
    exact h1.const_mul 2
  have h_bound : ∀ N : ℕ, ∀ᵐ a ∂volume,
      ‖F N a‖ ≤ 2 * (Set.Ioo (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) a := by
    intro N
    refine Filter.Eventually.of_forall (fun a => ?_)
    by_cases ha : a ∈ Set.Ioo (0 : ℝ) 1
    · have ha0 : 0 < a := Set.mem_Ioo.mp ha |>.1
      have ha1 : a < 1 := Set.mem_Ioo.mp ha |>.2
      simp only [hF, Set.indicator_of_mem ha, Real.norm_eq_abs, mul_one]
      exact leibniz_partial_bound N ha0.le ha1.le
    · simp only [hF, Set.indicator_of_notMem ha, norm_zero, mul_zero, le_rfl]
  have h_lim : ∀ᵐ a ∂volume,
      Filter.Tendsto (fun N => F N a) Filter.atTop (𝓝 (f a)) := by
    refine Filter.Eventually.of_forall (fun a => ?_)
    by_cases ha : a ∈ Set.Ioo (0 : ℝ) 1
    · have ha0 : 0 < a := Set.mem_Ioo.mp ha |>.1
      have ha1 : a < 1 := Set.mem_Ioo.mp ha |>.2
      have hps := leibniz_pointwise ha0 ha1
      have hsn : Summable fun n => ‖(-1 : ℝ) ^ n * a ^ (2 * n)‖ := by
        have hx2 : |a ^ 2| < 1 := by
          rw [abs_of_nonneg (sq_nonneg a)]
          nlinarith [mul_nonneg ha0.le (by linarith : (0 : ℝ) ≤ 1 - a), sq_nonneg a]
        have hgeo2 := hasSum_geometric_of_abs_lt_one hx2
        refine hgeo2.summable.congr (fun n => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (pow_nonneg ha0.le _), pow_mul]
      simp only [hF, hf, Set.indicator_of_mem ha]
      exact (hasSum_iff_tendsto_nat_of_summable_norm hsn).mp hps
    · simp only [hF, hf, Set.indicator_of_notMem ha]
      exact tendsto_const_nhds
  have hDCT := tendsto_integral_of_dominated_convergence
    (bound := fun a => 2 * (Set.Ioo (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) a)
    hFmeas hBint h_bound h_lim
  -- rewrite both sides into the partial-sum / arctan-value forms
  have hL : ∀ N : ℕ, ∫ a : ℝ, F N a ∂volume
      = ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / ((2 * n + 1 : ℕ) : ℝ) := by
    intro N
    rw [hF, integral_indicator measurableSet_Ioo]
    exact leibniz_partial_integral N
  have hR : ∫ a : ℝ, f a ∂volume = Real.pi / 4 := by
    rw [hf, integral_indicator measurableSet_Ioo]
    exact integral_arctan_piece
  rw [hR] at hDCT
  exact (Filter.tendsto_congr hL).mp hDCT

/-- **THE LEIBNIZ PAIR FORM (the assembly's input)**: the pair-weight
family `1/(4p+1) - 1/(4p+3)` is absolutely summable and sums to
`pi/4` — the R241 `hasSum_pair_harmonic` engine with the pair partial
sums identified as the even Leibniz partial sums. -/
theorem hasSum_pairLeibniz :
    HasSum (fun p : ℕ => 1 / ((4 * p + 1 : ℕ) : ℝ) - 1 / ((4 * p + 3 : ℕ) : ℝ))
      (Real.pi / 4) := by
  -- the shifted zeta dominates the pair norms
  have hzshift : Summable (fun p : ℕ => 1 / (((p + 1 : ℕ) : ℝ) ^ 2)) :=
    hasSum_zeta_two.summable.comp_injective
      (f := fun n : ℕ => (1 : ℝ) / ((n : ℕ) : ℝ) ^ 2)
      (i := fun p : ℕ => p + 1)
      (by
        intro a b hab
        have h' : a + 1 = b + 1 := hab
        omega)
  have hdom : ∀ p : ℕ,
      ‖(1 / ((4 * p + 1 : ℕ) : ℝ) - 1 / ((4 * p + 3 : ℕ) : ℝ))‖
        ≤ 1 / (((p + 1 : ℕ) : ℝ) ^ 2) := by
    intro p
    rw [Real.norm_eq_abs]
    have h1 : (0 : ℝ) < ((4 * p + 1 : ℕ) : ℝ) := by positivity
    have h2 : (0 : ℝ) < ((4 * p + 3 : ℕ) : ℝ) := by positivity
    have hAB : ((4 * p + 1 : ℕ) : ℝ) < ((4 * p + 3 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : (4 * p + 1 : ℕ) < 4 * p + 3)
    have hlt : 1 / ((4 * p + 3 : ℕ) : ℝ) < 1 / ((4 * p + 1 : ℕ) : ℝ) :=
      (one_div_lt_one_div h2 h1).mpr hAB
    rw [abs_of_pos (by rw [sub_pos]; exact hlt)]
    rw [div_sub_div (1 : ℝ) (1 : ℝ) (ne_of_gt h1) (ne_of_gt h2), one_mul, mul_one]
    have hBA : ((4 * p + 3 : ℕ) : ℝ) - ((4 * p + 1 : ℕ) : ℝ) = 2 := by
      push_cast
      ring
    rw [hBA]
    rw [div_le_div_iff₀
      (by positivity : (0 : ℝ) < ((4 * p + 1 : ℕ) : ℝ) * ((4 * p + 3 : ℕ) : ℝ))
      (by positivity : (0 : ℝ) < ((p + 1 : ℕ) : ℝ) ^ 2)]
    push_cast
    have hp : (0 : ℝ) ≤ ((p : ℕ) : ℝ) := Nat.cast_nonneg p
    nlinarith [sq_nonneg ((p : ℕ) : ℝ)]
  have hsumm : Summable (fun p : ℕ =>
      ‖(1 / ((4 * p + 1 : ℕ) : ℝ) - 1 / ((4 * p + 3 : ℕ) : ℝ))‖) :=
    Summable.of_norm_bounded hzshift
      (fun p => by rw [norm_norm]; exact hdom p)
  refine (hasSum_iff_tendsto_nat_of_summable_norm hsumm).mpr ?_
  -- the pair partial sums are the even Leibniz partial sums
  have hid : ∀ K : ℕ,
      ∑ p ∈ Finset.range K, (1 / ((4 * p + 1 : ℕ) : ℝ) - 1 / ((4 * p + 3 : ℕ) : ℝ))
      = ∑ n ∈ Finset.range (2 * K), (-1 : ℝ) ^ n / ((2 * n + 1 : ℕ) : ℝ) := by
    intro K
    induction K with
    | zero => simp
    | succ k ih =>
      have h1 : (2 * (k + 1) : ℕ) = 2 * k + 1 + 1 := by omega
      rw [Finset.sum_range_succ, ih, h1, Finset.sum_range_succ,
        Finset.sum_range_succ, add_assoc]
      have hpair : ((-1 : ℝ) ^ (2 * k) / (((2 * (2 * k) + 1 : ℕ) : ℝ))
          + (-1 : ℝ) ^ (2 * k + 1) / (((2 * (2 * k + 1) + 1 : ℕ) : ℝ)))
          = 1 / ((4 * k + 1 : ℕ) : ℝ) - 1 / ((4 * k + 3 : ℕ) : ℝ) := by
        rw [neg_one_pow_two_mul k, neg_one_pow_two_mul_add_one k]
        push_cast
        ring
      rw [hpair]
  exact (Filter.tendsto_congr hid).mpr (tendsto_leibniz.comp tendsto_two_mul)

/-! ## Section 6: the pair-norm license — the O(1/p^2) integral bound

The crude triangle bound on `pairQ` is only `O(1/p)` (NOT summable);
the license below rides the algebraic factorization of the pair
difference, which isolates the cancellation: the large piece of the
numerator carries the factor `(1 - E)` (worth `2 pi x`) making its
scaled integral `O(1/A^2)`, and the residual piece collapses onto
`e^{-pi B x}` (the far exponential), also `O(1/B^2)`. -/

/-- `int_0^inf x^2 e^{-b x} dx = 2/b^3` (port of the sealed R241
receipt, the Mellin engine at `p = 1, q = 2`). -/
private theorem integral_exp_neg_mul_two {b : ℝ} (hb : 0 < b) :
    ∫ x in Ioi (0 : ℝ), x ^ 2 * Real.exp (-b * x) ∂volume = 2 / b ^ 3 := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := 2) (b := b)
    (by norm_num) (by norm_num) hb
  simp only [Real.rpow_one, Real.rpow_two, div_one, mul_one] at h
  have h31 : (2 : ℝ) + 1 = 3 := by norm_num
  rw [h31] at h
  have hG : Real.Gamma (3 : ℝ) = 2 := by
    rw [(show (3 : ℝ) = 2 + 1 by norm_num), Real.Gamma_add_one two_ne_zero,
      (show Real.Gamma (2 : ℝ) = 1 by
        rw [(show (2 : ℝ) = 1 + 1 by norm_num), Real.Gamma_add_one one_ne_zero,
          Real.Gamma_one, one_mul]),
      mul_one]
  have key : b ^ (-(3 : ℝ)) = 1 / b ^ 3 := by
    have he : (-(3 : ℝ)) = (-(2 : ℝ)) + (-(1 : ℝ)) := by norm_num
    rw [he, Real.rpow_add hb, Real.rpow_neg hb.le, Real.rpow_two, Real.rpow_neg hb.le,
      Real.rpow_one, inv_eq_one_div, inv_eq_one_div]
    field_simp
  rw [h, hG, key]
  field_simp

/-- Integrability of `x^2 e^{-b x}` on the half-line for `b >= 1`
(port of the sealed R241 receipt, dominated by `x^2 e^{-x}`). -/
private theorem integrable_xsq_exp_neg_mul {b : ℝ} (hb : 1 ≤ b) :
    IntegrableOn (fun x : ℝ => x ^ 2 * Real.exp (-b * x)) (Ioi (0 : ℝ)) volume := by
  have hrec := integrableOn_rpow_mul_exp_neg_rpow (s := (2 : ℝ)) (p := (1 : ℝ))
    (by norm_num) (by norm_num)
  have hdom0 : MeasureTheory.Integrable
      (fun x : ℝ => x ^ 2 * Real.exp (-x)) (MeasureTheory.volume.restrict (Ioi (0 : ℝ))) := by
    refine hrec.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only [Real.rpow_one, Real.rpow_two]
  have hdom : ∀ x ∈ Ioi (0 : ℝ),
      ‖x ^ 2 * Real.exp (-b * x)‖ ≤ ‖x ^ 2 * Real.exp (-x)‖ := by
    intro x hx
    have hx0 : 0 ≤ x := (Set.mem_Ioi.mp hx).le
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ x ^ 2 * Real.exp (-b * x)),
      abs_of_nonneg (by positivity : (0:ℝ) ≤ x ^ 2 * Real.exp (-x))]
    have hd3 : Real.exp (-b * x) ≤ Real.exp (-x) := by
      refine Real.exp_le_exp.mpr ?_
      nlinarith [hb, hx0]
    exact mul_le_mul_of_nonneg_left hd3 (sq_nonneg x)
  have hmeas : AEStronglyMeasurable (fun x : ℝ => x ^ 2 * Real.exp (-b * x))
      (MeasureTheory.volume.restrict (Ioi (0 : ℝ))) :=
    (by fun_prop : Measurable (fun x : ℝ => x ^ 2 * Real.exp (-b * x))).aestronglyMeasurable
  exact MeasureTheory.Integrable.mono hdom0 hmeas
    (Filter.mem_of_superset (self_mem_ae_restrict measurableSet_Ioi) hdom)

/-- The shifted zeta family is summable (port of the sealed R241
receipt, `zeta(2)` precomposed with `p + 1`). -/
private theorem summable_zeta_shift :
    Summable (fun p : ℕ => 1 / (((p + 1 : ℕ) : ℝ) ^ 2)) :=
  hasSum_zeta_two.summable.comp_injective
    (f := fun n : ℕ => (1 : ℝ) / ((n : ℕ) : ℝ) ^ 2)
    (i := fun p : ℕ => p + 1)
    (by
      intro a b hab
      have h' : a + 1 = b + 1 := hab
      omega)

/-- **THE PAIR ALGEBRA**: the pair difference factors as
  pairQ p x = 8a (A (1-E) (1 - a^2 E) - 2E (1 + a^2)) / ((1+a^2)(1+b^2))
with `A = 4p+1`, `B = A+2`, `a = e^{-pi A x}`, `b = aE`, `E = e^{-2pi x}`.
The factorization is the license's engine: it separates the
cancellation (the `A`-piece carries `1 - E`) from the far exponential
(the residual piece collapses onto `b`). -/
private theorem pairQ_eq (p : ℕ) (x : ℝ) :
    pairQ p x
      = 8 * Real.exp (-Real.pi * ((4 * p + 1 : ℕ) : ℝ) * x)
        * (((4 * p + 1 : ℕ) : ℝ) * (1 - Real.exp (-2 * Real.pi * x))
            * (1 - Real.exp (-2 * Real.pi * ((4 * p + 2 : ℕ) : ℝ) * x))
          - 2 * Real.exp (-2 * Real.pi * x)
            * (1 + Real.exp (-2 * Real.pi * ((4 * p + 1 : ℕ) : ℝ) * x)))
        / ((1 + Real.exp (-2 * Real.pi * ((4 * p + 1 : ℕ) : ℝ) * x))
          * (1 + Real.exp (-2 * Real.pi * ((4 * p + 3 : ℕ) : ℝ) * x))) := by
  have h1 := chi_four_p_one p
  have h2 := chi_four_p_three p
  have hA2 : Real.exp (-2 * Real.pi * ((4 * p + 1 : ℕ) : ℝ) * x)
      = Real.exp (-Real.pi * ((4 * p + 1 : ℕ) : ℝ) * x)
        * Real.exp (-Real.pi * ((4 * p + 1 : ℕ) : ℝ) * x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hB2 : Real.exp (-2 * Real.pi * ((4 * p + 3 : ℕ) : ℝ) * x)
      = Real.exp (-Real.pi * ((4 * p + 3 : ℕ) : ℝ) * x)
        * Real.exp (-Real.pi * ((4 * p + 3 : ℕ) : ℝ) * x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hMid : Real.exp (-2 * Real.pi * ((4 * p + 2 : ℕ) : ℝ) * x)
      = Real.exp (-2 * Real.pi * ((4 * p + 1 : ℕ) : ℝ) * x)
        * Real.exp (-2 * Real.pi * x) := by
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  have hbx : Real.exp (-Real.pi * ((4 * p + 3 : ℕ) : ℝ) * x)
      = Real.exp (-Real.pi * ((4 * p + 1 : ℕ) : ℝ) * x)
        * Real.exp (-2 * Real.pi * x) := by
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  have hBA : ((4 * p + 3 : ℕ) : ℝ) = ((4 * p + 1 : ℕ) : ℝ) + 2 := by
    push_cast
    ring
  unfold pairQ diffLamTerm
  rw [h1, h2, hB2, hbx, hMid, hA2, hBA]
  field_simp
  ring

/-- **THE ABSTRACT PAIR-FRACTION BOUND**: with `A, a, E >= 0` and
`E <= 1`, `a^2 E <= 1`, the factorized pair fraction satisfies
`|8a N / D| <= 8aA(1-E) + 16aE` — the `A`-piece drops its `(1 - a^2 E)`
factor and the denominators, the residual piece cancels `(1 + a^2)`
against the denominator. -/
private theorem abs_pair_frac_bound {A a E : ℝ} (hA0 : 0 ≤ A) (ha0 : 0 ≤ a)
    (hE0 : 0 ≤ E) (hE1 : E ≤ 1) (haE : a * a * E ≤ 1) :
    |8 * a * (A * (1 - E) * (1 - a * a * E) - 2 * E * (1 + a * a))
      / ((1 + a * a) * (1 + a * a * E * E))|
      ≤ 8 * a * A * (1 - E) + 16 * a * E := by
  have ha2 : 0 ≤ a * a := mul_nonneg ha0 ha0
  have ha2E2 : 0 ≤ a * a * E * E := by positivity
  have hD : (1 : ℝ) ≤ (1 + a * a) * (1 + a * a * E * E) := by nlinarith
  have hD0 : (0 : ℝ) ≤ (1 + a * a) * (1 + a * a * E * E) := by linarith
  have hDpos : (0 : ℝ) < (1 + a * a) * (1 + a * a * E * E) := by linarith
  have h1E : 0 ≤ 1 - E := by linarith
  have h1aE : 0 ≤ 1 - a * a * E := by linarith
  have hu : 0 ≤ A * (1 - E) * (1 - a * a * E) := by positivity
  have hv : 0 ≤ 2 * E * (1 + a * a) := by positivity
  set N := A * (1 - E) * (1 - a * a * E) - 2 * E * (1 + a * a) with hN
  set D := (1 + a * a) * (1 + a * a * E * E) with hDdef
  have habsN : |N| ≤ A * (1 - E) * (1 - a * a * E) + 2 * E * (1 + a * a) := by
    rw [hN, sub_eq_add_neg]
    exact (abs_add_le _ _).trans_eq (by rw [abs_of_nonneg hu, abs_neg, abs_of_nonneg hv])
  rw [abs_div, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 8),
    abs_of_nonneg ha0, abs_of_nonneg hD0]
  have h1 : 8 * a * |N| / D ≤ 8 * a * (A * (1 - E) * (1 - a * a * E)
      + 2 * E * (1 + a * a)) / D :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left habsN (by positivity)) hD0
  have hsplit : 8 * a * (A * (1 - E) * (1 - a * a * E)
      + 2 * E * (1 + a * a)) / D
      = 8 * a * (A * (1 - E) * (1 - a * a * E)) / D
        + 8 * a * (2 * E * (1 + a * a)) / D := by ring
  have huD : 8 * a * (A * (1 - E) * (1 - a * a * E)) / D
      ≤ 8 * a * A * (1 - E) := by
    have hinner : A * (1 - E) * (1 - a * a * E) / D ≤ A * (1 - E) := by
      rw [div_le_iff₀ hDpos]
      have hAE : 0 ≤ A * (1 - E) := mul_nonneg hA0 h1E
      have ha2E : 0 ≤ a * a * E := mul_nonneg ha2 hE0
      have hstep : A * (1 - E) * (1 - a * a * E) ≤ A * (1 - E) := by nlinarith [hAE, ha2E]
      nlinarith [hstep, hAE, hD]
    have hmul := mul_le_mul_of_nonneg_left hinner (by positivity : (0:ℝ) ≤ 8 * a)
    calc 8 * a * (A * (1 - E) * (1 - a * a * E)) / D
        = 8 * a * (A * (1 - E) * (1 - a * a * E) / D) := by ring
      _ ≤ 8 * a * (A * (1 - E)) := hmul
      _ = 8 * a * A * (1 - E) := by ring
  have hvD : 8 * a * (2 * E * (1 + a * a)) / D ≤ 16 * a * E := by
    have hinner : 2 * E * (1 + a * a) / D ≤ 2 * E := by
      rw [div_le_iff₀ hDpos]
      rw [hDdef]
      nlinarith [hE0, ha2, ha2E2]
    have hmul := mul_le_mul_of_nonneg_left hinner (by positivity : (0:ℝ) ≤ 8 * a)
    calc 8 * a * (2 * E * (1 + a * a)) / D
        = 8 * a * (2 * E * (1 + a * a) / D) := by ring
      _ ≤ 8 * a * (2 * E) := hmul
      _ = 16 * a * E := by ring
  exact ((h1.trans_eq hsplit).trans (add_le_add huD hvD))

/-- **THE POINTWISE PAIR BOUND**: `|pairQ p x| <= 16 pi A x e^{-pi A x}
+ 16 e^{-pi B x}` for `x >= 0` — the abstract fraction bound with
`1 - e^{-2pi x} <= 2 pi x` cashed in, the residual piece folded onto
the far exponential `b = aE = e^{-pi (A+2) x}`. -/
private theorem abs_pairQ_le (p : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |pairQ p x|
      ≤ 16 * Real.pi * ((4 * p + 1 : ℕ) : ℝ)
          * (x * Real.exp (-Real.pi * ((4 * p + 1 : ℕ) : ℝ) * x))
        + 16 * Real.exp (-Real.pi * ((4 * p + 3 : ℕ) : ℝ) * x) := by
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  have h2πx : 0 ≤ 2 * Real.pi * x := by positivity
  set A : ℝ := ((4 * p + 1 : ℕ) : ℝ)
  set a : ℝ := Real.exp (-Real.pi * A * x)
  set E : ℝ := Real.exp (-2 * Real.pi * x)
  have hE1 : E ≤ 1 := by
    simpa [E] using Real.exp_le_exp.mpr (show (-2 : ℝ) * Real.pi * x ≤ 0 by nlinarith)
  have ha1 : a ≤ 1 := by
    have hnn : 0 ≤ Real.pi * A * x := by positivity
    simpa [a] using Real.exp_le_exp.mpr (show -Real.pi * A * x ≤ 0 by linarith)
  have haE : a * a * E ≤ 1 := by
    have ha0 : 0 ≤ a := by positivity
    have hE0 : 0 ≤ E := by positivity
    nlinarith [mul_le_mul_of_nonneg_left ha1 ha0]
  have hb := abs_pair_frac_bound (A := A) (a := a) (E := E)
    (by positivity) (by positivity) (by positivity) hE1 haE
  have hA2 : Real.exp (-2 * Real.pi * A * x) = a * a := by
    simp only [a, ← Real.exp_add]; apply congrArg Real.exp; ring
  have hMid : Real.exp (-2 * Real.pi * ((4 * p + 2 : ℕ) : ℝ) * x) = a * a * E := by
    simp only [a, E, A, ← Real.exp_add]; apply congrArg Real.exp; push_cast; ring
  have hB2 : Real.exp (-2 * Real.pi * ((4 * p + 3 : ℕ) : ℝ) * x) = a * a * E * E := by
    simp only [a, E, A, ← Real.exp_add]; apply congrArg Real.exp; push_cast; ring
  have hlhs : pairQ p x = 8 * a * (A * (1 - E) * (1 - a * a * E) - 2 * E * (1 + a * a))
      / ((1 + a * a) * (1 + a * a * E * E)) := by
    rw [pairQ_eq p x]
    change 8 * a * (A * (1 - E) * (1 - Real.exp (-2 * Real.pi * ((4 * p + 2 : ℕ) : ℝ) * x))
        - 2 * E * (1 + Real.exp (-2 * Real.pi * A * x)))
      / ((1 + Real.exp (-2 * Real.pi * A * x))
        * (1 + Real.exp (-2 * Real.pi * ((4 * p + 3 : ℕ) : ℝ) * x))) = _
    rw [hA2, hMid, hB2]
  rw [hlhs]
  refine hb.trans ?_
  have h1E : 1 - E ≤ 2 * Real.pi * x := by
    have h := one_sub_exp_neg_le h2πx
    have heq : Real.exp (-(2 * Real.pi * x)) = E := by
      simp only [E]; apply congrArg Real.exp; ring
    rwa [heq] at h
  have hfold : a * E = Real.exp (-Real.pi * ((4 * p + 3 : ℕ) : ℝ) * x) := by
    simp only [a, E, A, ← Real.exp_add]
    apply congrArg Real.exp
    push_cast
    ring
  have hP1 : 8 * a * A * (1 - E) ≤ 16 * Real.pi * A * (x * a) := by
    have hnn : 0 ≤ 8 * a * A := by positivity
    have hmul := mul_le_mul_of_nonneg_left h1E hnn
    exact hmul.trans_eq (by ring)
  have hP2 : 16 * a * E ≤ 16 * Real.exp (-Real.pi * ((4 * p + 3 : ℕ) : ℝ) * x) := by
    rw [mul_assoc, hfold]
  exact add_le_add hP1 hP2

/-- Integrability of the absolute pair integrand (dominated by the
same dominator as the license). -/
private theorem integrable_abs_x_mul_pairQ (p : ℕ) :
    IntegrableOn (fun x : ℝ => |x * pairQ p x|) (Ioi (0 : ℝ)) volume :=
  (integrable_x_mul_pairQ p).norm

/-- **THE PAIR-NORM LICENSE**: `int |x pairQ p x| <= 48/(pi^2 (p+1)^2)`
— the two Gamma-evaluated pieces of the pointwise bound
(`32/(pi^2 A^2) + 16/(pi^2 B^2)`), coarsely dominated by the shifted
zeta.  This is the O(1/p^2) bound the swap rides; the crude triangle
bound would only give O(1/p), NOT summable. -/
private theorem integral_abs_x_mul_pairQ_le (p : ℕ) :
    ∫ x in Ioi (0 : ℝ), |x * pairQ p x| ∂volume
      ≤ 48 / (Real.pi ^ 2 * ((p + 1 : ℕ) : ℝ) ^ 2) := by
  have hA1 : (1 : ℝ) ≤ Real.pi * ((4 * p + 1 : ℕ) : ℝ) := by
    have h1 : (1 : ℝ) ≤ ((4 * p + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : (1:ℕ) ≤ 4 * p + 1)
    have hπ : (1 : ℝ) ≤ Real.pi := by
      have := pi_gt_three
      linarith
    nlinarith [h1, hπ]
  have hB1 : (1 : ℝ) ≤ Real.pi * ((4 * p + 3 : ℕ) : ℝ) := by
    have h1 : (1 : ℝ) ≤ ((4 * p + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : (1:ℕ) ≤ 4 * p + 3)
    have hπ : (1 : ℝ) ≤ Real.pi := by
      have := pi_gt_three
      linarith
    nlinarith [h1, hπ]
  have hApos : (0 : ℝ) < Real.pi * ((4 * p + 1 : ℕ) : ℝ) := by positivity
  have hBpos : (0 : ℝ) < Real.pi * ((4 * p + 3 : ℕ) : ℝ) := by positivity
  have hDint : IntegrableOn (fun x : ℝ =>
      16 * Real.pi * ((4 * p + 1 : ℕ) : ℝ)
        * (x ^ 2 * Real.exp (-(Real.pi * ((4 * p + 1 : ℕ) : ℝ)) * x))
      + 16 * (x * Real.exp (-(Real.pi * ((4 * p + 3 : ℕ) : ℝ)) * x)))
      (Ioi (0 : ℝ)) volume :=
    (integrable_xsq_exp_neg_mul hA1).const_mul
      (16 * Real.pi * ((4 * p + 1 : ℕ) : ℝ)) |>.add
      ((integrable_x_exp_neg_mul hB1).const_mul 16)
  have hdom : ∀ x ∈ Ioi (0 : ℝ),
      |x * pairQ p x| ≤ 16 * Real.pi * ((4 * p + 1 : ℕ) : ℝ)
        * (x ^ 2 * Real.exp (-(Real.pi * ((4 * p + 1 : ℕ) : ℝ)) * x))
      + 16 * (x * Real.exp (-(Real.pi * ((4 * p + 3 : ℕ) : ℝ)) * x)) := by
    intro x hx
    have hx0 : 0 ≤ x := (Set.mem_Ioi.mp hx).le
    have hb := abs_pairQ_le p hx0
    have e1 : Real.exp (-Real.pi * ((4 * p + 1 : ℕ) : ℝ) * x)
        = Real.exp (-(Real.pi * ((4 * p + 1 : ℕ) : ℝ)) * x) := by congr 1; ring
    have e2 : Real.exp (-Real.pi * ((4 * p + 3 : ℕ) : ℝ) * x)
        = Real.exp (-(Real.pi * ((4 * p + 3 : ℕ) : ℝ)) * x) := by congr 1; ring
    rw [e1, e2] at hb
    rw [abs_mul, abs_of_nonneg hx0]
    have hsplit : x * (16 * Real.pi * ((4 * p + 1 : ℕ) : ℝ)
        * (x * Real.exp (-(Real.pi * ((4 * p + 1 : ℕ) : ℝ)) * x))
        + 16 * Real.exp (-(Real.pi * ((4 * p + 3 : ℕ) : ℝ)) * x))
        = 16 * Real.pi * ((4 * p + 1 : ℕ) : ℝ)
          * (x ^ 2 * Real.exp (-(Real.pi * ((4 * p + 1 : ℕ) : ℝ)) * x))
        + 16 * (x * Real.exp (-(Real.pi * ((4 * p + 3 : ℕ) : ℝ)) * x)) := by
      ring
    exact (mul_le_mul_of_nonneg_left hb hx0).trans_eq hsplit
  have habs := integrable_abs_x_mul_pairQ p
  have hmono := setIntegral_mono measurableSet_Ioi habs hDint hdom
  -- evaluate the dominator's integral
  have hSqInt : IntegrableOn (fun x : ℝ => x ^ 2
      * Real.exp (-(Real.pi * ((4 * p + 1 : ℕ) : ℝ)) * x)) (Ioi (0 : ℝ)) volume :=
    integrable_xsq_exp_neg_mul hA1
  have hApInt : IntegrableOn (fun x : ℝ => 16 * Real.pi * ((4 * p + 1 : ℕ) : ℝ)
      * (x ^ 2 * Real.exp (-(Real.pi * ((4 * p + 1 : ℕ) : ℝ)) * x)))
      (Ioi (0 : ℝ)) volume :=
    hSqInt.const_mul (16 * Real.pi * ((4 * p + 1 : ℕ) : ℝ))
  have hBInt : IntegrableOn (fun x : ℝ => x
      * Real.exp (-(Real.pi * ((4 * p + 3 : ℕ) : ℝ)) * x)) (Ioi (0 : ℝ)) volume :=
    integrable_x_exp_neg_mul hB1
  have hB16Int : IntegrableOn (fun x : ℝ => 16 * (x
      * Real.exp (-(Real.pi * ((4 * p + 3 : ℕ) : ℝ)) * x))) (Ioi (0 : ℝ)) volume :=
    hBInt.const_mul 16
  have hDval : ∫ x in Ioi (0 : ℝ), 16 * Real.pi * ((4 * p + 1 : ℕ) : ℝ)
      * (x ^ 2 * Real.exp (-(Real.pi * ((4 * p + 1 : ℕ) : ℝ)) * x))
      + 16 * (x * Real.exp (-(Real.pi * ((4 * p + 3 : ℕ) : ℝ)) * x)) ∂volume
      = 16 * Real.pi * ((4 * p + 1 : ℕ) : ℝ) * (2 / (Real.pi * ((4 * p + 1 : ℕ) : ℝ)) ^ 3)
        + 16 * (1 / (Real.pi * ((4 * p + 3 : ℕ) : ℝ)) ^ 2) := by
    rw [setIntegral_add measurableSet_Ioi hApInt hB16Int,
      setIntegral_const_mul measurableSet_Ioi
        (16 * Real.pi * ((4 * p + 1 : ℕ) : ℝ)) hSqInt,
      integral_exp_neg_mul_two hApos,
      setIntegral_const_mul measurableSet_Ioi 16 hBInt,
      integral_exp_neg_mul hBpos]
  -- the numeric cash-out
  have hq : ((p + 1 : ℕ) : ℝ) ≤ ((4 * p + 1 : ℕ) : ℝ) :=
    by exact_mod_cast (by omega : (p + 1 : ℕ) ≤ 4 * p + 1)
  have hqb : ((p + 1 : ℕ) : ℝ) ≤ ((4 * p + 3 : ℕ) : ℝ) :=
    by exact_mod_cast (by omega : (p + 1 : ℕ) ≤ 4 * p + 3)
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  have hqπpos : (0 : ℝ) < Real.pi * ((p + 1 : ℕ) : ℝ) :=
    mul_pos hπ (by positivity)
  have s1 : 16 * Real.pi * ((4 * p + 1 : ℕ) : ℝ)
      * (2 / (Real.pi * ((4 * p + 1 : ℕ) : ℝ)) ^ 3)
      = 32 / (Real.pi * ((4 * p + 1 : ℕ) : ℝ)) ^ 2 := by
    have hpos : (0 : ℝ) < Real.pi * ((4 * p + 1 : ℕ) : ℝ) := hApos
    field_simp
    ring
  have mono1 : 32 / (Real.pi * ((4 * p + 1 : ℕ) : ℝ)) ^ 2
      ≤ 32 / (Real.pi * ((p + 1 : ℕ) : ℝ)) ^ 2 := by
    have hple : Real.pi * ((p + 1 : ℕ) : ℝ)
        ≤ Real.pi * ((4 * p + 1 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hq hπ.le
    have haπpos : (0 : ℝ) < Real.pi * ((4 * p + 1 : ℕ) : ℝ) := hApos
    have hs : (Real.pi * ((p + 1 : ℕ) : ℝ)) ^ 2
        ≤ (Real.pi * ((4 * p + 1 : ℕ) : ℝ)) ^ 2 := by
      nlinarith [hple, hqπpos, haπpos, sq_nonneg (Real.pi * ((p + 1 : ℕ) : ℝ))]
    rw [div_le_div_iff₀
      (by positivity : (0 : ℝ) < (Real.pi * ((4 * p + 1 : ℕ) : ℝ)) ^ 2)
      (by positivity : (0 : ℝ) < (Real.pi * ((p + 1 : ℕ) : ℝ)) ^ 2)]
    linarith [hs]
  have mono2 : 16 * (1 / (Real.pi * ((4 * p + 3 : ℕ) : ℝ)) ^ 2)
      ≤ 16 * (1 / (Real.pi * ((p + 1 : ℕ) : ℝ)) ^ 2) := by
    have hple : Real.pi * ((p + 1 : ℕ) : ℝ)
        ≤ Real.pi * ((4 * p + 3 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hqb hπ.le
    have hbπpos : (0 : ℝ) < Real.pi * ((4 * p + 3 : ℕ) : ℝ) := hBpos
    have hs : (Real.pi * ((p + 1 : ℕ) : ℝ)) ^ 2
        ≤ (Real.pi * ((4 * p + 3 : ℕ) : ℝ)) ^ 2 := by
      nlinarith [hple, hqπpos, hbπpos, sq_nonneg (Real.pi * ((p + 1 : ℕ) : ℝ))]
    exact mul_le_mul_of_nonneg_left
      ((one_div_le_one_div
        (by positivity : (0 : ℝ) < (Real.pi * ((4 * p + 3 : ℕ) : ℝ)) ^ 2)
        (by positivity : (0 : ℝ) < (Real.pi * ((p + 1 : ℕ) : ℝ)) ^ 2)).mpr hs) (by norm_num)
  have hfinal : 32 / (Real.pi * ((p + 1 : ℕ) : ℝ)) ^ 2
      + 16 * (1 / (Real.pi * ((p + 1 : ℕ) : ℝ)) ^ 2)
      = 48 / (Real.pi ^ 2 * ((p + 1 : ℕ) : ℝ) ^ 2) := by
    have hpos : (0 : ℝ) < Real.pi * ((p + 1 : ℕ) : ℝ) := hqπpos
    field_simp
    ring
  have hfin : 16 * Real.pi * ((4 * p + 1 : ℕ) : ℝ)
      * (2 / (Real.pi * ((4 * p + 1 : ℕ) : ℝ)) ^ 3)
      + 16 * (1 / (Real.pi * ((4 * p + 3 : ℕ) : ℝ)) ^ 2)
      ≤ 48 / (Real.pi ^ 2 * ((p + 1 : ℕ) : ℝ) ^ 2) := by
    rw [s1]
    have hstep := add_le_add mono1 mono2
    exact hstep.trans_eq hfinal
  exact (hmono.trans_eq hDval).trans hfin

/-- The license is summable: the integral norms of the pair family form
a shifted-zeta family. -/
private theorem summable_integral_abs_x_mul_pairQ :
    Summable (fun p : ℕ => ∫ x in Ioi (0 : ℝ), |x * pairQ p x| ∂volume) := by
  have hz : Summable (fun p : ℕ => (48 / Real.pi ^ 2)
      * (1 / (((p + 1 : ℕ) : ℝ) ^ 2))) :=
    summable_zeta_shift.mul_left (48 / Real.pi ^ 2)
  refine Summable.of_norm_bounded hz (fun p => ?_)
  rw [Real.norm_eq_abs]
  have hnn : (0 : ℝ) ≤ ∫ x in Ioi (0 : ℝ), |x * pairQ p x| ∂volume :=
    integral_nonneg (fun x => abs_nonneg (x * pairQ p x))
  rw [abs_of_nonneg hnn]
  have heq : 48 / (Real.pi ^ 2 * ((p + 1 : ℕ) : ℝ) ^ 2)
      = (48 / Real.pi ^ 2) * (1 / (((p + 1 : ℕ) : ℝ) ^ 2)) := by
    have hpos : (0 : ℝ) < Real.pi ^ 2 * ((p + 1 : ℕ) : ℝ) ^ 2 := by positivity
    field_simp
  exact (integral_abs_x_mul_pairQ_le p).trans_eq heq

/-- **THE SWAP (W2-B's engine)**: the pair integrals sum to the
integral of the pair tsum — Mathlib's dominated exchange, licensed by
the summable integral norms. -/
private theorem hasSum_integral_x_mul_pairQ :
    HasSum (fun p : ℕ => ∫ x in Ioi (0 : ℝ), x * pairQ p x ∂volume)
      (∫ x in Ioi (0 : ℝ), x * (∑' p, pairQ p x) ∂volume) := by
  have h := hasSum_integral_of_summable_integral_norm
    (F := fun p : ℕ => fun x : ℝ => x * pairQ p x)
    (μ := MeasureTheory.volume.restrict (Ioi (0 : ℝ)))
    (fun p => integrable_x_mul_pairQ p)
    (summable_integral_abs_x_mul_pairQ)
  have hIeq : (∫ x in Ioi (0 : ℝ), x * (∑' p, pairQ p x) ∂volume)
      = (∫ x in Ioi (0 : ℝ), ∑' p, x * pairQ p x ∂volume) := by
    rw [setIntegral_congr measurableSet_Ioi
      (fun x hx => (tsum_mul_left).symm : ∀ x ∈ Ioi (0 : ℝ),
        x * (∑' p, pairQ p x) = ∑' p, x * pairQ p x)]
  rw [hIeq]
  exact h

/-! ## Section 7: the pointwise regroup — the pair family carries
the difference Lambert series at every fixed `t > 0` -/

/-- The pointwise norm bound: the denominator exceeds 1 and the
character is bounded (`chiMinusFour_norm`, public), so
`|diffLamTerm m t| <= 8 (m+1) e^{-pi (m+1) t}`. -/
private theorem abs_diffLamTerm_le (m : ℕ) (t : ℝ) :
    ‖diffLamTerm m t‖
      ≤ 8 * ((m + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) * t) := by
  have habs : ∀ y : ℝ, (0 : ℝ) ≤ y → ‖y‖ = y := fun y hy => by
    rw [Real.norm_eq_abs, abs_of_nonneg hy]
  have hexp : (0 : ℝ) ≤ Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * t) := by positivity
  have hchi : ‖chiMinusFour ((m + 1 : ℕ) : ℤ)‖ ≤ 1 := by
    unfold chiMinusFour
    split_ifs <;> norm_num
  have hd0 : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) * t) := by positivity
  unfold diffLamTerm
  rw [norm_div, norm_mul, norm_mul, norm_mul,
    habs 8 (by norm_num), habs ((m + 1 : ℕ) : ℝ) hd0,
    habs (Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) * t)) he0]
  have hden1 : (1 : ℝ) ≤ ‖1 + Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * t)‖ := by
    rw [habs _ (by positivity)]
    linarith [hexp]
  have hdenpos : (0 : ℝ) < ‖1 + Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * t)‖ :=
    lt_of_lt_of_le (by norm_num) hden1
  rw [div_le_iff₀ hdenpos]
  have hde : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) * t) :=
    mul_nonneg hd0 he0
  have hs1 : 8 * ‖chiMinusFour ((m + 1 : ℕ) : ℤ)‖
      * ((m + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) * t)
      ≤ 8 * ((m + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) * t) := by
    have h1 : 8 * ‖chiMinusFour ((m + 1 : ℕ) : ℤ)‖ ≤ 8 := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hde
    linarith
  have hs2 : 8 * ((m + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) * t)
      ≤ 8 * ((m + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) * t)
        * ‖1 + Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * t)‖ := by
    have h2 := mul_le_mul_of_nonneg_left hden1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hde)
    linarith
  exact hs1.trans hs2

/-- The difference Lambert family is absolutely summable at every
`t > 0` (geometric decay with the polynomial factor, the
`summable_pow_mul_geometric_of_norm_lt_one` engine). -/
private theorem summable_diffLamTerm_norm {t : ℝ} (ht : 0 < t) :
    Summable (fun m : ℕ => ‖diffLamTerm m t‖) := by
  have hr : (0 : ℝ) < Real.exp (-Real.pi * t) := Real.exp_pos _
  have hr1 : Real.exp (-Real.pi * t) < 1 := by
    have h : Real.exp (-Real.pi * t) < Real.exp (0 : ℝ) :=
      Real.exp_lt_exp.mpr (by nlinarith [Real.pi_pos, ht])
    simpa using h
  have hrr : |Real.exp (-Real.pi * t)| < 1 := by
    rw [abs_of_nonneg hr.le]
    exact hr1
  have hA0 : Summable (fun m : ℕ =>
      ((m : ℕ) ^ 1 : ℝ) * Real.exp (-Real.pi * t) ^ m) :=
    summable_pow_mul_geometric_of_norm_lt_one 1 hrr
  have hA : Summable (fun m : ℕ =>
      (m : ℝ) * Real.exp (-Real.pi * t) ^ m) := by
    have heq : (fun m : ℕ => (m : ℝ) * Real.exp (-Real.pi * t) ^ m)
        = fun m : ℕ => ((m : ℕ) ^ 1 : ℝ) * Real.exp (-Real.pi * t) ^ m := by
      funext m
      simp only [Nat.cast_one, pow_one]
    rw [heq]
    exact hA0
  have hB : Summable (fun m : ℕ => Real.exp (-Real.pi * t) ^ m) :=
    summable_geometric_of_abs_lt_one hrr
  have hg : Summable (fun m : ℕ =>
      (8 * Real.exp (-Real.pi * t)) * ((m : ℝ) * Real.exp (-Real.pi * t) ^ m
        + Real.exp (-Real.pi * t) ^ m)) := by
    have h := (hA.mul_left (8 * Real.exp (-Real.pi * t))).add
      (hB.mul_left (8 * Real.exp (-Real.pi * t)))
    have heq : (fun m : ℕ => (8 * Real.exp (-Real.pi * t))
          * ((m : ℝ) * Real.exp (-Real.pi * t) ^ m
            + Real.exp (-Real.pi * t) ^ m))
        = fun m : ℕ => (8 * Real.exp (-Real.pi * t))
          * ((m : ℝ) * Real.exp (-Real.pi * t) ^ m)
          + (8 * Real.exp (-Real.pi * t))
            * (Real.exp (-Real.pi * t) ^ m) := by
      funext m
      ring
    rw [heq]
    exact h
  refine Summable.of_norm_bounded hg (fun m => ?_)
  have hle := abs_diffLamTerm_le m t
  rw [exp_pow_nat (m + 1) t] at hle
  have hdist : 8 * ((m + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * t) ^ (m + 1)
      = (8 * Real.exp (-Real.pi * t))
        * ((m : ℝ) * Real.exp (-Real.pi * t) ^ m
          + Real.exp (-Real.pi * t) ^ m) := by
    push_cast
    rw [pow_add, pow_one]
    ring
  rw [norm_norm]
  exact hle.trans_eq hdist

/-- The pair family is absolutely summable at every `t > 0` (the two
pair strands are subsequences of the summable m-family). -/
private theorem summable_pairQ_norm {t : ℝ} (ht : 0 < t) :
    Summable (fun p : ℕ => ‖pairQ p t‖) := by
  have hL := summable_diffLamTerm_norm ht
  have hE : Summable (fun p : ℕ => ‖diffLamTerm (4 * p) t‖) :=
    hL.comp_injective (i := fun p : ℕ => 4 * p)
      (by
        intro a b hab
        dsimp only at hab
        omega)
  have hO : Summable (fun p : ℕ => ‖diffLamTerm (4 * p + 2) t‖) :=
    hL.comp_injective (i := fun p : ℕ => 4 * p + 2)
      (by
        intro a b hab
        dsimp only at hab
        omega)
  have hP := hE.add hO
  refine Summable.of_norm_bounded hP (fun p => ?_)
  rw [norm_norm]
  exact norm_add_le (diffLamTerm (4 * p) t) (diffLamTerm (4 * p + 2) t)

/-- The odd strand of the difference family vanishes (the character is
zero on even indices). -/
private theorem diffLamTerm_odd_zero (k : ℕ) (t : ℝ) :
    diffLamTerm (2 * k + 1) t = 0 := by
  unfold diffLamTerm
  have hcast : ((2 * k + 2 : ℕ) : ℤ) = ((2 * (k + 1) : ℕ) : ℤ) := by push_cast; ring
  rw [hcast, chi_zero (k + 1)]
  simp

/-- **THE POINTWISE REGROUP**: at every fixed `t > 0` the pair tsum
carries the whole difference Lambert series,
`(sum' p, pairQ p t) = (sum' m, diffLamTerm m t)` — the double
`tsum_even_add_odd` split (the odd m-strand vanishes, the even strand
splits into the two pair strands). -/
private theorem pairQ_tsum_eq {t : ℝ} (ht : 0 < t) :
    (∑' p, pairQ p t) = (∑' m, diffLamTerm m t) := by
  have hL := summable_diffLamTerm_norm ht
  have hLval : Summable (fun m : ℕ => diffLamTerm m t) :=
    Summable.of_norm_bounded hL (fun m => le_rfl)
  -- step A: the odd m-strand vanishes
  have hOddZero : HasSum (fun k : ℕ => diffLamTerm (2 * k + 1) t) 0 :=
    hasSum_zero.congr_fun (fun k => diffLamTerm_odd_zero k t)
  have hOdd : Summable (fun k : ℕ => diffLamTerm (2 * k + 1) t) := hOddZero.summable
  have hEven : Summable (fun k : ℕ => diffLamTerm (2 * k) t) :=
    hLval.comp_injective (i := fun k : ℕ => 2 * k)
      (by
        intro a b hab
        dsimp only at hab
        omega)
  have hparA := tsum_even_add_odd (f := fun m => diffLamTerm m t) hEven hOdd
  have hzA : ∑' k, diffLamTerm (2 * k + 1) t = 0 := hOddZero.tsum_eq
  rw [hzA, add_zero] at hparA
  -- hparA : sum' m, diffLamTerm m t = sum' k, diffLamTerm (2 * k) t
  -- step B: the even strand splits into the pair strands
  have hEven2 : Summable (fun p : ℕ => diffLamTerm (2 * (2 * p)) t) :=
    hEven.comp_injective (i := fun p : ℕ => 2 * p)
      (by
        intro a b hab
        dsimp only at hab
        omega)
  have hOdd2 : Summable (fun p : ℕ => diffLamTerm (2 * (2 * p + 1)) t) :=
    hEven.comp_injective (i := fun p : ℕ => 2 * p + 1)
      (by
        intro a b hab
        dsimp only at hab
        omega)
  have hparB := tsum_even_add_odd (f := fun k => diffLamTerm (2 * k) t) hEven2 hOdd2
  -- congr the strands to the 4p / 4p+2 shapes
  have h4p : ∑' p, diffLamTerm (2 * (2 * p)) t = ∑' p, diffLamTerm (4 * p) t :=
    tsum_congr (fun p => by congr 1; omega)
  have h4p2 : ∑' p, diffLamTerm (2 * (2 * p + 1)) t
      = ∑' p, diffLamTerm (4 * p + 2) t :=
    tsum_congr (fun p => by congr 1; omega)
  rw [h4p, h4p2] at hparB
  -- step C: the pair tsum splits by tsum_add
  have hS4p : Summable (fun p : ℕ => diffLamTerm (4 * p) t) :=
    hLval.comp_injective (i := fun p : ℕ => 4 * p)
      (by
        intro a b hab
        dsimp only at hab
        omega)
  have hS4p2 : Summable (fun p : ℕ => diffLamTerm (4 * p + 2) t) :=
    hLval.comp_injective (i := fun p : ℕ => 4 * p + 2)
      (by
        intro a b hab
        dsimp only at hab
        omega)
  have hC : (∑' p, (diffLamTerm (4 * p) t + diffLamTerm (4 * p + 2) t))
      = (∑' p, diffLamTerm (4 * p) t) + (∑' p, diffLamTerm (4 * p + 2) t) :=
    hS4p.tsum_add hS4p2
  have hQ : (∑' p, pairQ p t) = ∑' p, (diffLamTerm (4 * p) t + diffLamTerm (4 * p + 2) t) := rfl
  rw [hQ, hC, hparB, hparA]

/-! ## Section 8: W2-B — the assembly and the cascade cash-out -/

/-- W2-B, THE ASSEMBLY (conditional on the single named difference
Lambert `HasSum` hypothesis `DiffLambertHyp`, never claimed): the
honest object of the second Epstein evaluation closes —
`ZAdic1000 - ZAdic1110 = 2 * pi * catalan`.  Receipt: the dominated
swap (`hasSum_integral_x_mul_pairQ`, Section 6) and `HasSum.unique`
identify the integrated pair sum with the scaled Leibniz value
`(8 catalan / pi^2) * (pi / 4)` (`hasSum_pairLeibniz.mul_left`,
Section 5); the hypothesis and the pointwise regroup
(`pairQ_tsum_eq`, Section 7) identify the same integrand with
`x * (thetaFour x * thetaT x * (thetaT x ^ 2 - thetaFour x ^ 2))`
pointwise on `Ioi 0`.  The hypothesis is consumed exactly once, at
the pointwise identification; the paid `gauss1000_sub_gauss1110_eq`
spine and `kernelDiff_integrable_full` carry the difference integral. -/
theorem zadic1000_sub_ZAdic1110_eq_of_diffLambertHyp (hyp : DiffLambertHyp) :
    ZAdic1000 - ZAdic1110 = 2 * Real.pi * catalan := by
  -- step 1: the integral family has the scaled-Leibniz value
  have hint : HasSum (fun p : ℕ => ∫ x in Ioi (0 : ℝ), x * pairQ p x ∂volume)
      ((8 * catalan / Real.pi ^ 2) * (Real.pi / 4)) :=
    (hasSum_pairLeibniz.mul_left (8 * catalan / Real.pi ^ 2)).congr_fun
      (fun p => integral_x_pairQ p)
  -- step 2: uniqueness vs the swap
  have hW : ∫ x in Ioi (0 : ℝ), x * (∑' p, pairQ p x) ∂volume
      = (8 * catalan / Real.pi ^ 2) * (Real.pi / 4) :=
    hasSum_integral_x_mul_pairQ.unique hint
  -- step 3: the pointwise identification (the hypothesis consumed ONCE)
  have hpt : ∀ x ∈ Ioi (0 : ℝ),
      x * (∑' p, pairQ p x)
      = x * (thetaFour x * thetaT x * (thetaT x ^ 2 - thetaFour x ^ 2)) := by
    intro x hx
    have hx0 : (0 : ℝ) < x := Set.mem_Ioi.mp hx
    rw [pairQ_tsum_eq hx0, (hyp x hx0).tsum_eq]
  -- step 4: the kernel integral identity (the 8 rides inside: no rescale)
  have hW' : ∫ x in Ioi (0 : ℝ),
      x * (thetaFour x * thetaT x * (thetaT x ^ 2 - thetaFour x ^ 2)) ∂volume
      = (8 * catalan / Real.pi ^ 2) * (Real.pi / 4) := by
    rw [← hW]
    exact setIntegral_congr measurableSet_Ioi (fun x hx => (hpt x hx).symm)
  -- step 5: assemble the difference integral
  have hI1 := kernel1000_integrable_full
  have hI2 := kernel1110_integrable_full
  have hsub : ∫ x in Ioi (0 : ℝ), x * (gauss1000 x - 1) ∂volume
      - ∫ x in Ioi (0 : ℝ), x * (gauss1110 x - 1) ∂volume
      = ∫ x in Ioi (0 : ℝ), x * (gauss1000 x - gauss1110 x) ∂volume := by
    rw [← integral_sub hI1 hI2]
    exact setIntegral_congr measurableSet_Ioi (fun x hx => by ring)
  have hval : ∫ x in Ioi (0 : ℝ), x * (gauss1000 x - gauss1110 x) ∂volume
      = (8 * catalan / Real.pi ^ 2) * (Real.pi / 4) := by
    rw [← hW']
    exact setIntegral_congr measurableSet_Ioi
      (fun x hx => by rw [gauss1000_sub_gauss1110_eq x])
  -- step 6: assemble ZAdic1000 - ZAdic1110
  have hZ1 : ZAdic1000 = Real.pi ^ 2
      * ∫ x in Ioi (0 : ℝ), x * (gauss1000 x - 1) ∂volume := rfl
  have hZ2 : ZAdic1110 = Real.pi ^ 2
      * ∫ x in Ioi (0 : ℝ), x * (gauss1110 x - 1) ∂volume := rfl
  rw [hZ1, hZ2, ← mul_sub, hsub, hval]
  field_simp
  ring

/-- The cascade cash-out, conditional on both named W1/W2-B
hypotheses (the sum stone of R241 composed with the difference stone):
`ZAdic1000 = pi * catalan - (pi^2 / 24) * log 2`. -/
theorem zadic1000_eq_of_hyps (h1 : LambJacobiHyp) (h2 : DiffLambertHyp) :
    ZAdic1000 = Real.pi * catalan - (Real.pi ^ 2 / 24) * Real.log 2 := by
  have hA := zadic1000_add_ZAdic1110_eq_of_lambJacobiHyp h1
  have hS := zadic1000_sub_ZAdic1110_eq_of_diffLambertHyp h2
  linarith

/-- The cascade cash-out, conditional on both named W1/W2-B
hypotheses: `ZAdic1110 = -pi * catalan - (pi^2 / 24) * log 2`. -/
theorem zadic1110_eq_of_hyps (h1 : LambJacobiHyp) (h2 : DiffLambertHyp) :
    ZAdic1110 = -Real.pi * catalan - (Real.pi ^ 2 / 24) * Real.log 2 := by
  have hA := zadic1000_add_ZAdic1110_eq_of_lambJacobiHyp h1
  have hS := zadic1000_sub_ZAdic1110_eq_of_diffLambertHyp h2
  linarith

end YangMills.DualBook
