/-
R247 — THE M-STONES: the modular skeleton of Jacobi's four-square count.

W2-A's pointwise identity rides Γ₀(4): `A τ := jacobiTheta (2 * τ) ^ 4` and
`C τ := 4 * E2 (4τ) − E2 τ` are both weight-2 modular forms on Γ₀(4) —
each satisfies the T-law and the γ = ST⁴S⁻¹-law
`f (γ τ) = (1 − 4τ) ^ 2 f (τ)`. This module banks the theta-side
transform laws (M1): the branch helper that tames the cpow monster, the
S-law in pure division form, the ST²S⁻¹-law for `jacobiTheta ^ 4`, and
`A`'s two Γ₀(4) generator laws in pure ℂ form.

R247 window, banked under the 300s-chunk law (vault at first write).
Wave 1 fixes: exp_natCast_mul (the vintage's exp_nat_mul is deprecated
and REVERSED: `exp (n * x) = exp x ^ n`), the one_div exponent-trap
(explicit `one_div _` haves, never bare `rw [one_div]` — the pattern
`1 / ?a` matches the exponent `(1/2 : ℂ)` FIRST), field_simp residues
closed by `← neg_inv` + `congr 1` + `ring`, single `← mul_assoc`, and
hw0 rebuilt without linear_combination's division-residue (mul-first,
then im-algebra + norm_num + linarith).
-/

import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Complex.Log

namespace YangMills.DualBook.ThetaGammaFour

open Complex

/-! ### M1a — the branch helper

The S-law carries the factor `(-I * τ) ^ (1 / 2 : ℂ)`; the weight-2 law
needs its fourth power. No branch analysis is required anywhere outside
Mathlib's own functional equation: `(w ^ (1/2)) ^ 4 = w ^ 2` for every
nonzero `w`, by pure `exp` algebra on the definition of `cpow`. -/

theorem cpow_half_pow_four {w : ℂ} (hw : w ≠ 0) :
    (w ^ (1 / 2 : ℂ)) ^ 4 = w ^ 2 := by
  -- the exponent `4` after `← exp_natCast_mul` is the nat-cast `↑4`, not the
  -- OfNat numeral; the helper must live in the same vocabulary (CAST-LITERAL
  -- ATOM LAW), and `exp_natCast_mul` fires again only on `↑2 * log w`.
  have h42 : ((4 : ℕ) : ℂ) * (log w * (1 / 2 : ℂ)) = ((2 : ℕ) : ℂ) * log w := by
    push_cast
    ring
  rw [cpow_def_of_ne_zero hw, ← exp_natCast_mul, h42, exp_natCast_mul, exp_log hw]

/-! ### M1a' — the S-law in pure division form

`jacobiTheta (-1 / τ) = (-I * τ) ^ (1/2) * jacobiTheta τ` for every
`τ ≠ 0`, straight from the two-variable functional equation at
`z = 0`; the equation is unconditional (both sides read `0` off the
upper half plane through the `tsum` convention), so no order bookkeeping
is needed at the application sites. -/

theorem jacobiTheta_neg_inv {τ : ℂ} (hτ : τ ≠ 0) :
    jacobiTheta (-1 / τ) = (-I * τ) ^ (1 / 2 : ℂ) * jacobiTheta τ := by
  have h1 : (-I * τ) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff, not_and_or]
    exact Or.inl (mul_ne_zero (neg_ne_zero.2 I_ne_zero) hτ)
  have hfe := jacobiTheta₂_functional_equation (0 : ℂ) τ
  simp only [zero_div, zero_pow two_ne_zero, mul_zero, exp_zero, mul_one] at hfe
  rw [← jacobiTheta_eq_jacobiTheta₂] at hfe
  -- hfe : jacobiTheta τ = 1 / (-I * τ) ^ (1 / 2 : ℂ) * jacobiTheta₂ 0 (-1 / τ)
  have hinv : (1 : ℂ) / (-I * τ) ^ (1 / 2 : ℂ)
      = ((-I * τ) ^ (1 / 2 : ℂ))⁻¹ := one_div _
  rw [hfe, ← mul_assoc, hinv, mul_inv_cancel₀ h1, one_mul,
    jacobiTheta_eq_jacobiTheta₂]

/-! ### M1b — the ST²S⁻¹-law for `jacobiTheta ^ 4`

The matrix `[[1, 0], [-2, 1]]` acts by `τ ↦ τ / (1 - 2τ)`; through
`S`, the `T²`-periodicity of `jacobiTheta`, and `S` again, the fourth
power of the theta constant picks up exactly the weight-2 factor.
Stated with raw side conditions: the algebra is unconditional. -/

theorem jacobiTheta_st2s {u : ℂ} (hu0 : u ≠ 0) (hw0 : 2 - 1 / u ≠ 0) :
    jacobiTheta (u / (1 - 2 * u)) ^ 4
      = (1 - 2 * u) ^ 2 * jacobiTheta u ^ 4 := by
  -- `1 - 2 * u ≠ 0` is forced: were it zero, `u = 1/2` and `hw0` dies.
  have hd1 : 1 - 2 * u ≠ 0 := by
    intro h
    apply hw0
    have hu2 : u = 1 / 2 := by linear_combination (-1 / 2 : ℂ) * h
    rw [hu2]
    norm_num
  -- all three nonzero facts present, so `field_simp` clears `u` everywhere;
  -- the residue shape (division- vs inverse-form) is nondeterministic across
  -- runs, so force the inverse form with `simp only [one_div]` (a no-op when
  -- already there) before the `← neg_inv` collapse. Both observed shapes end
  -- `(1 - u*2)⁻¹ = (-(u*2 - 1))⁻¹`, closed by `congr 1` + `ring`.
  have hconv : u / (1 - 2 * u) = -1 / (2 - 1 / u) := by
    field_simp [hu0, hd1, hw0]
    simp only [one_div]
    rw [neg_inv]
    congr 1
    ring
  have h1 := jacobiTheta_neg_inv hw0
  have h2 : jacobiTheta (2 - 1 / u) = jacobiTheta (-1 / u) := by
    rw [show 2 - 1 / u = 2 + (-1 / u) from by ring, jacobiTheta_two_add]
  have h3 := jacobiTheta_neg_inv hu0
  rw [hconv, h1, h2, h3, mul_pow, mul_pow]
  have e1 := cpow_half_pow_four (mul_ne_zero (neg_ne_zero.2 I_ne_zero) hw0)
  have e2 := cpow_half_pow_four (mul_ne_zero (neg_ne_zero.2 I_ne_zero) hu0)
  rw [e1, e2, ← mul_assoc]
  -- `(2 - 1/u) * u = 2u - 1` clears the only denominator; everything after
  -- is pure polynomial algebra through `mul_pow`, `mul_mul_mul_comm`,
  -- `neg_mul_neg` and `I_mul_I` (the vintage has no `sq_*` lemmas).
  have hu1 : (2 - 1 / u) * u = 2 * u - 1 := by
    field_simp [hu0]
  have hscalar : (-I * (2 - 1 / u)) ^ 2 * (-I * u) ^ 2 = (1 - 2 * u) ^ 2 := by
    rw [← mul_pow, mul_mul_mul_comm, neg_mul_neg, Complex.I_mul_I, hu1]
    ring
  rw [hscalar]

/-! ### M1c — `A τ := jacobiTheta (2 * τ) ^ 4`'s two Γ₀(4) generator laws

`Γ₀(4) = ⟨T, ST⁴S⁻¹⟩`; `A` is a weight-2 modular form on it. -/

theorem jacobiTheta_four_T (τ : ℂ) :
    jacobiTheta (2 * (τ + 1)) ^ 4 = jacobiTheta (2 * τ) ^ 4 := by
  have h : 2 * (τ + 1) = 2 + 2 * τ := by ring
  rw [h, jacobiTheta_two_add]

theorem jacobiTheta_four_gamma {τ : ℂ} (hτ : 0 < im τ) :
    jacobiTheta (2 * (τ / (1 - 4 * τ))) ^ 4
      = (1 - 4 * τ) ^ 2 * jacobiTheta (2 * τ) ^ 4 := by
  have hτ0 : τ ≠ 0 := by
    intro h
    rw [h, Complex.zero_im] at hτ
    exact lt_irrefl 0 hτ
  have hu0 : (2 : ℂ) * τ ≠ 0 := mul_ne_zero two_ne_zero hτ0
  have hw0 : 2 - 1 / (2 * τ) ≠ 0 := by
    intro h
    have hinv : 1 / (2 * τ) = ((2 : ℂ) * τ)⁻¹ := one_div _
    rw [hinv] at h
    have h5 : (2 : ℂ) * τ * (2 - ((2 : ℂ) * τ)⁻¹) = 0 := by rw [h, mul_zero]
    rw [mul_sub, mul_inv_cancel₀ hu0] at h5
    have h6 : (4 : ℂ) * τ - 1 = 0 := by linear_combination h5
    have h7 : im ((4 : ℂ) * τ - 1) = 0 := by rw [h6, Complex.zero_im]
    rw [Complex.sub_im, Complex.mul_im, Complex.one_im] at h7
    norm_num at h7
    linarith
  have hconv : 2 * (τ / (1 - 4 * τ)) = (2 * τ) / (1 - 2 * (2 * τ)) := by ring
  rw [hconv, jacobiTheta_st2s hu0 hw0]
  congr 1
  ring

end YangMills.DualBook.ThetaGammaFour
