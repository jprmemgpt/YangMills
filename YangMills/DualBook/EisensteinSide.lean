/-
R247 — THE M-STONES, PART TWO: the Eisenstein side of Jacobi's four-square count.

W2-A's pointwise identity rides Γ₀(4): `A τ := jacobiTheta (2 * τ) ^ 4` and
`C τ := 4 * E2 (4τ) − E2 τ` are both weight-2 modular forms on Γ₀(4) — each
satisfies the T-law and the γ = [[1, 0], [−4, 1]]-law
`f (γ • τ) = (1 − 4τ) ^ 2 * f τ`. M1 (ThetaGammaFour.lean) banked the
theta-side transform laws; this module banks the Eisenstein side from
Mathlib's quasimodular pair alone:

* `e2_slash_denom` — the master identity
  `E2 (γ • τ) = denom γ τ ^ 2 * (E2 τ − κ • D2 γ τ)`, straight from
  `E2_slash_action`;
* `eisensteinC_T` — C's T-law `C (τ + 1) = C τ`;
* `eisensteinC_gamma4` — C's γ-law `C (τ / (1 − 4τ)) = (1 − 4τ) ^ 2 * C τ`:
  the D2 corrections cancel exactly because `4 • (γ₄ • τ) = γ₁ • (fourZ τ)`
  — both denominators are `1 − 4τ`;
* `eisensteinC_fricke4` — the W₄/Fricke stone
  `C (−1 / (4τ)) = −4τ ^ 2 * C τ`, the down payment on M3's Sturm-shaped close.

R247 window, banked under the 300s-chunk law (vault at first write).
-/

import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Transform

namespace YangMills.DualBook.EisensteinSide

open EisensteinSeries ModularForm UpperHalfPlane ModularGroup
open scoped MatrixGroups

/-! ### The scale-by-four helper and the two matrices -/

/-- The point of ℍ lying over `4 * τ`. -/
def fourZ (τ : ℍ) : ℍ := ⟨4 * (τ : ℂ), by
  rw [Complex.mul_im]
  norm_num
  linarith [τ.im_pos]⟩

@[simp]
theorem fourZ_coe (τ : ℍ) : ((fourZ τ : ℍ) : ℂ) = 4 * (τ : ℂ) := rfl

/-- `γ₄ = [[1, 0], [−4, 1]]`, the Γ₀(4)-generator acting by `τ ↦ τ / (1 − 4τ)`. -/
def gamma4 : SL(2, ℤ) := ⟨!![1, 0; -4, 1], by simp [Matrix.det_fin_two]⟩

/-- `γ₁ = [[1, 0], [−1, 1]]`, the level-four mirror acting by `w ↦ w / (1 − w)`. -/
def gamma1 : SL(2, ℤ) := ⟨!![1, 0; -1, 1], by simp [Matrix.det_fin_two]⟩

theorem gamma4_00 : (gamma4 0 0 : ℤ) = 1 := rfl
theorem gamma4_01 : (gamma4 0 1 : ℤ) = 0 := rfl
theorem gamma4_10 : (gamma4 1 0 : ℤ) = -4 := rfl
theorem gamma4_11 : (gamma4 1 1 : ℤ) = 1 := rfl
theorem gamma1_00 : (gamma1 0 0 : ℤ) = 1 := rfl
theorem gamma1_01 : (gamma1 0 1 : ℤ) = 0 := rfl
theorem gamma1_10 : (gamma1 1 0 : ℤ) = -1 := rfl
theorem gamma1_11 : (gamma1 1 1 : ℤ) = 1 := rfl

/-! ### The master slash identity -/

/-- Mathlib's weight-2 slash identity in pure denominator form: evaluating
`E2` at a moved point `γ • τ` costs `denom γ τ ^ 2` times the old value,
minus the quasimodular correction `κ • D2 γ τ`. -/
theorem e2_slash_denom (γ : SL(2, ℤ)) (τ : ℍ) :
    E2 (γ • τ) = denom γ τ ^ 2 * (E2 τ - (1 / (2 * riemannZeta 2)) * D2 γ τ) := by
  have hd : denom γ τ ≠ 0 := denom_ne_zero γ τ
  have h := SL_slash_apply (k := 2) E2 γ τ
  rw [E2_slash_action γ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h
  rw [h, show -(2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, zpow_neg]
  have hd2 : denom γ τ ^ 2 ≠ 0 := pow_ne_zero 2 hd
  field_simp
  rfl

/-! ### The point moves, in coe form -/

theorem coe_smul_T (τ : ℍ) : ((T • τ : ℍ) : ℂ) = (τ : ℂ) + 1 := by
  rw [modular_T_smul, coe_vadd]
  push_cast
  ring

theorem coe_smul_S (z : ℍ) : ((S • z : ℍ) : ℂ) = (-1 : ℂ) / (z : ℂ) := by
  rw [modular_S_smul, coe_mk, inv_neg, neg_div, one_div]

theorem coe_smul_gamma4 (τ : ℍ) :
    ((gamma4 • τ : ℍ) : ℂ) = (τ : ℂ) / (1 - 4 * (τ : ℂ)) := by
  rw [coe_specialLinearGroup_apply, gamma4_00, gamma4_01, gamma4_10, gamma4_11]
  simp
  congr 1
  ring

theorem coe_smul_gamma1 (τ : ℍ) :
    ((gamma1 • τ : ℍ) : ℂ) = (τ : ℂ) / (1 - (τ : ℂ)) := by
  rw [coe_specialLinearGroup_apply, gamma1_00, gamma1_01, gamma1_10, gamma1_11]
  simp
  congr 1
  ring

/-! ### The three point equalities -/

theorem fourZ_T (τ : ℍ) : fourZ (T • τ) = (T ^ (4 : ℕ)) • fourZ τ := by
  refine coe_inj.mp ?_
  rw [fourZ_coe, coe_smul_T]
  rw [show (T ^ (4 : ℕ)) = T ^ ((4 : ℕ) : ℤ) from (zpow_natCast T 4).symm,
    modular_T_zpow_smul, coe_vadd, fourZ_coe]
  push_cast
  ring

theorem fourZ_gamma4 (τ : ℍ) : fourZ (gamma4 • τ) = gamma1 • fourZ τ := by
  have hden : denom gamma4 τ = 1 - 4 * (τ : ℂ) := by
    rw [ModularGroup.denom_apply, gamma4_10, gamma4_11]
    norm_num
    ring
  have h41 : (1 : ℂ) - 4 * (τ : ℂ) ≠ 0 := by
    have h := denom_ne_zero gamma4 τ
    rwa [hden] at h
  refine coe_inj.mp ?_
  rw [fourZ_coe, coe_smul_gamma4, coe_smul_gamma1, fourZ_coe]
  field_simp

theorem fourZ_S (τ : ℍ) : fourZ (S • fourZ τ) = S • τ := by
  have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero
  refine coe_inj.mp ?_
  rw [fourZ_coe, coe_smul_S, fourZ_coe, coe_smul_S]
  field_simp

/-! ### The T-law -/

/-- E2 is invariant under every power of T. -/
theorem e2_T_pow (n : ℕ) (w : ℍ) : E2 ((T ^ n) • w) = E2 w := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_smul, E2_T_smul, ih]

/-- The T-law of `C τ = 4 * E2 (4τ) − E2 τ`: `C (τ + 1) = C τ`. -/
theorem eisensteinC_T (τ : ℍ) :
    4 * E2 (fourZ (T • τ)) - E2 (T • τ) = 4 * E2 (fourZ τ) - E2 τ := by
  rw [E2_T_smul, fourZ_T, e2_T_pow]

/-! ### The γ-law -/

/-- The γ-law of `C τ = 4 * E2 (4τ) − E2 τ` for `γ₄ = [[1, 0], [−4, 1]]`:
`C (τ / (1 − 4τ)) = (1 − 4τ) ^ 2 * C τ`. -/
theorem eisensteinC_gamma4 (τ : ℍ) :
    4 * E2 (fourZ (gamma4 • τ)) - E2 (gamma4 • τ)
      = (1 - 4 * (τ : ℂ)) ^ 2 * (4 * E2 (fourZ τ) - E2 τ) := by
  have hden4 : denom gamma4 τ = 1 - 4 * (τ : ℂ) := by
    rw [ModularGroup.denom_apply, gamma4_10, gamma4_11]
    norm_num
    ring
  have hden1 : denom gamma1 (fourZ τ) = 1 - 4 * (τ : ℂ) := by
    rw [ModularGroup.denom_apply, gamma1_10, gamma1_11, fourZ_coe]
    norm_num
    ring
  have h41 : (1 : ℂ) - 4 * (τ : ℂ) ≠ 0 := by
    have h := denom_ne_zero gamma4 τ
    rwa [hden4] at h
  have hγ4 := e2_slash_denom gamma4 τ
  have hγ1 := e2_slash_denom gamma1 (fourZ τ)
  rw [fourZ_gamma4, hγ1, hγ4, hden4, hden1]
  simp only [D2]
  rw [hden4, hden1, gamma4_10, gamma1_10]
  norm_num
  field_simp
  ring

/-! ### The W₄/Fricke stone -/

/-- The W₄-law of `C τ = 4 * E2 (4τ) − E2 τ`: the Fricke involution at
level four, `C (−1 / (4τ)) = −4τ ^ 2 * C τ`. -/
theorem eisensteinC_fricke4 (τ : ℍ) :
    4 * E2 (fourZ (S • fourZ τ)) - E2 (S • fourZ τ)
      = -4 * (τ : ℂ) ^ 2 * (4 * E2 (fourZ τ) - E2 τ) := by
  have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero
  have h4τ : (4 : ℂ) * (τ : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hτ
  have hdS1 : denom S τ = (τ : ℂ) := ModularGroup.denom_S τ
  have hdS4 : denom S (fourZ τ) = 4 * (τ : ℂ) := by
    rw [ModularGroup.denom_apply, fourZ_coe]
    norm_num
  have hS1 := e2_slash_denom S (fourZ τ)
  have hS2 := e2_slash_denom S τ
  rw [fourZ_S, hS2, hS1, hdS1, hdS4, D2_S, D2_S, fourZ_coe]
  field_simp
  ring
end YangMills.DualBook.EisensteinSide
