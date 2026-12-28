import Mathlib

/-!
# R422 — THE TWO-LOOP CORRECTION TAIL (Wall 3, the second stone;
237th module)

  Baseline: 9c78dd1 (R421 RunningCoupling green, 236/236, 0 warnings,
  8/8 notary clean on standard axioms only). Target: 237/237.

  1. LADDER SPINE (§0): `r422_beta` (self-contained R421 spine).
  2. MARGIN RENEWAL (§1): `r422_margin_pos`, `r422_renewal_ledger`.
  3. S3 SIGNER (§2): `r422_cubic_face`, `r422_step_signed`.
  4. TWO-LOOP TAIL CERTIFICATE (§3): `r422_uv_prefix`.
  5. CERTIFIED SU(2) WINDOW INSTANCE (§4): `r422_su2_window`.
-/

namespace TwoLoopCorrection

/-! ## §0 The ladder (self-contained, the R421 spine) -/

noncomputable def r422_beta (beta0 b : ℝ) : ℕ → ℝ
  | 0 => beta0
  | (k + 1) => r422_beta beta0 b k + b

private theorem r422_beta_closed (beta0 b : ℝ) (k : ℕ) :
    r422_beta beta0 b k = beta0 + b * k := by
  induction k with
  | zero => simp [r422_beta]
  | succ k ih =>
      have h1 : r422_beta beta0 b (k + 1) = r422_beta beta0 b k + b := rfl
      rw [h1, ih]
      push_cast
      ring

private theorem r422_beta_pos (beta0 b : ℝ) (h0 : 0 < beta0) (hb : 0 < b) (k : ℕ) :
    0 < r422_beta beta0 b k := by
  rw [r422_beta_closed beta0 b k]
  exact add_pos_of_pos_of_nonneg h0 (mul_nonneg hb.le (Nat.cast_nonneg k))

private theorem r422_cube_mono {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    u ^ 3 ≤ v ^ 3 := by
  have hid : v ^ 3 - u ^ 3 = (v - u) * (v ^ 2 + u * v + u ^ 2) := by ring
  have hv : (0 : ℝ) ≤ v := by linarith
  have hsum : (0 : ℝ) ≤ v ^ 2 + u * v + u ^ 2 := by
    nlinarith [sq_nonneg v, sq_nonneg u, mul_nonneg hu hv]
  have hnn : (0 : ℝ) ≤ (v - u) * (v ^ 2 + u * v + u ^ 2) :=
    mul_nonneg (by linarith) hsum
  linarith

private theorem r422_sum_shift (f : ℕ → ℝ) (N : ℕ) :
    ∑ m ∈ Finset.range (N + 1), f m
        = f 0 + ∑ j ∈ Finset.range N, f (j + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      ring

/-! ## §1 The margin (the renewal object) -/

theorem r422_margin_pos (k : ℕ) (hk : 0 < k) :
    0 < (1 : ℝ) / (k : ℝ) ^ 2 - 1 / ((k : ℝ) + 1) ^ 2 := by
  have hx : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hy : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hcalc : (1 : ℝ) / (k : ℝ) ^ 2 - 1 / ((k : ℝ) + 1) ^ 2
      = (2 * (k : ℝ) + 1) / ((k : ℝ) ^ 2 * ((k : ℝ) + 1) ^ 2) := by
    field_simp
    ring
  rw [hcalc]
  positivity

theorem r422_renewal_ledger (N : ℕ) :
    ∑ j ∈ Finset.range N, (1 / ((j : ℝ) + 1) ^ 2 - 1 / ((j : ℝ) + 2) ^ 2)
      = 1 - 1 / ((N : ℝ) + 1) ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

/-! ## §2 The signer (the S3 law) -/

theorem r422_cubic_face (beta0 b : ℝ) (h0 : 0 < beta0) (hb : 0 < b) (k : ℕ)
    (hk : 0 < k) :
    (1 : ℝ) / (r422_beta beta0 b k) ^ 3 ≤ 1 / (b * (k : ℝ)) ^ 3 := by
  have hbx : 0 < b * (k : ℝ) := mul_pos hb (by exact_mod_cast hk)
  have hle : b * (k : ℝ) ≤ r422_beta beta0 b k := by
    rw [r422_beta_closed beta0 b k]
    linarith
  have hcube : (b * (k : ℝ)) ^ 3 ≤ (r422_beta beta0 b k) ^ 3 :=
    r422_cube_mono hbx.le hle
  have hbxq : 0 < (b * (k : ℝ)) ^ 3 := pow_pos hbx 3
  exact one_div_le_one_div_of_le hbxq hcube

theorem r422_step_signed (beta0 b : ℝ) (h0 : 0 < beta0) (hb : 0 < b) (k : ℕ)
    (hk : 0 < k) :
    (1 : ℝ) / (r422_beta beta0 b k) ^ 3
      ≤ (4 / (3 * b ^ 3)) * (1 / (k : ℝ) ^ 2 - 1 / ((k : ℝ) + 1) ^ 2) := by
  have hx : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hy : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h1 : (1 : ℝ) / (r422_beta beta0 b k) ^ 3 ≤ 1 / (b * (k : ℝ)) ^ 3 :=
    r422_cubic_face beta0 b h0 hb k hk
  have hA : (1 : ℝ) / (b * (k : ℝ)) ^ 3 = (1 / b ^ 3) * (1 / (k : ℝ) ^ 3) := by
    field_simp
  have hkey : (1 : ℝ) / (k : ℝ) ^ 3
      ≤ (4 / 3) * (1 / (k : ℝ) ^ 2 - 1 / ((k : ℝ) + 1) ^ 2) := by
    have hdiff : (4 / 3 : ℝ) * (1 / (k : ℝ) ^ 2 - 1 / ((k : ℝ) + 1) ^ 2)
        = 1 / (k : ℝ) ^ 3
            + ((5 * (k : ℝ) + 3) * ((k : ℝ) - 1))
              / (3 * (k : ℝ) ^ 3 * ((k : ℝ) + 1) ^ 2) := by
      field_simp
      ring
    have hnum : (0 : ℝ) ≤ (5 * (k : ℝ) + 3) * ((k : ℝ) - 1) :=
      mul_nonneg (by linarith) (by linarith)
    have hden : (0 : ℝ) < 3 * (k : ℝ) ^ 3 * ((k : ℝ) + 1) ^ 2 := by positivity
    have hfrac : (0 : ℝ) ≤ ((5 * (k : ℝ) + 3) * ((k : ℝ) - 1))
        / (3 * (k : ℝ) ^ 3 * ((k : ℝ) + 1) ^ 2) :=
      div_nonneg hnum hden.le
    rw [hdiff]
    linarith [hfrac]
  have hbn3 : (0 : ℝ) ≤ 1 / b ^ 3 := by positivity
  have hkey' : (1 / b ^ 3) * (1 / (k : ℝ) ^ 3)
      ≤ (1 / b ^ 3) * ((4 / 3) * (1 / (k : ℝ) ^ 2 - 1 / ((k : ℝ) + 1) ^ 2)) :=
    mul_le_mul_of_nonneg_left hkey hbn3
  have hiden : (1 / b ^ 3) * ((4 / 3) * (1 / (k : ℝ) ^ 2 - 1 / ((k : ℝ) + 1) ^ 2))
      = (4 / (3 * b ^ 3)) * (1 / (k : ℝ) ^ 2 - 1 / ((k : ℝ) + 1) ^ 2) := by
    ring
  linarith [h1, hA, hkey', hiden]

/-! ## §3 The two-loop book (the tail certificate) -/

theorem r422_uv_prefix (beta0 b c : ℝ) (h0 : 0 < beta0) (hb : 0 < b)
    (hc : 0 ≤ c) (N : ℕ) :
    ∑ m ∈ Finset.range (N + 1), c / (r422_beta beta0 b m) ^ 3
      ≤ c / beta0 ^ 3 + c * (4 / (3 * b ^ 3)) := by
  have hb0 : r422_beta beta0 b 0 = beta0 := rfl
  have hshift := r422_sum_shift (fun m => c / (r422_beta beta0 b m) ^ 3) N
  rw [hshift, hb0]
  have hstep : ∀ j ∈ Finset.range N, c / (r422_beta beta0 b (j + 1)) ^ 3
      ≤ c * (4 / (3 * b ^ 3))
          * (1 / ((j : ℝ) + 1) ^ 2 - 1 / ((j : ℝ) + 2) ^ 2) := by
    intro j _
    have hs := r422_step_signed beta0 b h0 hb (j + 1) (Nat.succ_pos j)
    push_cast at hs
    have h2 : (j : ℝ) + 1 + 1 = (j : ℝ) + 2 := by ring
    rw [h2] at hs
    have hscaled := mul_le_mul_of_nonneg_left hs hc
    rw [div_eq_mul_one_div]
    linarith [hscaled]
  have hsum := Finset.sum_le_sum hstep
  have hconst : ∑ j ∈ Finset.range N, c * (4 / (3 * b ^ 3))
        * (1 / ((j : ℝ) + 1) ^ 2 - 1 / ((j : ℝ) + 2) ^ 2)
      = c * (4 / (3 * b ^ 3)) * ∑ j ∈ Finset.range N,
          (1 / ((j : ℝ) + 1) ^ 2 - 1 / ((j : ℝ) + 2) ^ 2) := by
    rw [Finset.mul_sum]
  rw [r422_renewal_ledger N] at hconst
  have hterm : (0 : ℝ) ≤ c * (4 / (3 * b ^ 3)) * (1 / ((N : ℝ) + 1) ^ 2) := by positivity
  have hpinch : c * (4 / (3 * b ^ 3)) * (1 - 1 / ((N : ℝ) + 1) ^ 2)
      ≤ c * (4 / (3 * b ^ 3)) := by
    linarith
  linarith [hsum, hconst, hpinch]

/-! ## §4 The certified window instance -/

theorem r422_su2_window (N : ℕ) :
    ∑ m ∈ Finset.range (N + 1),
        (1 : ℝ) / (r422_beta 6 (11 / (3 * Real.pi ^ 2)) m) ^ 3
      ≤ 1 / (6 : ℝ) ^ 3 + 4 / (3 * (11 / (3 * Real.pi ^ 2)) ^ 3) := by
  have h := r422_uv_prefix 6 (11 / (3 * Real.pi ^ 2)) 1
    (by norm_num) (by positivity) (by norm_num) N
  rw [one_mul] at h
  exact h

end TwoLoopCorrection
