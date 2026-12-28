import Mathlib

/-!
# R421 — THE RUNNING-COUPLING ARC (Wall 3 opener, the eighty-ninth
infinite-volume stone; 236th module)

  Baseline: e726819 (R420 AssumptionDiff green, 235/235, 0 warnings,
  5/5 notary on NO axioms at all). Target: 236/236.

  1. LADDER SPINE (§0): `r421_beta`, `r421_beta_closed`, `r421_beta_pos`,
     `r421_beta_mono`.
  2. COUPLING FACE (§1): `r421_g_decr`, `r421_g_uv`, `r421_rate_bound`.
  3. WALL 3 ENTRY CERTIFICATE (§2): `r421_uv_prefix`.
  4. CERTIFIED SU(2) WINDOW INSTANCE (§3): `r421_su2_window`.
-/

namespace RunningCoupling

/-! ## §0 The ladder -/

noncomputable def r421_beta (beta0 b : ℝ) : ℕ → ℝ
  | 0 => beta0
  | (k + 1) => r421_beta beta0 b k + b

theorem r421_beta_closed (beta0 b : ℝ) (k : ℕ) :
    r421_beta beta0 b k = beta0 + b * k := by
  induction k with
  | zero => simp [r421_beta]
  | succ k ih =>
      have h1 : r421_beta beta0 b (k + 1) = r421_beta beta0 b k + b := rfl
      rw [h1, ih]
      push_cast
      ring

theorem r421_beta_pos (beta0 b : ℝ) (h0 : 0 < beta0) (hb : 0 < b) (k : ℕ) :
    0 < r421_beta beta0 b k := by
  rw [r421_beta_closed beta0 b k]
  exact add_pos_of_pos_of_nonneg h0 (mul_nonneg hb.le (Nat.cast_nonneg k))

theorem r421_beta_mono (beta0 b : ℝ) (hb : 0 < b) (k : ℕ) :
    r421_beta beta0 b k < r421_beta beta0 b (k + 1) := by
  have h1 : r421_beta beta0 b (k + 1) = r421_beta beta0 b k + b := rfl
  rw [h1]
  linarith

/-! ## §1 The coupling face -/

theorem r421_g_decr (beta0 b : ℝ) (h0 : 0 < beta0) (hb : 0 < b) (k : ℕ) :
    1 / r421_beta beta0 b (k + 1) < 1 / r421_beta beta0 b k := by
  have hp0 := r421_beta_pos beta0 b h0 hb k
  have hlt := r421_beta_mono beta0 b hb k
  exact one_div_lt_one_div_of_lt hp0 hlt

theorem r421_g_uv (beta0 b : ℝ) (h0 : 0 < beta0) (hb : 0 < b) (k : ℕ)
    (hk : 0 < k) :
    1 / r421_beta beta0 b k ≤ 1 / (b * k) := by
  have hbk : 0 < b * (k : ℝ) := mul_pos hb (by exact_mod_cast hk)
  have hle : b * (k : ℝ) ≤ r421_beta beta0 b k := by
    rw [r421_beta_closed beta0 b k]
    linarith
  exact one_div_le_one_div_of_le hbk hle

theorem r421_rate_bound (beta0 b : ℝ) (h0 : 0 < beta0) (hb : 0 < b) (k : ℕ)
    (hk : 0 < k) :
    (k : ℝ) / r421_beta beta0 b k ≤ 1 / b := by
  have hkpos : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  have hbn : b ≠ 0 := ne_of_gt hb
  have hguv := r421_g_uv beta0 b h0 hb k hk
  have hmul := mul_le_mul_of_nonneg_left hguv hkpos
  have hcancel : (k : ℝ) * (1 / (b * (k : ℝ))) = 1 / b := by
    field_simp
  rw [div_eq_mul_one_div]
  linarith [hmul, hcancel]

/-! ## §2 The UV book (Wall 3's entry certificate) -/

private theorem r421_sq_mono {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    u ^ 2 ≤ v ^ 2 := by
  have hid : v ^ 2 - u ^ 2 = (v - u) * (v + u) := by ring
  have hnn : (0 : ℝ) ≤ (v - u) * (v + u) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

private theorem r421_sum_shift (f : ℕ → ℝ) (N : ℕ) :
    ∑ m ∈ Finset.range (N + 1), f m
        = f 0 + ∑ j ∈ Finset.range N, f (j + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      ring

private theorem r421_telescope (N : ℕ) :
    ∑ j ∈ Finset.range N, (1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2))
      = 1 - 1 / ((N : ℝ) + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

private theorem r421_term_uv (beta0 b : ℝ) (h0 : 0 < beta0) (hb : 0 < b)
    (j : ℕ) :
    (1 : ℝ) / (r421_beta beta0 b (j + 1)) ^ 2
      ≤ (2 / b ^ 2) * (1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2)) := by
  have hx : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hy : (0 : ℝ) < (j : ℝ) + 2 := by positivity
  have hbx : 0 < b * ((j : ℝ) + 1) := mul_pos hb hx
  have hle : b * ((j : ℝ) + 1) ≤ r421_beta beta0 b (j + 1) := by
    rw [r421_beta_closed beta0 b (j + 1)]
    push_cast
    linarith
  have hsq : (b * ((j : ℝ) + 1)) ^ 2 ≤ (r421_beta beta0 b (j + 1)) ^ 2 :=
    r421_sq_mono hbx.le hle
  have hbxq : 0 < (b * ((j : ℝ) + 1)) ^ 2 := pow_pos hbx 2
  have h1 : (1 : ℝ) / (r421_beta beta0 b (j + 1)) ^ 2
      ≤ 1 / (b * ((j : ℝ) + 1)) ^ 2 :=
    one_div_le_one_div_of_le hbxq hsq
  have hA : (1 : ℝ) / (b * ((j : ℝ) + 1)) ^ 2
      = (1 / b ^ 2) * (1 / ((j : ℝ) + 1) ^ 2) := by
    field_simp
  have hkey : (1 : ℝ) / ((j : ℝ) + 1) ^ 2
      ≤ 2 * (1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2)) := by
    have hdiff : 1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2)
        = 1 / (((j : ℝ) + 1) * ((j : ℝ) + 2)) := by
      field_simp
      ring
    rw [hdiff]
    have hden : 0 < ((j : ℝ) + 1) ^ 2 * (((j : ℝ) + 1) * ((j : ℝ) + 2)) := by positivity
    rw [← sub_nonneg]
    have hrew : 2 * (1 / (((j : ℝ) + 1) * ((j : ℝ) + 2))) - 1 / ((j : ℝ) + 1) ^ 2
        = (j : ℝ) / (((j : ℝ) + 1) ^ 2 * ((j : ℝ) + 2)) := by
      field_simp
      ring
    rw [hrew]
    positivity
  have hbn2 : (0 : ℝ) ≤ 1 / b ^ 2 := by positivity
  have hkey' : (1 / b ^ 2) * (1 / ((j : ℝ) + 1) ^ 2)
      ≤ (1 / b ^ 2) * (2 * (1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2))) :=
    mul_le_mul_of_nonneg_left hkey hbn2
  have hiden : (1 / b ^ 2) * (2 * (1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2)))
      = (2 / b ^ 2) * (1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2)) := by
    ring
  linarith [h1, hA, hkey', hiden]

theorem r421_uv_prefix (beta0 b : ℝ) (h0 : 0 < beta0) (hb : 0 < b) (N : ℕ) :
    ∑ m ∈ Finset.range (N + 1), 1 / (r421_beta beta0 b m) ^ 2
      ≤ 1 / beta0 ^ 2 + 2 / b ^ 2 := by
  have hb0 : r421_beta beta0 b 0 = beta0 := rfl
  have hshift := r421_sum_shift (fun m => 1 / (r421_beta beta0 b m) ^ 2) N
  rw [hshift, hb0]
  have hstep : ∀ j ∈ Finset.range N, (1 : ℝ) / (r421_beta beta0 b (j + 1)) ^ 2
      ≤ (2 / b ^ 2) * (1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2)) :=
    fun j _ => r421_term_uv beta0 b h0 hb j
  have hsum := Finset.sum_le_sum hstep
  have hconst : ∑ j ∈ Finset.range N,
        (2 / b ^ 2) * (1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2))
      = (2 / b ^ 2) * ∑ j ∈ Finset.range N,
          (1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2)) := by
    rw [Finset.mul_sum]
  rw [r421_telescope N] at hconst
  have hterm : (0 : ℝ) ≤ (2 / b ^ 2) * (1 / ((N : ℝ) + 1)) := by positivity
  have hpinch : (2 / b ^ 2) * (1 - 1 / ((N : ℝ) + 1)) ≤ 2 / b ^ 2 := by
    linarith
  linarith [hsum, hconst, hpinch]

/-! ## §3 The certified window instance -/

theorem r421_su2_window (N : ℕ) :
    ∑ m ∈ Finset.range (N + 1),
        1 / (r421_beta 6 (11 / (3 * Real.pi ^ 2)) m) ^ 2
      ≤ 1 / (6 : ℝ) ^ 2 + 2 / (11 / (3 * Real.pi ^ 2)) ^ 2 :=
  r421_uv_prefix 6 (11 / (3 * Real.pi ^ 2)) (by norm_num) (by positivity) N

end RunningCoupling
