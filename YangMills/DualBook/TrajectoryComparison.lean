import Mathlib

/-!
# R423 — THE TRAJECTORY-VS-LADDER COMPARISON (Wall 3, the third stone;
238th module)

  Baseline: bd84396 (R422 TwoLoopCorrection green, 237/237, 0 warnings,
  6/6 notary clean on standard axioms only). Target: 238/238.

  1. TRUE TWO-LOOP TRAJECTORY (§0–§1): `r423_gamma`, self-contained helpers.
  2. FLOOR & CEILING (§2): `r423_traj_floor`, `r423_traj_pos`, `r423_traj_le_ladder`.
  3. RENEWED-TOLL S3 SIGNER (§3): `r423_traj_face`, `r423_step_signed`.
  4. TRAJECTORY DOMINATION CERTIFICATE (§4): `r423_traj_prefix`.
  5. CERTIFIED SU(2) WINDOW INSTANCE (§5): `r423_su2_window`.
-/

namespace TrajectoryComparison

/-! ## §0 The true trajectory (self-contained, the running object) -/

noncomputable def r423_gamma (beta0 b c : ℝ) : ℕ → ℝ
  | 0 => beta0
  | (k + 1) => r423_gamma beta0 b c k + b - c / (r423_gamma beta0 b c k)

private theorem r423_cube_mono {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    u ^ 3 ≤ v ^ 3 := by
  have hid : v ^ 3 - u ^ 3 = (v - u) * (v ^ 2 + u * v + u ^ 2) := by ring
  have hv : (0 : ℝ) ≤ v := by linarith
  have hsum : (0 : ℝ) ≤ v ^ 2 + u * v + u ^ 2 := by
    nlinarith [sq_nonneg v, sq_nonneg u, mul_nonneg hu hv]
  have hnn : (0 : ℝ) ≤ (v - u) * (v ^ 2 + u * v + u ^ 2) :=
    mul_nonneg (by linarith) hsum
  linarith

private theorem r423_sum_shift (f : ℕ → ℝ) (N : ℕ) :
    ∑ m ∈ Finset.range (N + 1), f m
        = f 0 + ∑ j ∈ Finset.range N, f (j + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      ring

/-! ## §1 The margin pool (the renewal object, self-contained) -/

private theorem r423_renewal_ledger (N : ℕ) :
    ∑ j ∈ Finset.range N, (1 / ((j : ℝ) + 1) ^ 2 - 1 / ((j : ℝ) + 2) ^ 2)
      = 1 - 1 / ((N : ℝ) + 1) ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

/-! ## §2 The comparison (the floor and the ceiling) -/

theorem r423_traj_floor (beta0 b c : ℝ) (h0 : 0 < beta0) (hc : 0 ≤ c)
    (hb' : 0 < b - c / beta0) (k : ℕ) :
    beta0 + (b - c / beta0) * k ≤ r423_gamma beta0 b c k := by
  induction k with
  | zero => simp [r423_gamma]
  | succ k ih =>
      have hnn : (0 : ℝ) ≤ (b - c / beta0) * (k : ℝ) :=
        mul_nonneg hb'.le (Nat.cast_nonneg k)
      have hg0 : beta0 ≤ r423_gamma beta0 b c k := by linarith [ih, hnn]
      have hs : r423_gamma beta0 b c (k + 1)
          = r423_gamma beta0 b c k + b - c / (r423_gamma beta0 b c k) := rfl
      have hdiv : c / r423_gamma beta0 b c k ≤ c / beta0 :=
        div_le_div_of_nonneg_left hc h0 hg0
      have hstep : (b - c / beta0) ≤ b - c / r423_gamma beta0 b c k := by
        linarith [hdiv]
      rw [hs]
      push_cast
      linarith [ih, hstep]

theorem r423_traj_pos (beta0 b c : ℝ) (h0 : 0 < beta0) (hc : 0 ≤ c)
    (hb' : 0 < b - c / beta0) (k : ℕ) :
    0 < r423_gamma beta0 b c k := by
  have hf := r423_traj_floor beta0 b c h0 hc hb' k
  have hnn : (0 : ℝ) ≤ (b - c / beta0) * (k : ℝ) :=
    mul_nonneg hb'.le (Nat.cast_nonneg k)
  linarith [hf, h0, hnn]

theorem r423_traj_le_ladder (beta0 b c : ℝ) (h0 : 0 < beta0) (hc : 0 ≤ c)
    (hb' : 0 < b - c / beta0) (k : ℕ) :
    r423_gamma beta0 b c k ≤ beta0 + b * k := by
  induction k with
  | zero => simp [r423_gamma]
  | succ k ih =>
      have hpos := r423_traj_pos beta0 b c h0 hc hb' k
      have hs : r423_gamma beta0 b c (k + 1)
          = r423_gamma beta0 b c k + b - c / (r423_gamma beta0 b c k) := rfl
      have hnn : (0 : ℝ) ≤ c / r423_gamma beta0 b c k := div_nonneg hc hpos.le
      rw [hs]
      push_cast
      linarith [ih, hnn]

/-! ## §3 The signer at the renewed toll -/

theorem r423_traj_face (beta0 b c : ℝ) (h0 : 0 < beta0) (hc : 0 ≤ c)
    (hb' : 0 < b - c / beta0) (k : ℕ) (hk : 0 < k) :
    (1 : ℝ) / (r423_gamma beta0 b c k) ^ 3
      ≤ 1 / ((b - c / beta0) * (k : ℝ)) ^ 3 := by
  have hx : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hbk : 0 < (b - c / beta0) * (k : ℝ) := mul_pos hb' hx
  have hf := r423_traj_floor beta0 b c h0 hc hb' k
  have hle : (b - c / beta0) * (k : ℝ) ≤ r423_gamma beta0 b c k := by
    linarith [hf, h0]
  have hcube : ((b - c / beta0) * (k : ℝ)) ^ 3 ≤ (r423_gamma beta0 b c k) ^ 3 :=
    r423_cube_mono hbk.le hle
  exact one_div_le_one_div_of_le (pow_pos hbk 3) hcube

theorem r423_step_signed (beta0 b c : ℝ) (h0 : 0 < beta0) (hc : 0 ≤ c)
    (hb' : 0 < b - c / beta0) (k : ℕ) (hk : 0 < k) :
    (1 : ℝ) / (r423_gamma beta0 b c k) ^ 3
      ≤ (4 / (3 * (b - c / beta0) ^ 3))
          * (1 / (k : ℝ) ^ 2 - 1 / ((k : ℝ) + 1) ^ 2) := by
  have hx : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hy : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h1 : (1 : ℝ) / (r423_gamma beta0 b c k) ^ 3
      ≤ 1 / ((b - c / beta0) * (k : ℝ)) ^ 3 :=
    r423_traj_face beta0 b c h0 hc hb' k hk
  have hA : (1 : ℝ) / ((b - c / beta0) * (k : ℝ)) ^ 3
      = (1 / (b - c / beta0) ^ 3) * (1 / (k : ℝ) ^ 3) := by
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
  have hbn3 : (0 : ℝ) ≤ 1 / (b - c / beta0) ^ 3 := by positivity
  have hkey' : (1 / (b - c / beta0) ^ 3) * (1 / (k : ℝ) ^ 3)
      ≤ (1 / (b - c / beta0) ^ 3)
          * ((4 / 3) * (1 / (k : ℝ) ^ 2 - 1 / ((k : ℝ) + 1) ^ 2)) :=
    mul_le_mul_of_nonneg_left hkey hbn3
  have hiden : (1 / (b - c / beta0) ^ 3)
      * ((4 / 3) * (1 / (k : ℝ) ^ 2 - 1 / ((k : ℝ) + 1) ^ 2))
      = (4 / (3 * (b - c / beta0) ^ 3))
          * (1 / (k : ℝ) ^ 2 - 1 / ((k : ℝ) + 1) ^ 2) := by
    field_simp
  linarith [h1, hA, hkey', hiden]

/-! ## §4 The trajectory book (the domination certificate) -/

theorem r423_traj_prefix (beta0 b c d : ℝ) (h0 : 0 < beta0) (hc : 0 ≤ c)
    (hb' : 0 < b - c / beta0) (hd : 0 ≤ d) (N : ℕ) :
    ∑ m ∈ Finset.range (N + 1), d / (r423_gamma beta0 b c m) ^ 3
      ≤ d / beta0 ^ 3 + d * (4 / (3 * (b - c / beta0) ^ 3)) := by
  have hb0 : r423_gamma beta0 b c 0 = beta0 := rfl
  have hshift := r423_sum_shift (fun m => d / (r423_gamma beta0 b c m) ^ 3) N
  rw [hshift, hb0]
  have hstep : ∀ j ∈ Finset.range N, d / (r423_gamma beta0 b c (j + 1)) ^ 3
      ≤ d * (4 / (3 * (b - c / beta0) ^ 3))
          * (1 / ((j : ℝ) + 1) ^ 2 - 1 / ((j : ℝ) + 2) ^ 2) := by
    intro j _
    have hs := r423_step_signed beta0 b c h0 hc hb' (j + 1) (Nat.succ_pos j)
    push_cast at hs
    have h2 : (j : ℝ) + 1 + 1 = (j : ℝ) + 2 := by ring
    rw [h2] at hs
    have hscaled := mul_le_mul_of_nonneg_left hs hd
    rw [div_eq_mul_one_div]
    linarith [hscaled]
  have hsum := Finset.sum_le_sum hstep
  have hconst : ∑ j ∈ Finset.range N, d * (4 / (3 * (b - c / beta0) ^ 3))
        * (1 / ((j : ℝ) + 1) ^ 2 - 1 / ((j : ℝ) + 2) ^ 2)
      = d * (4 / (3 * (b - c / beta0) ^ 3)) * ∑ j ∈ Finset.range N,
          (1 / ((j : ℝ) + 1) ^ 2 - 1 / ((j : ℝ) + 2) ^ 2) := by
    rw [Finset.mul_sum]
  rw [r423_renewal_ledger N] at hconst
  have hterm : (0 : ℝ) ≤ d * (4 / (3 * (b - c / beta0) ^ 3)) * (1 / ((N : ℝ) + 1) ^ 2) := by
    positivity
  have hpinch : d * (4 / (3 * (b - c / beta0) ^ 3)) * (1 - 1 / ((N : ℝ) + 1) ^ 2)
      ≤ d * (4 / (3 * (b - c / beta0) ^ 3)) := by
    linarith
  linarith [hsum, hconst, hpinch]

/-! ## §5 The certified window instance -/

theorem r423_su2_window (N : ℕ) :
    ∑ m ∈ Finset.range (N + 1),
        (1 : ℝ) / (r423_gamma 6 (11 / (3 * Real.pi ^ 2)) 1 m) ^ 3
      ≤ 1 / (6 : ℝ) ^ 3
          + 4 / (3 * (11 / (3 * Real.pi ^ 2) - 1 / 6) ^ 3) := by
  have hpi : Real.pi ^ 2 < 22 := by
    nlinarith [Real.pi_pos, Real.pi_lt_four]
  have hb' : (0 : ℝ) < 11 / (3 * Real.pi ^ 2) - 1 / 6 := by
    have heq : (11 : ℝ) / (3 * Real.pi ^ 2) - 1 / 6
        = (22 - Real.pi ^ 2) / (6 * Real.pi ^ 2) := by
      field_simp
      ring
    rw [heq]
    exact div_pos (by linarith) (by positivity)
  have h := r423_traj_prefix 6 (11 / (3 * Real.pi ^ 2)) 1 1
    (by norm_num) (by norm_num) hb' (by norm_num) N
  rw [one_mul] at h
  exact h

end TrajectoryComparison
