import Mathlib

/-!
# R424 — THE BALABAN BLOCK INDUCTION OVER PER-SCALE BOOKS (Wall 3, the
fourth stone; 239th module)

  Baseline: 4099b1b (R423 TrajectoryComparison green, 238/238, 0 warnings,
  7/7 notary clean on standard axioms only). Target: 239/239.

  1. RUNNING OBJECTS (§0): `r424_gamma` and self-contained R423 helpers.
  2. RUNG RISE (§1): `r424_traj_mono`, `r424_traj_mono_iter`.
  3. PER-SCALE BOOKS & CARRIER LAW (§2): `r424_book`, `r424_block_carrier`,
     `r424_carrier_iter`.
  4. BASE BOOK (§3): `r424_base_book`.
  5. TOWER DOMINATION (§4): `r424_tower_prefix`.
  6. CERTIFIED SU(2) WINDOW INSTANCE (§5): `r424_su2_window`.
-/

namespace BlockInduction

/-! ## §0 The running objects (self-contained, R423 pattern) -/

noncomputable def r424_gamma (beta0 b c : ℝ) : ℕ → ℝ
  | 0 => beta0
  | (k + 1) => r424_gamma beta0 b c k + b - c / (r424_gamma beta0 b c k)

private theorem r424_cube_mono {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    u ^ 3 ≤ v ^ 3 := by
  have hid : v ^ 3 - u ^ 3 = (v - u) * (v ^ 2 + u * v + u ^ 2) := by ring
  have hv : (0 : ℝ) ≤ v := by linarith
  have hsum : (0 : ℝ) ≤ v ^ 2 + u * v + u ^ 2 := by
    nlinarith [sq_nonneg v, sq_nonneg u, mul_nonneg hu hv]
  have hnn : (0 : ℝ) ≤ (v - u) * (v ^ 2 + u * v + u ^ 2) :=
    mul_nonneg (by linarith) hsum
  linarith

private theorem r424_sum_shift (f : ℕ → ℝ) (N : ℕ) :
    ∑ m ∈ Finset.range (N + 1), f m
        = f 0 + ∑ j ∈ Finset.range N, f (j + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      ring

private theorem r424_renewal_ledger (N : ℕ) :
    ∑ j ∈ Finset.range N, (1 / ((j : ℝ) + 1) ^ 2 - 1 / ((j : ℝ) + 2) ^ 2)
      = 1 - 1 / ((N : ℝ) + 1) ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

private theorem r424_traj_floor (beta0 b c : ℝ) (h0 : 0 < beta0) (hc : 0 ≤ c)
    (hb' : 0 < b - c / beta0) (k : ℕ) :
    beta0 + (b - c / beta0) * k ≤ r424_gamma beta0 b c k := by
  induction k with
  | zero => simp [r424_gamma]
  | succ k ih =>
      have hnn : (0 : ℝ) ≤ (b - c / beta0) * (k : ℝ) :=
        mul_nonneg hb'.le (Nat.cast_nonneg k)
      have hg0 : beta0 ≤ r424_gamma beta0 b c k := by linarith [ih, hnn]
      have hs : r424_gamma beta0 b c (k + 1)
          = r424_gamma beta0 b c k + b - c / (r424_gamma beta0 b c k) := rfl
      have hdiv : c / r424_gamma beta0 b c k ≤ c / beta0 :=
        div_le_div_of_nonneg_left hc h0 hg0
      have hstep : (b - c / beta0) ≤ b - c / r424_gamma beta0 b c k := by
        linarith [hdiv]
      rw [hs]
      push_cast
      linarith [ih, hstep]

private theorem r424_step_signed (beta0 b c : ℝ) (h0 : 0 < beta0) (hc : 0 ≤ c)
    (hb' : 0 < b - c / beta0) (k : ℕ) (hk : 0 < k) :
    (1 : ℝ) / (r424_gamma beta0 b c k) ^ 3
      ≤ (4 / (3 * (b - c / beta0) ^ 3))
          * (1 / (k : ℝ) ^ 2 - 1 / ((k : ℝ) + 1) ^ 2) := by
  have hx : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hy : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hbk : 0 < (b - c / beta0) * (k : ℝ) := mul_pos hb' hx
  have hf := r424_traj_floor beta0 b c h0 hc hb' k
  have hle : (b - c / beta0) * (k : ℝ) ≤ r424_gamma beta0 b c k := by
    linarith [hf, h0]
  have hcube : ((b - c / beta0) * (k : ℝ)) ^ 3 ≤ (r424_gamma beta0 b c k) ^ 3 :=
    r424_cube_mono hbk.le hle
  have h1 : (1 : ℝ) / (r424_gamma beta0 b c k) ^ 3
      ≤ 1 / ((b - c / beta0) * (k : ℝ)) ^ 3 :=
    one_div_le_one_div_of_le (pow_pos hbk 3) hcube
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

/-! ## §1 The rung rise -/

theorem r424_traj_mono (beta0 b c : ℝ) (h0 : 0 < beta0) (hc : 0 ≤ c)
    (hb' : 0 < b - c / beta0) (k : ℕ) :
    r424_gamma beta0 b c k ≤ r424_gamma beta0 b c (k + 1) := by
  have hf := r424_traj_floor beta0 b c h0 hc hb' k
  have hnn : (0 : ℝ) ≤ (b - c / beta0) * (k : ℝ) :=
    mul_nonneg hb'.le (Nat.cast_nonneg k)
  have hg0 : beta0 ≤ r424_gamma beta0 b c k := by linarith [hf, hnn]
  have hdiv : c / r424_gamma beta0 b c k ≤ c / beta0 :=
    div_le_div_of_nonneg_left hc h0 hg0
  have hs : r424_gamma beta0 b c (k + 1)
      = r424_gamma beta0 b c k + b - c / (r424_gamma beta0 b c k) := rfl
  rw [hs]
  linarith [hdiv, hb']

theorem r424_traj_mono_iter (beta0 b c : ℝ) (h0 : 0 < beta0) (hc : 0 ≤ c)
    (hb' : 0 < b - c / beta0) (m n : ℕ) :
    r424_gamma beta0 b c m ≤ r424_gamma beta0 b c (m + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hstep := r424_traj_mono beta0 b c h0 hc hb' (m + n)
      have hrew : m + (n + 1) = (m + n) + 1 := by ring
      rw [hrew]
      linarith [ih, hstep]

/-! ## §2 The per-scale books and the carrier law -/

noncomputable def r424_book (beta0 b c d rho : ℝ) (L : ℕ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range L,
    (d * rho ^ k) / (r424_gamma beta0 b c (k * L + j)) ^ 3

theorem r424_block_carrier (beta0 b c d rho : ℝ) (h0 : 0 < beta0) (hc : 0 ≤ c)
    (hb' : 0 < b - c / beta0) (hd : 0 ≤ d) (hρ : 0 ≤ rho)
    (L : ℕ) (k : ℕ) :
    r424_book beta0 b c d rho L (k + 1)
      ≤ rho * r424_book beta0 b c d rho L k := by
  unfold r424_book
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have hidx : (k + 1) * L + j = (k * L + j) + L := by ring
  have hmono : r424_gamma beta0 b c (k * L + j)
      ≤ r424_gamma beta0 b c ((k + 1) * L + j) := by
    rw [hidx]
    exact r424_traj_mono_iter beta0 b c h0 hc hb' (k * L + j) L
  have hfs := r424_traj_floor beta0 b c h0 hc hb' (k * L + j)
  have hnns : (0 : ℝ) ≤ (b - c / beta0) * ↑(k * L + j) :=
    mul_nonneg hb'.le (Nat.cast_nonneg (k * L + j))
  have hgp : (0 : ℝ) < r424_gamma beta0 b c (k * L + j) := by
    linarith [hfs, h0, hnns]
  have hcube : (r424_gamma beta0 b c (k * L + j)) ^ 3
      ≤ (r424_gamma beta0 b c ((k + 1) * L + j)) ^ 3 :=
    r424_cube_mono hgp.le hmono
  have h1 : (1 : ℝ) / (r424_gamma beta0 b c ((k + 1) * L + j)) ^ 3
      ≤ 1 / (r424_gamma beta0 b c (k * L + j)) ^ 3 :=
    one_div_le_one_div_of_le (pow_pos hgp 3) hcube
  have hmass : (0 : ℝ) ≤ d * rho ^ k := mul_nonneg hd (pow_nonneg hρ k)
  have hmul : rho * ((d * rho ^ k) * (1 / (r424_gamma beta0 b c ((k + 1) * L + j)) ^ 3))
      ≤ rho * ((d * rho ^ k) * (1 / (r424_gamma beta0 b c (k * L + j)) ^ 3)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hmass) hρ
  have hLhs : (d * rho ^ (k + 1)) / (r424_gamma beta0 b c ((k + 1) * L + j)) ^ 3
      = rho * ((d * rho ^ k) * (1 / (r424_gamma beta0 b c ((k + 1) * L + j)) ^ 3)) := by
    rw [pow_succ]; ring
  have hRhs : rho * ((d * rho ^ k) / (r424_gamma beta0 b c (k * L + j)) ^ 3)
      = rho * ((d * rho ^ k) * (1 / (r424_gamma beta0 b c (k * L + j)) ^ 3)) := by
    ring
  rw [hLhs, hRhs]
  exact hmul

theorem r424_carrier_iter (beta0 b c d rho : ℝ) (h0 : 0 < beta0) (hc : 0 ≤ c)
    (hb' : 0 < b - c / beta0) (hd : 0 ≤ d) (hρ : 0 ≤ rho)
    (L : ℕ) (k : ℕ) :
    r424_book beta0 b c d rho L k
      ≤ rho ^ k * r424_book beta0 b c d rho L 0 := by
  induction k with
  | zero => simp only [pow_zero, one_mul, le_refl]
  | succ k ih =>
      have hcarr := r424_block_carrier beta0 b c d rho h0 hc hb' hd hρ L k
      rw [pow_succ]
      calc r424_book beta0 b c d rho L (k + 1)
          ≤ rho * r424_book beta0 b c d rho L k := hcarr
        _ ≤ rho * (rho ^ k * r424_book beta0 b c d rho L 0) :=
            mul_le_mul_of_nonneg_left ih hρ
        _ = rho ^ k * rho * r424_book beta0 b c d rho L 0 := by ring

/-! ## §3 The base book -/

theorem r424_base_book (beta0 b c d rho : ℝ) (h0 : 0 < beta0) (hc : 0 ≤ c)
    (hb' : 0 < b - c / beta0) (hd : 0 ≤ d) (L : ℕ) (hL : 1 ≤ L) :
    r424_book beta0 b c d rho L 0
      ≤ d / beta0 ^ 3 + d * (4 / (3 * (b - c / beta0) ^ 3)) := by
  obtain ⟨N, hNL⟩ : ∃ N, L = N + 1 := ⟨L - 1, by omega⟩
  unfold r424_book
  simp only [Nat.zero_mul, Nat.zero_add, pow_zero, mul_one]
  rw [hNL]
  have hb0 : r424_gamma beta0 b c 0 = beta0 := rfl
  have hshift := r424_sum_shift (fun m => d / (r424_gamma beta0 b c m) ^ 3) N
  rw [hshift, hb0]
  have hstep : ∀ j ∈ Finset.range N, d / (r424_gamma beta0 b c (j + 1)) ^ 3
      ≤ d * (4 / (3 * (b - c / beta0) ^ 3))
          * (1 / ((j : ℝ) + 1) ^ 2 - 1 / ((j : ℝ) + 2) ^ 2) := by
    intro j _
    have hs := r424_step_signed beta0 b c h0 hc hb' (j + 1) (Nat.succ_pos j)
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
  rw [r424_renewal_ledger N] at hconst
  have hterm : (0 : ℝ) ≤ d * (4 / (3 * (b - c / beta0) ^ 3)) * (1 / ((N : ℝ) + 1) ^ 2) := by
    positivity
  have hpinch : d * (4 / (3 * (b - c / beta0) ^ 3)) * (1 - 1 / ((N : ℝ) + 1) ^ 2)
      ≤ d * (4 / (3 * (b - c / beta0) ^ 3)) := by
    linarith
  linarith [hsum, hconst, hpinch]

/-! ## §4 The tower -/

private theorem r424_geometric (rho : ℝ) (hρ : 0 ≤ rho) (hρ1 : rho < 1) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), rho ^ k ≤ 1 / (1 - rho) := by
  have h1r : (0 : ℝ) < 1 - rho := by linarith
  induction K with
  | zero =>
      rw [Finset.sum_range_one, pow_zero, le_div_iff₀ h1r]
      linarith
  | succ K ih =>
      rw [r424_sum_shift (fun k => rho ^ k) (K + 1), pow_zero]
      have hfactor : ∑ j ∈ Finset.range (K + 1), rho ^ (j + 1)
          = rho * ∑ j ∈ Finset.range (K + 1), rho ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_succ]
        ring
      rw [hfactor]
      have h := mul_le_mul_of_nonneg_left ih hρ
      have hkey : (1 : ℝ) + rho * (1 / (1 - rho)) = 1 / (1 - rho) := by
        field_simp
        ring
      linarith [h, hkey]

theorem r424_tower_prefix (beta0 b c d rho : ℝ) (h0 : 0 < beta0) (hc : 0 ≤ c)
    (hb' : 0 < b - c / beta0) (hd : 0 ≤ d) (hρ : 0 ≤ rho) (hρ1 : rho < 1)
    (L : ℕ) (hL : 1 ≤ L) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), r424_book beta0 b c d rho L k
      ≤ (d / beta0 ^ 3 + d * (4 / (3 * (b - c / beta0) ^ 3))) / (1 - rho) := by
  have h1r : (0 : ℝ) < 1 - rho := by linarith
  have hterm : ∀ k ∈ Finset.range (K + 1), r424_book beta0 b c d rho L k
      ≤ rho ^ k * r424_book beta0 b c d rho L 0 := by
    intro k _
    exact r424_carrier_iter beta0 b c d rho h0 hc hb' hd hρ L k
  have hsum := Finset.sum_le_sum hterm
  have hsplit : ∑ k ∈ Finset.range (K + 1),
        rho ^ k * r424_book beta0 b c d rho L 0
      = (∑ k ∈ Finset.range (K + 1), rho ^ k)
          * r424_book beta0 b c d rho L 0 := by
    rw [Finset.sum_mul]
  have hgeo := r424_geometric rho hρ hρ1 K
  have hB0 : (0 : ℝ) ≤ r424_book beta0 b c d rho L 0 := by
    unfold r424_book
    apply Finset.sum_nonneg
    intro j _
    have hf := r424_traj_floor beta0 b c h0 hc hb' (0 * L + j)
    have hnn : (0 : ℝ) ≤ (b - c / beta0) * ↑(0 * L + j) :=
      mul_nonneg hb'.le (Nat.cast_nonneg (0 * L + j))
    have hgp : (0 : ℝ) < r424_gamma beta0 b c (0 * L + j) := by
      linarith [hf, h0, hnn]
    exact div_nonneg (mul_nonneg hd (pow_nonneg hρ 0)) (pow_pos hgp 3).le
  have hprod : (∑ k ∈ Finset.range (K + 1), rho ^ k)
      * r424_book beta0 b c d rho L 0
      ≤ (1 / (1 - rho)) * r424_book beta0 b c d rho L 0 :=
    mul_le_mul_of_nonneg_right hgeo hB0
  have hbase := r424_base_book beta0 b c d rho h0 hc hb' hd L hL
  have hscale : (1 : ℝ) / (1 - rho) * r424_book beta0 b c d rho L 0
      ≤ (1 / (1 - rho)) * (d / beta0 ^ 3 + d * (4 / (3 * (b - c / beta0) ^ 3))) :=
    mul_le_mul_of_nonneg_left hbase (by positivity)
  have hR : (d / beta0 ^ 3 + d * (4 / (3 * (b - c / beta0) ^ 3))) / (1 - rho)
      = (1 / (1 - rho))
          * (d / beta0 ^ 3 + d * (4 / (3 * (b - c / beta0) ^ 3))) := by
    ring
  rw [hR]
  linarith [hsum, hsplit, hprod, hscale]

/-! ## §5 The certified window instance -/

theorem r424_su2_window (L : ℕ) (hL : 1 ≤ L) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1),
        r424_book 6 (11 / (3 * Real.pi ^ 2)) 1 1 (1 / 2) L k
      ≤ (1 / (6 : ℝ) ^ 3
            + 4 / (3 * (11 / (3 * Real.pi ^ 2) - 1 / 6) ^ 3)) / (1 - 1 / 2) := by
  have hpi : Real.pi ^ 2 < 22 := by
    nlinarith [Real.pi_pos, Real.pi_lt_four]
  have hb' : (0 : ℝ) < 11 / (3 * Real.pi ^ 2) - 1 / 6 := by
    have heq : (11 : ℝ) / (3 * Real.pi ^ 2) - 1 / 6
        = (22 - Real.pi ^ 2) / (6 * Real.pi ^ 2) := by
      field_simp
      ring
    rw [heq]
    exact div_pos (by linarith) (by positivity)
  have h := r424_tower_prefix 6 (11 / (3 * Real.pi ^ 2)) 1 1 (1 / 2)
    (by norm_num) (by norm_num) hb' (by norm_num) (by norm_num) (by norm_num)
    L hL K
  rw [one_mul] at h
  exact h

end BlockInduction
