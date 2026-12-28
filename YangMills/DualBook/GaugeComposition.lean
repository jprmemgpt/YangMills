import Mathlib

/-!
# R425 — THE PER-BLOCK GAUGE-COMPOSITION BOOK (Wall 3, the closing
stone; 240th module)

  Baseline: 204168f (R424 BlockInduction green, 239/239, 0 warnings,
  7/7 notary clean on standard axioms only). Target: 240/240.

  1. RUNNING OBJECTS (§0–§1): `r425_gamma`, `r425_sbook`, `r425_gbook`,
     and self-contained R424 constituent helpers.
  2. COMPOSITION LAWS (§2): `r425_composed_split`, `r425_composed_carrier`,
     `r425_carrier_iter`, `r425_composed_base`.
  3. COMPOSED TOWER (§3): `r425_tower_prefix`.
  4. TIGHTNESS LAW / WALL 3 CLOSER (§4): `r425_uniform_reduction`.
  5. CERTIFIED SU(2) WINDOW INSTANCE (§5): `r425_su2_window`.
-/

namespace GaugeComposition

/-! ## §0 The running objects (self-contained) -/

noncomputable def r425_gamma (beta0 b c : ℝ) : ℕ → ℝ
  | 0 => beta0
  | (k + 1) => r425_gamma beta0 b c k + b - c / (r425_gamma beta0 b c k)

noncomputable def r425_sbook (beta0 b c d_i rho_i : ℝ) (L k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range L,
    (d_i * rho_i ^ k) / (r425_gamma beta0 b c (k * L + j)) ^ 3

noncomputable def r425_gbook (beta0 b c : ℝ) (d r : ℕ → ℝ) (n L k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n,
    ∑ j ∈ Finset.range L,
      (d i * r i ^ k) / (r425_gamma beta0 b c (k * L + j)) ^ 3

private theorem r425_cube_mono {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    u ^ 3 ≤ v ^ 3 := by
  have hid : v ^ 3 - u ^ 3 = (v - u) * (v ^ 2 + u * v + u ^ 2) := by ring
  have hv : (0 : ℝ) ≤ v := by linarith
  have hsum : (0 : ℝ) ≤ v ^ 2 + u * v + u ^ 2 := by
    nlinarith [sq_nonneg v, sq_nonneg u, mul_nonneg hu hv]
  have hnn : (0 : ℝ) ≤ (v - u) * (v ^ 2 + u * v + u ^ 2) :=
    mul_nonneg (by linarith) hsum
  linarith

private theorem r425_sum_shift (f : ℕ → ℝ) (N : ℕ) :
    ∑ m ∈ Finset.range (N + 1), f m
        = f 0 + ∑ j ∈ Finset.range N, f (j + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      ring

private theorem r425_renewal_ledger (N : ℕ) :
    ∑ j ∈ Finset.range N, (1 / ((j : ℝ) + 1) ^ 2 - 1 / ((j : ℝ) + 2) ^ 2)
      = 1 - 1 / ((N : ℝ) + 1) ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

private theorem r425_traj_floor (beta0 b c : ℝ) (h0 : 0 < beta0) (hc : 0 ≤ c)
    (hb' : 0 < b - c / beta0) (k : ℕ) :
    beta0 + (b - c / beta0) * k ≤ r425_gamma beta0 b c k := by
  induction k with
  | zero => simp [r425_gamma]
  | succ k ih =>
      have hnn : (0 : ℝ) ≤ (b - c / beta0) * (k : ℝ) :=
        mul_nonneg hb'.le (Nat.cast_nonneg k)
      have hg0 : beta0 ≤ r425_gamma beta0 b c k := by linarith [ih, hnn]
      have hs : r425_gamma beta0 b c (k + 1)
          = r425_gamma beta0 b c k + b - c / (r425_gamma beta0 b c k) := rfl
      have hdiv : c / r425_gamma beta0 b c k ≤ c / beta0 :=
        div_le_div_of_nonneg_left hc h0 hg0
      have hstep : (b - c / beta0) ≤ b - c / r425_gamma beta0 b c k := by
        linarith [hdiv]
      rw [hs]
      push_cast
      linarith [ih, hstep]

private theorem r425_step_signed (beta0 b c : ℝ) (h0 : 0 < beta0) (hc : 0 ≤ c)
    (hb' : 0 < b - c / beta0) (k : ℕ) (hk : 0 < k) :
    (1 : ℝ) / (r425_gamma beta0 b c k) ^ 3
      ≤ (4 / (3 * (b - c / beta0) ^ 3))
          * (1 / (k : ℝ) ^ 2 - 1 / ((k : ℝ) + 1) ^ 2) := by
  have hx : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hy : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hbk : 0 < (b - c / beta0) * (k : ℝ) := mul_pos hb' hx
  have hf := r425_traj_floor beta0 b c h0 hc hb' k
  have hle : (b - c / beta0) * (k : ℝ) ≤ r425_gamma beta0 b c k := by
    linarith [hf, h0]
  have hcube : ((b - c / beta0) * (k : ℝ)) ^ 3 ≤ (r425_gamma beta0 b c k) ^ 3 :=
    r425_cube_mono hbk.le hle
  have h1 : (1 : ℝ) / (r425_gamma beta0 b c k) ^ 3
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

private theorem r425_traj_mono (beta0 b c : ℝ) (h0 : 0 < beta0) (hc : 0 ≤ c)
    (hb' : 0 < b - c / beta0) (k : ℕ) :
    r425_gamma beta0 b c k ≤ r425_gamma beta0 b c (k + 1) := by
  have hf := r425_traj_floor beta0 b c h0 hc hb' k
  have hnn : (0 : ℝ) ≤ (b - c / beta0) * (k : ℝ) :=
    mul_nonneg hb'.le (Nat.cast_nonneg k)
  have hg0 : beta0 ≤ r425_gamma beta0 b c k := by linarith [hf, hnn]
  have hdiv : c / r425_gamma beta0 b c k ≤ c / beta0 :=
    div_le_div_of_nonneg_left hc h0 hg0
  have hs : r425_gamma beta0 b c (k + 1)
      = r425_gamma beta0 b c k + b - c / (r425_gamma beta0 b c k) := rfl
  rw [hs]
  linarith [hdiv, hb']

private theorem r425_traj_mono_iter (beta0 b c : ℝ) (h0 : 0 < beta0) (hc : 0 ≤ c)
    (hb' : 0 < b - c / beta0) (m n : ℕ) :
    r425_gamma beta0 b c m ≤ r425_gamma beta0 b c (m + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hstep := r425_traj_mono beta0 b c h0 hc hb' (m + n)
      have hrew : m + (n + 1) = (m + n) + 1 := by ring
      rw [hrew]
      linarith [ih, hstep]

private theorem r425_pow_le {x y : ℝ} (hxy : x ≤ y) (hx : 0 ≤ x) (k : ℕ) :
    x ^ k ≤ y ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hy : (0 : ℝ) ≤ y := hx.trans hxy
      have hp : (0 : ℝ) ≤ x ^ k := pow_nonneg hx k
      have hsplit : y ^ k * y - x ^ k * x
          = y * (y ^ k - x ^ k) + (y - x) * x ^ k := by ring
      have hn1 : (0 : ℝ) ≤ y * (y ^ k - x ^ k) :=
        mul_nonneg hy (by linarith)
      have hn2 : (0 : ℝ) ≤ (y - x) * x ^ k :=
        mul_nonneg (by linarith) hp
      rw [pow_succ, pow_succ]
      linarith

/-! ## §1 The constituent machinery -/

private theorem r425_sbook_nonneg (beta0 b c d_i rho_i : ℝ) (h0 : 0 < beta0)
    (hc : 0 ≤ c) (hb' : 0 < b - c / beta0) (hd : 0 ≤ d_i) (hr : 0 ≤ rho_i)
    (L k : ℕ) : (0 : ℝ) ≤ r425_sbook beta0 b c d_i rho_i L k := by
  unfold r425_sbook
  apply Finset.sum_nonneg
  intro j _
  have hf := r425_traj_floor beta0 b c h0 hc hb' (k * L + j)
  have hnn : (0 : ℝ) ≤ (b - c / beta0) * ↑(k * L + j) :=
    mul_nonneg hb'.le (Nat.cast_nonneg (k * L + j))
  have hgp : (0 : ℝ) < r425_gamma beta0 b c (k * L + j) := by
    linarith [hf, h0, hnn]
  exact div_nonneg (mul_nonneg hd (pow_nonneg hr k)) (pow_pos hgp 3).le

private theorem r425_single_carrier (beta0 b c d_i rho_i : ℝ) (h0 : 0 < beta0)
    (hc : 0 ≤ c) (hb' : 0 < b - c / beta0) (hd : 0 ≤ d_i) (hr : 0 ≤ rho_i)
    (L k : ℕ) :
    r425_sbook beta0 b c d_i rho_i L (k + 1)
      ≤ rho_i * r425_sbook beta0 b c d_i rho_i L k := by
  unfold r425_sbook
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have hidx : (k + 1) * L + j = (k * L + j) + L := by ring
  have hmono : r425_gamma beta0 b c (k * L + j)
      ≤ r425_gamma beta0 b c ((k + 1) * L + j) := by
    rw [hidx]
    exact r425_traj_mono_iter beta0 b c h0 hc hb' (k * L + j) L
  have hfs := r425_traj_floor beta0 b c h0 hc hb' (k * L + j)
  have hnns : (0 : ℝ) ≤ (b - c / beta0) * ↑(k * L + j) :=
    mul_nonneg hb'.le (Nat.cast_nonneg (k * L + j))
  have hgp : (0 : ℝ) < r425_gamma beta0 b c (k * L + j) := by
    linarith [hfs, h0, hnns]
  have hcube : (r425_gamma beta0 b c (k * L + j)) ^ 3
      ≤ (r425_gamma beta0 b c ((k + 1) * L + j)) ^ 3 :=
    r425_cube_mono hgp.le hmono
  have h1 : (1 : ℝ) / (r425_gamma beta0 b c ((k + 1) * L + j)) ^ 3
      ≤ 1 / (r425_gamma beta0 b c (k * L + j)) ^ 3 :=
    one_div_le_one_div_of_le (pow_pos hgp 3) hcube
  have hmass : (0 : ℝ) ≤ d_i * rho_i ^ k := mul_nonneg hd (pow_nonneg hr k)
  have hmul : rho_i * ((d_i * rho_i ^ k) * (1 / (r425_gamma beta0 b c ((k + 1) * L + j)) ^ 3))
      ≤ rho_i * ((d_i * rho_i ^ k) * (1 / (r425_gamma beta0 b c (k * L + j)) ^ 3)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hmass) hr
  have hLhs : (d_i * rho_i ^ (k + 1)) / (r425_gamma beta0 b c ((k + 1) * L + j)) ^ 3
      = rho_i * ((d_i * rho_i ^ k) * (1 / (r425_gamma beta0 b c ((k + 1) * L + j)) ^ 3)) := by
    rw [pow_succ]; ring
  have hRhs : rho_i * ((d_i * rho_i ^ k) / (r425_gamma beta0 b c (k * L + j)) ^ 3)
      = rho_i * ((d_i * rho_i ^ k) * (1 / (r425_gamma beta0 b c (k * L + j)) ^ 3)) := by
    ring
  rw [hLhs, hRhs]
  exact hmul

private theorem r425_constituent_base (beta0 b c d_i rr : ℝ) (hm : 0 ≤ d_i)
    (h0 : 0 < beta0) (hc : 0 ≤ c) (hb' : 0 < b - c / beta0)
    (L : ℕ) (hL : 1 ≤ L) :
    r425_sbook beta0 b c d_i rr L 0
      ≤ d_i / beta0 ^ 3 + d_i * (4 / (3 * (b - c / beta0) ^ 3)) := by
  obtain ⟨N, hNL⟩ : ∃ N, L = N + 1 := ⟨L - 1, by omega⟩
  unfold r425_sbook
  simp only [Nat.zero_mul, Nat.zero_add, pow_zero, mul_one]
  rw [hNL]
  have hb0 : r425_gamma beta0 b c 0 = beta0 := rfl
  have hshift := r425_sum_shift (fun m => d_i / (r425_gamma beta0 b c m) ^ 3) N
  rw [hshift, hb0]
  have hstep : ∀ j ∈ Finset.range N, d_i / (r425_gamma beta0 b c (j + 1)) ^ 3
      ≤ d_i * (4 / (3 * (b - c / beta0) ^ 3))
          * (1 / ((j : ℝ) + 1) ^ 2 - 1 / ((j : ℝ) + 2) ^ 2) := by
    intro j _
    have hs := r425_step_signed beta0 b c h0 hc hb' (j + 1) (Nat.succ_pos j)
    push_cast at hs
    have h2 : (j : ℝ) + 1 + 1 = (j : ℝ) + 2 := by ring
    rw [h2] at hs
    have hscaled := mul_le_mul_of_nonneg_left hs hm
    rw [div_eq_mul_one_div]
    linarith [hscaled]
  have hsum := Finset.sum_le_sum hstep
  have hconst : ∑ j ∈ Finset.range N, d_i * (4 / (3 * (b - c / beta0) ^ 3))
        * (1 / ((j : ℝ) + 1) ^ 2 - 1 / ((j : ℝ) + 2) ^ 2)
      = d_i * (4 / (3 * (b - c / beta0) ^ 3)) * ∑ j ∈ Finset.range N,
          (1 / ((j : ℝ) + 1) ^ 2 - 1 / ((j : ℝ) + 2) ^ 2) := by
    rw [Finset.mul_sum]
  rw [r425_renewal_ledger N] at hconst
  have hterm : (0 : ℝ) ≤ d_i * (4 / (3 * (b - c / beta0) ^ 3)) * (1 / ((N : ℝ) + 1) ^ 2) := by
    positivity
  have hpinch : d_i * (4 / (3 * (b - c / beta0) ^ 3)) * (1 - 1 / ((N : ℝ) + 1) ^ 2)
      ≤ d_i * (4 / (3 * (b - c / beta0) ^ 3)) := by
    linarith
  linarith [hsum, hconst, hpinch]

/-! ## §2 The composed book — the composition laws -/

theorem r425_composed_split (beta0 b c : ℝ) (d r : ℕ → ℝ) (n L k : ℕ) :
    r425_gbook beta0 b c d r n L k
      = ∑ i ∈ Finset.range n, r425_sbook beta0 b c (d i) (r i) L k := by
  rfl

theorem r425_composed_carrier (beta0 b c : ℝ) (d r : ℕ → ℝ) (rho : ℝ)
    (n L k : ℕ) (h0 : 0 < beta0) (hc : 0 ≤ c) (hb' : 0 < b - c / beta0)
    (hd : ∀ i ∈ Finset.range n, 0 ≤ d i)
    (hr : ∀ i ∈ Finset.range n, 0 ≤ r i)
    (hrD : ∀ i ∈ Finset.range n, r i ≤ rho)
    (_hρ : 0 ≤ rho) :
    r425_gbook beta0 b c d r n L (k + 1)
      ≤ rho * r425_gbook beta0 b c d r n L k := by
  rw [r425_composed_split, r425_composed_split, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hdi := hd i hi
  have hri := hr i hi
  have hcarr :=
    r425_single_carrier beta0 b c (d i) (r i) h0 hc hb' hdi hri L k
  have hsb :=
    r425_sbook_nonneg beta0 b c (d i) (r i) h0 hc hb' hdi hri L k
  have hscale : r i * r425_sbook beta0 b c (d i) (r i) L k
      ≤ rho * r425_sbook beta0 b c (d i) (r i) L k :=
    mul_le_mul_of_nonneg_right (hrD i hi) hsb
  linarith [hcarr, hscale]

theorem r425_carrier_iter (beta0 b c : ℝ) (d r : ℕ → ℝ) (rho : ℝ)
    (n L k : ℕ) (h0 : 0 < beta0) (hc : 0 ≤ c) (hb' : 0 < b - c / beta0)
    (hd : ∀ i ∈ Finset.range n, 0 ≤ d i)
    (hr : ∀ i ∈ Finset.range n, 0 ≤ r i)
    (hrD : ∀ i ∈ Finset.range n, r i ≤ rho)
    (hρ : 0 ≤ rho) :
    r425_gbook beta0 b c d r n L k
      ≤ rho ^ k * r425_gbook beta0 b c d r n L 0 := by
  induction k with
  | zero => simp only [pow_zero, one_mul, le_refl]
  | succ k ih =>
      have hcarr :=
        r425_composed_carrier beta0 b c d r rho n L k h0 hc hb' hd hr hrD hρ
      rw [pow_succ]
      calc r425_gbook beta0 b c d r n L (k + 1)
          ≤ rho * r425_gbook beta0 b c d r n L k := hcarr
        _ ≤ rho * (rho ^ k * r425_gbook beta0 b c d r n L 0) :=
            mul_le_mul_of_nonneg_left ih hρ
        _ = rho ^ k * rho * r425_gbook beta0 b c d r n L 0 := by ring

theorem r425_composed_base (beta0 b c : ℝ) (d r : ℕ → ℝ) (n L : ℕ)
    (h0 : 0 < beta0) (hc : 0 ≤ c) (hb' : 0 < b - c / beta0)
    (hd : ∀ i ∈ Finset.range n, 0 ≤ d i) (hL : 1 ≤ L) :
    r425_gbook beta0 b c d r n L 0
      ≤ (∑ i ∈ Finset.range n, d i) / beta0 ^ 3
        + (∑ i ∈ Finset.range n, d i) * (4 / (3 * (b - c / beta0) ^ 3)) := by
  rw [r425_composed_split]
  have hstep : ∀ i ∈ Finset.range n,
      r425_sbook beta0 b c (d i) (r i) L 0
        ≤ (d i) / beta0 ^ 3
          + (d i) * (4 / (3 * (b - c / beta0) ^ 3)) := by
    intro i hi
    exact r425_constituent_base beta0 b c (d i) (r i) (hd i hi) h0 hc hb' L hL
  have hs := Finset.sum_le_sum hstep
  have hterm : ∀ i ∈ Finset.range n,
      (d i) / beta0 ^ 3 = (d i) * (1 / beta0 ^ 3) :=
    fun i _ => div_eq_mul_one_div (d i) (beta0 ^ 3)
  have hsplit : ∑ i ∈ Finset.range n,
        ((d i) / beta0 ^ 3 + (d i) * (4 / (3 * (b - c / beta0) ^ 3)))
      = (∑ i ∈ Finset.range n, d i) / beta0 ^ 3
        + (∑ i ∈ Finset.range n, d i) * (4 / (3 * (b - c / beta0) ^ 3)) := by
    rw [Finset.sum_add_distrib, Finset.sum_congr rfl hterm,
      ← Finset.sum_mul, ← Finset.sum_mul, ← div_eq_mul_one_div]
  linarith [hs, hsplit]

/-! ## §3 The composed tower -/

private theorem r425_geometric (rho : ℝ) (hρ : 0 ≤ rho) (hρ1 : rho < 1) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), rho ^ k ≤ 1 / (1 - rho) := by
  have h1r : (0 : ℝ) < 1 - rho := by linarith
  induction K with
  | zero =>
      rw [Finset.sum_range_one, pow_zero, le_div_iff₀ h1r]
      linarith
  | succ K ih =>
      rw [r425_sum_shift (fun k => rho ^ k) (K + 1), pow_zero]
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

theorem r425_tower_prefix (beta0 b c : ℝ) (d r : ℕ → ℝ) (rho : ℝ)
    (n L K : ℕ) (h0 : 0 < beta0) (hc : 0 ≤ c) (hb' : 0 < b - c / beta0)
    (hd : ∀ i ∈ Finset.range n, 0 ≤ d i)
    (hr : ∀ i ∈ Finset.range n, 0 ≤ r i)
    (hrD : ∀ i ∈ Finset.range n, r i ≤ rho)
    (hρ : 0 ≤ rho) (hρ1 : rho < 1) (hL : 1 ≤ L) :
    ∑ k ∈ Finset.range (K + 1), r425_gbook beta0 b c d r n L k
      ≤ ((∑ i ∈ Finset.range n, d i) / beta0 ^ 3
          + (∑ i ∈ Finset.range n, d i) * (4 / (3 * (b - c / beta0) ^ 3)))
          / (1 - rho) := by
  have hterm : ∀ k ∈ Finset.range (K + 1),
      r425_gbook beta0 b c d r n L k
        ≤ rho ^ k * r425_gbook beta0 b c d r n L 0 := by
    intro k _
    exact r425_carrier_iter beta0 b c d r rho n L k h0 hc hb' hd hr hrD hρ
  have hsum := Finset.sum_le_sum hterm
  have hsplit : ∑ k ∈ Finset.range (K + 1),
        rho ^ k * r425_gbook beta0 b c d r n L 0
      = (∑ k ∈ Finset.range (K + 1), rho ^ k)
          * r425_gbook beta0 b c d r n L 0 := by
    rw [Finset.sum_mul]
  have hgeo := r425_geometric rho hρ hρ1 K
  have hB0 : (0 : ℝ) ≤ r425_gbook beta0 b c d r n L 0 := by
    rw [r425_composed_split]
    apply Finset.sum_nonneg
    intro i hi
    exact r425_sbook_nonneg beta0 b c (d i) (r i) h0 hc hb' (hd i hi) (hr i hi) L 0
  have hprod : (∑ k ∈ Finset.range (K + 1), rho ^ k)
      * r425_gbook beta0 b c d r n L 0
      ≤ (1 / (1 - rho)) * r425_gbook beta0 b c d r n L 0 :=
    mul_le_mul_of_nonneg_right hgeo hB0
  have hbase := r425_composed_base beta0 b c d r n L h0 hc hb' hd hL
  have hnn : (0 : ℝ) ≤ 1 / (1 - rho) :=
    div_nonneg (by norm_num) (by linarith)
  have hscale : (1 : ℝ) / (1 - rho) * r425_gbook beta0 b c d r n L 0
      ≤ (1 / (1 - rho))
          * ((∑ i ∈ Finset.range n, d i) / beta0 ^ 3
          + (∑ i ∈ Finset.range n, d i) * (4 / (3 * (b - c / beta0) ^ 3))) :=
    mul_le_mul_of_nonneg_left hbase hnn
  have hR : ((∑ i ∈ Finset.range n, d i) / beta0 ^ 3
          + (∑ i ∈ Finset.range n, d i) * (4 / (3 * (b - c / beta0) ^ 3)))
          / (1 - rho)
      = (1 / (1 - rho))
          * ((∑ i ∈ Finset.range n, d i) / beta0 ^ 3
          + (∑ i ∈ Finset.range n, d i) * (4 / (3 * (b - c / beta0) ^ 3))) := by
    ring
  rw [hR]
  linarith [hsum, hsplit, hprod, hscale]

/-! ## §4 The tightness law (the Wall 3 closer) -/

theorem r425_uniform_reduction (beta0 b c : ℝ) (d r : ℕ → ℝ) (rho : ℝ)
    (n L k : ℕ) (h0 : 0 < beta0) (hc : 0 ≤ c) (hb' : 0 < b - c / beta0)
    (hd : ∀ i ∈ Finset.range n, 0 ≤ d i)
    (hr : ∀ i ∈ Finset.range n, 0 ≤ r i)
    (hrD : ∀ i ∈ Finset.range n, r i ≤ rho) :
    r425_gbook beta0 b c d r n L k
      ≤ r425_sbook beta0 b c (∑ i ∈ Finset.range n, d i) rho L k := by
  unfold r425_gbook r425_sbook
  have hA : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range L,
        (d i * r i ^ k) / (r425_gamma beta0 b c (k * L + j)) ^ 3
      ≤ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range L,
        (d i * rho ^ k) / (r425_gamma beta0 b c (k * L + j)) ^ 3 := by
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j _
    have hf := r425_traj_floor beta0 b c h0 hc hb' (k * L + j)
    have hnn : (0 : ℝ) ≤ (b - c / beta0) * ↑(k * L + j) :=
      mul_nonneg hb'.le (Nat.cast_nonneg (k * L + j))
    have hgp : (0 : ℝ) < r425_gamma beta0 b c (k * L + j) := by
      linarith [hf, h0, hnn]
    have hpw : r i ^ k ≤ rho ^ k := r425_pow_le (hrD i hi) (hr i hi) k
    have hmass : d i * r i ^ k ≤ d i * rho ^ k :=
      mul_le_mul_of_nonneg_left hpw (hd i hi)
    exact div_le_div_of_nonneg_right hmass (pow_pos hgp 3).le
  have hB : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range L,
        (d i * rho ^ k) / (r425_gamma beta0 b c (k * L + j)) ^ 3
      = ∑ j ∈ Finset.range L,
        ((∑ i ∈ Finset.range n, d i) * rho ^ k)
          / (r425_gamma beta0 b c (k * L + j)) ^ 3 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    have hterm : ∀ i ∈ Finset.range n,
        (d i * rho ^ k) / (r425_gamma beta0 b c (k * L + j)) ^ 3
          = (d i * rho ^ k)
              * (1 / (r425_gamma beta0 b c (k * L + j)) ^ 3) :=
      fun i _ => div_eq_mul_one_div _ _
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Finset.sum_mul,
      ← div_eq_mul_one_div]
  linarith [hA, hB]

/-! ## §5 The certified window instance -/

theorem r425_su2_window (L : ℕ) (hL : 1 ≤ L) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1),
        r425_gbook 6 (11 / (3 * Real.pi ^ 2)) 1
          (fun _ => (1 / 2 : ℝ))
          (fun i => if i = 0 then (1 / 4 : ℝ) else (1 / 8 : ℝ)) 2 L k
      ≤ ((∑ _i ∈ Finset.range 2, (1 / 2 : ℝ)) / (6 : ℝ) ^ 3
          + (∑ _i ∈ Finset.range 2, (1 / 2 : ℝ))
              * (4 / (3 * (11 / (3 * Real.pi ^ 2) - 1 / 6) ^ 3)))
          / (1 - 1 / 4) := by
  have hpi : Real.pi ^ 2 < 22 := by
    nlinarith [Real.pi_pos, Real.pi_lt_four]
  have hb' : (0 : ℝ) < 11 / (3 * Real.pi ^ 2) - 1 / 6 := by
    have heq : (11 : ℝ) / (3 * Real.pi ^ 2) - 1 / 6
        = (22 - Real.pi ^ 2) / (6 * Real.pi ^ 2) := by
      field_simp
      ring
    rw [heq]
    exact div_pos (by linarith) (by positivity)
  have hd : ∀ i ∈ Finset.range 2, (0 : ℝ) ≤ (1 / 2 : ℝ) := by
    intro i _
    norm_num
  have hr : ∀ i ∈ Finset.range 2,
      (0 : ℝ) ≤ if i = 0 then (1 / 4 : ℝ) else (1 / 8 : ℝ) := by
    intro i _
    cases i with
    | zero => norm_num
    | succ i' => simp only [Nat.succ_ne_zero, ite_false]; norm_num
  have hrD : ∀ i ∈ Finset.range 2,
      (if i = 0 then (1 / 4 : ℝ) else (1 / 8 : ℝ)) ≤ 1 / 4 := by
    intro i _
    cases i with
    | zero => norm_num
    | succ i' => simp only [Nat.succ_ne_zero, ite_false]; norm_num
  exact r425_tower_prefix 6 (11 / (3 * Real.pi ^ 2)) 1
    (fun _ => (1 / 2 : ℝ))
    (fun i => if i = 0 then (1 / 4 : ℝ) else (1 / 8 : ℝ))
    (1 / 4) 2 L K
    (by norm_num) (by norm_num) hb' hd hr hrD (by norm_num) (by norm_num) hL

end GaugeComposition
