import Mathlib

/-!
# R426 — THE SCHWINGER BOOK (Wall 4, the opening stone; 241st module)

  Baseline: 42c34b8 (R425 GaugeComposition green, 240/240, 0 warnings,
  7/7 notary clean on standard axioms only). Target: 241/241.

  1. RUNNING OBJECTS (§0–§1): `r426_gamma`, `r426_gbook`, `r426_osbook`,
     and self-contained helpers including the moment factoring identity.
  2. OS LAWS (§2): `r426_os_split`, `r426_reflection_positivity`,
     `r426_contact_bound`, `r426_cluster_bound`, `r426_tower_domination`,
     `r426_reconstruction_mono`.
  3. CERTIFIED SU(2) WINDOW INSTANCE (§3): `r426_su2_window`.
-/

namespace OSReconstruction

/-! ## §0 The running objects (self-contained) -/

noncomputable def r426_gamma (beta0 b c : ℝ) : ℕ → ℝ
  | 0 => beta0
  | (k + 1) => r426_gamma beta0 b c k + b - c / (r426_gamma beta0 b c k)

noncomputable def r426_gbook (beta0 b c : ℝ) (d r : ℕ → ℝ) (n L k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n,
    ∑ j ∈ Finset.range L,
      (d i * r i ^ k) / (r426_gamma beta0 b c (k * L + j)) ^ 3

noncomputable def r426_osbook (beta0 : ℝ) (d r : ℕ → ℝ) (n k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, (d i / beta0 ^ 3) * (r i) ^ k

/-! ## §1 Private machinery -/

private theorem r426_cube_mono {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    u ^ 3 ≤ v ^ 3 := by
  have hid : v ^ 3 - u ^ 3 = (v - u) * (v ^ 2 + u * v + u ^ 2) := by ring
  have hv : (0 : ℝ) ≤ v := by linarith
  have hsum : (0 : ℝ) ≤ v ^ 2 + u * v + u ^ 2 := by
    nlinarith [sq_nonneg v, sq_nonneg u, mul_nonneg hu hv]
  have hnn : (0 : ℝ) ≤ (v - u) * (v ^ 2 + u * v + u ^ 2) :=
    mul_nonneg (by linarith) hsum
  linarith

private theorem r426_pow_le {x y : ℝ} (hxy : x ≤ y) (hx : 0 ≤ x) (k : ℕ) :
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

private theorem r426_pow_le_one {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (k : ℕ) :
    x ^ k ≤ 1 := by
  simpa [one_pow] using r426_pow_le hx1 hx k

private theorem r426_traj_floor (beta0 b c : ℝ) (h0 : 0 < beta0) (hc : 0 ≤ c)
    (hb' : 0 < b - c / beta0) (k : ℕ) :
    beta0 + (b - c / beta0) * k ≤ r426_gamma beta0 b c k := by
  induction k with
  | zero => simp [r426_gamma]
  | succ k ih =>
      have hnn : (0 : ℝ) ≤ (b - c / beta0) * (k : ℝ) :=
        mul_nonneg hb'.le (Nat.cast_nonneg k)
      have hg0 : beta0 ≤ r426_gamma beta0 b c k := by linarith [ih, hnn]
      have hs : r426_gamma beta0 b c (k + 1)
          = r426_gamma beta0 b c k + b - c / (r426_gamma beta0 b c k) := rfl
      have hdiv : c / r426_gamma beta0 b c k ≤ c / beta0 :=
        div_le_div_of_nonneg_left hc h0 hg0
      have hstep : (b - c / beta0) ≤ b - c / r426_gamma beta0 b c k := by
        linarith [hdiv]
      rw [hs]
      push_cast
      linarith [ih, hstep]

private theorem r426_sum_const (L : ℕ) (x : ℝ) :
    ∑ _j ∈ Finset.range L, x = L * x := by
  induction L with
  | zero => simp
  | succ L ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

private theorem r426_rp_identity (m rho : ℝ) (a : ℕ → ℝ) (N : ℕ) :
    ∑ p ∈ Finset.range N, ∑ q ∈ Finset.range N,
        m * (a p * rho ^ p) * (a q * rho ^ q)
    = m * ((∑ p ∈ Finset.range N, a p * rho ^ p)
        * (∑ q ∈ Finset.range N, a q * rho ^ q)) := by
  rw [Finset.sum_mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  ring

/-! ## §2 The OS laws (publics) -/

theorem r426_os_split (beta0 : ℝ) (d1 d2 r : ℕ → ℝ) (n k : ℕ) :
    r426_osbook beta0 (fun i => d1 i + d2 i) r n k
      = r426_osbook beta0 d1 r n k + r426_osbook beta0 d2 r n k := by
  unfold r426_osbook
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem r426_reflection_positivity (beta0 : ℝ) (d r : ℕ → ℝ) (n N : ℕ)
    (h0 : 0 < beta0) (hd : ∀ i ∈ Finset.range n, 0 ≤ d i) (a : ℕ → ℝ) :
    (0 : ℝ) ≤ ∑ p ∈ Finset.range N, ∑ q ∈ Finset.range N,
      a p * a q * r426_osbook beta0 d r n (p + q) := by
  have hterm : ∀ p ∈ Finset.range N, ∀ q ∈ Finset.range N,
      a p * a q * r426_osbook beta0 d r n (p + q)
      = ∑ i ∈ Finset.range n,
          (d i / beta0 ^ 3) * (a p * (r i) ^ p) * (a q * (r i) ^ q) := by
    intro p _ q _
    unfold r426_osbook
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_add]
    ring
  have hEq : (∑ p ∈ Finset.range N, ∑ q ∈ Finset.range N,
        a p * a q * r426_osbook beta0 d r n (p + q))
      = ∑ i ∈ Finset.range n, (d i / beta0 ^ 3)
          * ((∑ p ∈ Finset.range N, a p * (r i) ^ p)
              * (∑ q ∈ Finset.range N, a q * (r i) ^ q)) := by
    rw [Finset.sum_congr rfl (fun p hp =>
      Finset.sum_congr rfl (fun q hq => hterm p hp q hq))]
    rw [Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun i _ =>
      r426_rp_identity (d i / beta0 ^ 3) (r i) a N)]
  rw [hEq]
  apply Finset.sum_nonneg
  intro i hi
  have hm : (0 : ℝ) ≤ d i / beta0 ^ 3 :=
    div_nonneg (hd i hi) (pow_nonneg h0.le 3)
  have hx2 : (0 : ℝ) ≤ (∑ p ∈ Finset.range N, a p * (r i) ^ p)
      * (∑ q ∈ Finset.range N, a q * (r i) ^ q) :=
    mul_self_nonneg _
  exact mul_nonneg hm hx2

theorem r426_contact_bound (beta0 : ℝ) (d r : ℕ → ℝ) (n k : ℕ)
    (h0 : 0 < beta0) (hd : ∀ i ∈ Finset.range n, 0 ≤ d i)
    (hr : ∀ i ∈ Finset.range n, 0 ≤ r i)
    (hr1 : ∀ i ∈ Finset.range n, r i ≤ 1) :
    r426_osbook beta0 d r n k ≤ r426_osbook beta0 d r n 0 := by
  have hA : r426_osbook beta0 d r n k
      ≤ ∑ i ∈ Finset.range n, d i / beta0 ^ 3 := by
    unfold r426_osbook
    apply Finset.sum_le_sum
    intro i hi
    have hpw : (r i) ^ k ≤ 1 := r426_pow_le_one (hr i hi) (hr1 i hi) k
    have hm : (0 : ℝ) ≤ d i / beta0 ^ 3 :=
      div_nonneg (hd i hi) (pow_nonneg h0.le 3)
    have h1 := mul_le_mul_of_nonneg_left hpw hm
    rw [mul_one] at h1
    exact h1
  have hzero : ∑ i ∈ Finset.range n, d i / beta0 ^ 3
      = r426_osbook beta0 d r n 0 := by
    unfold r426_osbook
    simp only [pow_zero, mul_one]
  linarith [hA, hzero]

theorem r426_cluster_bound (beta0 : ℝ) (d r : ℕ → ℝ) (n k : ℕ) (rho : ℝ)
    (h0 : 0 < beta0) (hd : ∀ i ∈ Finset.range n, 0 ≤ d i)
    (hr : ∀ i ∈ Finset.range n, 0 ≤ r i)
    (hrD : ∀ i ∈ Finset.range n, r i ≤ rho) :
    r426_osbook beta0 d r n k ≤ rho ^ k * r426_osbook beta0 d r n 0 := by
  have hA : r426_osbook beta0 d r n k
      ≤ ∑ i ∈ Finset.range n, (d i / beta0 ^ 3) * rho ^ k := by
    unfold r426_osbook
    apply Finset.sum_le_sum
    intro i hi
    have hpw : (r i) ^ k ≤ rho ^ k := r426_pow_le (hrD i hi) (hr i hi) k
    have hm : (0 : ℝ) ≤ d i / beta0 ^ 3 :=
      div_nonneg (hd i hi) (pow_nonneg h0.le 3)
    exact mul_le_mul_of_nonneg_left hpw hm
  have hC : ∑ i ∈ Finset.range n, (d i / beta0 ^ 3) * rho ^ k
      = rho ^ k * r426_osbook beta0 d r n 0 := by
    unfold r426_osbook
    simp only [pow_zero, mul_one]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _
  linarith [hA, hC]

theorem r426_tower_domination (beta0 b c : ℝ) (d r : ℕ → ℝ) (n L k : ℕ)
    (h0 : 0 < beta0) (hc : 0 ≤ c) (hb' : 0 < b - c / beta0)
    (hd : ∀ i ∈ Finset.range n, 0 ≤ d i)
    (hr : ∀ i ∈ Finset.range n, 0 ≤ r i) :
    r426_gbook beta0 b c d r n L k
      ≤ L * r426_osbook beta0 d r n k := by
  have hA : r426_gbook beta0 b c d r n L k
      ≤ ∑ i ∈ Finset.range n, ∑ _j ∈ Finset.range L,
          (d i / beta0 ^ 3) * (r i) ^ k := by
    unfold r426_gbook
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j _
    have hf := r426_traj_floor beta0 b c h0 hc hb' (k * L + j)
    have hnn : (0 : ℝ) ≤ (b - c / beta0) * ↑(k * L + j) :=
      mul_nonneg hb'.le (Nat.cast_nonneg (k * L + j))
    have hg0 : beta0 ≤ r426_gamma beta0 b c (k * L + j) := by linarith
    have hcube : beta0 ^ 3 ≤ (r426_gamma beta0 b c (k * L + j)) ^ 3 :=
      r426_cube_mono h0.le hg0
    have hinv : (1 : ℝ) / (r426_gamma beta0 b c (k * L + j)) ^ 3
        ≤ 1 / beta0 ^ 3 :=
      one_div_le_one_div_of_le (pow_pos h0 3) hcube
    have hmass : (0 : ℝ) ≤ d i * (r i) ^ k :=
      mul_nonneg (hd i hi) (pow_nonneg (hr i hi) k)
    have hstep1 : (d i * (r i) ^ k)
        * (1 / (r426_gamma beta0 b c (k * L + j)) ^ 3)
        ≤ (d i * (r i) ^ k) * (1 / beta0 ^ 3) :=
      mul_le_mul_of_nonneg_left hinv hmass
    have hLhs : (d i * (r i) ^ k) / (r426_gamma beta0 b c (k * L + j)) ^ 3
        = (d i * (r i) ^ k) * (1 / (r426_gamma beta0 b c (k * L + j)) ^ 3) := by
      ring
    have hRhs : (d i / beta0 ^ 3) * (r i) ^ k
        = (d i * (r i) ^ k) * (1 / beta0 ^ 3) := by
      ring
    rw [hLhs, hRhs]
    exact hstep1
  have hB : ∑ i ∈ Finset.range n, ∑ _j ∈ Finset.range L,
      (d i / beta0 ^ 3) * (r i) ^ k
      = L * r426_osbook beta0 d r n k := by
    unfold r426_osbook
    rw [Finset.sum_congr rfl (fun i _ =>
      r426_sum_const L ((d i / beta0 ^ 3) * (r i) ^ k))]
    rw [Finset.sum_congr rfl (fun i _ =>
      mul_comm (L : ℝ) ((d i / beta0 ^ 3) * (r i) ^ k))]
    rw [← Finset.sum_mul, mul_comm]
  linarith [hA, hB]

theorem r426_reconstruction_mono (beta0 : ℝ) (d d' r r' : ℕ → ℝ) (n k : ℕ)
    (h0 : 0 < beta0)
    (hd : ∀ i ∈ Finset.range n, 0 ≤ d i)
    (hr : ∀ i ∈ Finset.range n, 0 ≤ r i)
    (hdd : ∀ i ∈ Finset.range n, d i ≤ d' i)
    (hrr : ∀ i ∈ Finset.range n, r i ≤ r' i) :
    r426_osbook beta0 d r n k ≤ r426_osbook beta0 d' r' n k := by
  unfold r426_osbook
  apply Finset.sum_le_sum
  intro i hi
  have h1 : d i * (r i) ^ k ≤ d' i * (r' i) ^ k :=
    mul_le_mul (hdd i hi) (r426_pow_le (hrr i hi) (hr i hi) k)
      (pow_nonneg (hr i hi) k) ((hd i hi).trans (hdd i hi))
  have h2 : (d i * (r i) ^ k) / beta0 ^ 3 ≤ (d' i * (r' i) ^ k) / beta0 ^ 3 :=
    div_le_div_of_nonneg_right h1 (pow_pos h0 3).le
  have hLhs : (d i / beta0 ^ 3) * (r i) ^ k = (d i * (r i) ^ k) / beta0 ^ 3 := by ring
  have hRhs : (d' i / beta0 ^ 3) * (r' i) ^ k = (d' i * (r' i) ^ k) / beta0 ^ 3 := by ring
  rw [hLhs, hRhs]
  exact h2

/-! ## §3 The certified window instance -/

theorem r426_su2_window (k : ℕ) :
    r426_osbook 6 (fun _ => (1 / 2 : ℝ))
        (fun i => if i = 0 then (1 / 4 : ℝ) else (1 / 8 : ℝ)) 2 k
      ≤ (1 / 4 : ℝ) ^ k * (1 / 216 : ℝ) := by
  have hd : ∀ i ∈ Finset.range 2, (0 : ℝ) ≤ (1 / 2 : ℝ) := by
    intro i _; norm_num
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
  have h := r426_cluster_bound 6 (fun _ => (1 / 2 : ℝ))
    (fun i => if i = 0 then (1 / 4 : ℝ) else (1 / 8 : ℝ)) 2 k (1 / 4 : ℝ)
    (by norm_num) hd hr hrD
  have h0 : r426_osbook 6 (fun _ => (1 / 2 : ℝ))
      (fun i => if i = 0 then (1 / 4 : ℝ) else (1 / 8 : ℝ)) 2 0
      = 1 / 216 := by
    unfold r426_osbook
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h0] at h
  exact h

end OSReconstruction
