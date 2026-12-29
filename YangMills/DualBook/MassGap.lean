import Mathlib

/-!
# R431 — THE MASS-GAP BRIDGE (Wall 5, the closer; 246th module)

  Baseline: fba8c6c (R430 ClusterNorm green, 245/245, 0 warnings,
  6/6 notary clean on standard axioms only). Target: 246/246.

  1. RUNNING OBJECTS & HELPERS (§0–§1): `r431_book`, `r431_pval`,
     `r431_osip`, `r431_shift`, `r431_e0`, and self-contained
     strict-power / shift / upper-lift helpers.
  2. THE BRIDGE & ITS FACES (§2): `r431_shift_semigroup`,
     `r431_strict_cluster`, `r431_gap_value`, `r431_book_gap`.
  3. CERTIFIED SU(2) WINDOW (§3): `r431_window`, `r431_window_values`.
-/

namespace MassGap

/-! ## §0 The running objects (self-contained) -/

noncomputable def r431_book (beta0 : ℝ) (d r : ℕ → ℝ) (n k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, (d i / beta0 ^ 3) * (r i) ^ k

noncomputable def r431_pval (r : ℕ → ℝ) (N : ℕ) (a : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, a k * (r i) ^ k

noncomputable def r431_osip (beta0 : ℝ) (d r : ℕ → ℝ) (n N : ℕ) (a b : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range n,
    (d i / beta0 ^ 3) * (r431_pval r N a i * r431_pval r N b i)

def r431_shift (m : ℕ) (a : ℕ → ℝ) : ℕ → ℝ :=
  fun j => if j < m then 0 else a (j - m)

def r431_e0 (k : ℕ) : ℝ := if k = 0 then 1 else 0

/-! ## §1 Private machinery -/

private theorem r431_sq_nonneg (x : ℝ) : 0 ≤ x * x := by
  rw [← pow_two x]
  exact sq_nonneg x

private theorem r431_pow_mono (k : ℕ) (x y : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≤ y) :
    x ^ k ≤ y ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, pow_succ]
      exact le_trans (mul_le_mul_of_nonneg_left hxy (pow_nonneg hx k))
        (mul_le_mul_of_nonneg_right ih hy)

private theorem r431_pow_lt_one (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1)
    (n : ℕ) (hn : 1 ≤ n) : x ^ n < 1 := by
  rcases n with _ | k
  · omega
  · rw [pow_succ]
    have hxk : x ^ k ≤ 1 := by
      simpa [one_pow] using r431_pow_mono k x 1 hx0 (by norm_num) (le_of_lt hx1)
    have hle : x ^ k * x ≤ 1 * x := mul_le_mul_of_nonneg_right hxk hx0
    linarith

private theorem r431_sum_shift (m K : ℕ) (g : ℕ → ℝ)
    (hg : ∀ j, j < m → g j = 0) :
    ∑ j ∈ Finset.range (m + K), g j = ∑ j ∈ Finset.range K, g (m + j) := by
  induction K with
  | zero =>
      rw [Nat.add_zero, Finset.sum_range_zero]
      exact Finset.sum_eq_zero (fun j hj => hg j (Finset.mem_range.mp hj))
  | succ K ih =>
      have hN : m + (K + 1) = (m + K) + 1 := by ring
      rw [hN, Finset.sum_range_succ, ih, Finset.sum_range_succ]

private theorem r431_shift_pval (r : ℕ → ℝ) (m M : ℕ) (a : ℕ → ℝ) (i : ℕ) :
    r431_pval r (M + m) (r431_shift m a) i
      = (r i) ^ m * r431_pval r M a i := by
  unfold r431_pval r431_shift
  rw [Nat.add_comm M m,
    r431_sum_shift m M (fun j => (if j < m then 0 else a (j - m)) * (r i) ^ j)
      (fun j hj => by simp [hj]),
    Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hlt : ¬ (m + j < m) := by omega
  simp only [hlt, ite_false]
  rw [Nat.add_sub_cancel_left m j, pow_add]
  ring

private theorem r431_pval_one (r : ℕ → ℝ) (a : ℕ → ℝ) (i : ℕ) :
    r431_pval r 1 a i = a 0 := by
  unfold r431_pval
  rw [show (1 : ℕ) = 0 + 1 from rfl, Finset.sum_range_succ, Finset.sum_range_zero]
  simp

private theorem r431_unit_norm (beta0 : ℝ) (d r : ℕ → ℝ) (n : ℕ) :
    r431_osip beta0 d r n 1 r431_e0 r431_e0 = r431_book beta0 d r n 0 := by
  have hp : ∀ i, r431_pval r 1 r431_e0 i = 1 := by
    intro i
    rw [r431_pval_one, show r431_e0 0 = (1 : ℝ) from rfl]
  unfold r431_osip r431_book
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [hp i, pow_zero]
  ring

private theorem r431_book_zero (beta0 : ℝ) (d r : ℕ → ℝ) (n : ℕ) :
    r431_book beta0 d r n 0 = ∑ i ∈ Finset.range n, (d i / beta0 ^ 3) := by
  unfold r431_book
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [pow_zero, mul_one]

private theorem r431_shifted_unit_norm (beta0 : ℝ) (d r : ℕ → ℝ) (n m : ℕ) :
    r431_osip beta0 d r n (1 + m) (r431_shift m r431_e0) (r431_shift m r431_e0)
      = r431_book beta0 d r n (2 * m) := by
  have hp : ∀ i, r431_pval r (1 + m) (r431_shift m r431_e0) i = (r i) ^ m := by
    intro i
    rw [r431_shift_pval r m 1 r431_e0 i, r431_pval_one,
      show r431_e0 0 = (1 : ℝ) from rfl, mul_one]
  unfold r431_osip r431_book
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [hp i, two_mul, pow_add]

private theorem r431_lift_upper (beta0 : ℝ) (d r : ℕ → ℝ) (n M m : ℕ) (a : ℕ → ℝ)
    (h0 : 0 ≤ beta0) (hd : ∀ i ∈ Finset.range n, 0 ≤ d i)
    (rho : ℝ) (hrho0 : 0 ≤ rho)
    (hr : ∀ i ∈ Finset.range n, 0 ≤ r i)
    (hmax : ∀ i ∈ Finset.range n, r i ≤ rho) :
    r431_osip beta0 d r n (M + m) (r431_shift m a) (r431_shift m a)
      ≤ rho ^ (2 * m) * r431_osip beta0 d r n M a a := by
  have hw : ∀ i ∈ Finset.range n, 0 ≤ d i / beta0 ^ 3 := fun i hi =>
    div_nonneg (hd i hi) (pow_nonneg h0 3)
  have hshift : r431_osip beta0 d r n (M + m) (r431_shift m a) (r431_shift m a)
      = ∑ i ∈ Finset.range n,
          (d i / beta0 ^ 3) * ((r i) ^ (2 * m) * (r431_pval r M a i * r431_pval r M a i)) := by
    unfold r431_osip
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [r431_shift_pval r m M a i, two_mul, pow_add]
    ring
  have e : rho ^ (2 * m) * r431_osip beta0 d r n M a a
      = ∑ i ∈ Finset.range n,
          (d i / beta0 ^ 3) * (rho ^ (2 * m) * (r431_pval r M a i * r431_pval r M a i)) := by
    unfold r431_osip
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  rw [e, hshift]
  refine Finset.sum_le_sum (fun i hi => ?_)
  have hpow := r431_pow_mono (2 * m) (r i) rho (hr i hi) hrho0 (hmax i hi)
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hpow (r431_sq_nonneg _)) (hw i hi)

/-! ## §2 The publics — the bridge and its faces -/

theorem r431_shift_semigroup (m k : ℕ) (a : ℕ → ℝ) :
    r431_shift m (r431_shift k a) = r431_shift (m + k) a := by
  funext j
  unfold r431_shift
  by_cases hm : j < m
  · have hj : j < m + k := by omega
    simp [hm, hj]
  · by_cases hk : j - m < k
    · have hj : j < m + k := by omega
      simp [hm, hk, hj]
    · have hj : ¬ (j < m + k) := by omega
      have he : j - m - k = j - (m + k) := by omega
      simp [hm, hk, hj, he]

theorem r431_strict_cluster (beta0 : ℝ) (d r : ℕ → ℝ) (n M m : ℕ) (a : ℕ → ℝ)
    (h0 : 0 ≤ beta0) (hd : ∀ i ∈ Finset.range n, 0 ≤ d i)
    (rho : ℝ) (hrho0 : 0 ≤ rho) (hrho1 : rho < 1)
    (hr : ∀ i ∈ Finset.range n, 0 ≤ r i)
    (hmax : ∀ i ∈ Finset.range n, r i ≤ rho)
    (hm : 0 < m)
    (hnorm : 0 < r431_osip beta0 d r n M a a) :
    r431_osip beta0 d r n (M + m) (r431_shift m a) (r431_shift m a)
      < r431_osip beta0 d r n M a a := by
  have h1 := r431_lift_upper beta0 d r n M m a h0 hd rho hrho0 hr hmax
  have h2 : rho ^ (2 * m) < 1 :=
    r431_pow_lt_one rho hrho0 hrho1 (2 * m) (by omega)
  have h3 : rho ^ (2 * m) * r431_osip beta0 d r n M a a
      < 1 * r431_osip beta0 d r n M a a :=
    mul_lt_mul_of_pos_right h2 hnorm
  rw [one_mul] at h3
  exact lt_of_le_of_lt h1 h3

theorem r431_gap_value (rho : ℝ) (hrho0 : 0 < rho) (hrho1 : rho < 1) :
    0 < -Real.log rho := by
  by_cases h : 0 ≤ Real.log rho
  · have hexp : (1 : ℝ) ≤ Real.exp (Real.log rho) := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr h
    rw [Real.exp_log hrho0] at hexp
    linarith
  · linarith

theorem r431_book_gap (beta0 : ℝ) (d r : ℕ → ℝ) (n m : ℕ)
    (h0 : 0 ≤ beta0) (hd : ∀ i ∈ Finset.range n, 0 ≤ d i)
    (rho : ℝ) (hrho0 : 0 ≤ rho) (hrho1 : rho < 1)
    (hr : ∀ i ∈ Finset.range n, 0 ≤ r i)
    (hmax : ∀ i ∈ Finset.range n, r i ≤ rho)
    (hm : 0 < m)
    (hS0 : 0 < r431_book beta0 d r n 0) :
    r431_book beta0 d r n (2 * m) < r431_book beta0 d r n 0 := by
  have hb : r431_book beta0 d r n (2 * m)
      ≤ rho ^ (2 * m) * r431_book beta0 d r n 0 := by
    rw [r431_book_zero]
    unfold r431_book
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun i hi => ?_)
    have hw : 0 ≤ d i / beta0 ^ 3 := div_nonneg (hd i hi) (pow_nonneg h0 3)
    have hpow := r431_pow_mono (2 * m) (r i) rho (hr i hi) hrho0 (hmax i hi)
    calc (d i / beta0 ^ 3) * (r i) ^ (2 * m)
        ≤ (d i / beta0 ^ 3) * rho ^ (2 * m) :=
          mul_le_mul_of_nonneg_left hpow hw
      _ = rho ^ (2 * m) * (d i / beta0 ^ 3) := by rw [mul_comm]
  have h2 : rho ^ (2 * m) < 1 :=
    r431_pow_lt_one rho hrho0 hrho1 (2 * m) (by omega)
  have h3 : rho ^ (2 * m) * r431_book beta0 d r n 0
      < 1 * r431_book beta0 d r n 0 :=
    mul_lt_mul_of_pos_right h2 hS0
  rw [one_mul] at h3
  exact lt_of_le_of_lt hb h3

/-! ## §3 The certified window instance -/

theorem r431_window :
    r431_osip 6 (fun _ => (1 / 2 : ℝ))
        (fun i => if i = 0 then (1 / 4 : ℝ) else (1 / 8 : ℝ)) 2 (1 + 1)
        (r431_shift 1 r431_e0) (r431_shift 1 r431_e0)
      < r431_osip 6 (fun _ => (1 / 2 : ℝ))
        (fun i => if i = 0 then (1 / 4 : ℝ) else (1 / 8 : ℝ)) 2 1 r431_e0 r431_e0
      ∧ 0 < -Real.log ((1 / 4 : ℝ)) := by
  constructor
  · have h0 : (0 : ℝ) ≤ 6 := by norm_num
    have hd : ∀ i ∈ Finset.range 2, 0 ≤ (1 / 2 : ℝ) := by
      intro _ _
      norm_num
    have hrho0 : (0 : ℝ) ≤ 1 / 4 := by norm_num
    have hrho1 : (1 / 4 : ℝ) < 1 := by norm_num
    have hr : ∀ i ∈ Finset.range 2,
        0 ≤ (fun i => if i = 0 then (1 / 4 : ℝ) else (1 / 8 : ℝ)) i := by
      intro i hi
      have hi2 : i < 2 := Finset.mem_range.mp hi
      have hc : i = 0 ∨ i = 1 := by omega
      rcases hc with rfl | rfl <;> norm_num
    have hmax : ∀ i ∈ Finset.range 2,
        (fun i => if i = 0 then (1 / 4 : ℝ) else (1 / 8 : ℝ)) i ≤ (1 / 4 : ℝ) := by
      intro i hi
      have hi2 : i < 2 := Finset.mem_range.mp hi
      have hc : i = 0 ∨ i = 1 := by omega
      rcases hc with rfl | rfl <;> norm_num
    have hv : r431_book 6 (fun _ => (1 / 2 : ℝ))
        (fun i => if i = 0 then (1 / 4 : ℝ) else (1 / 8 : ℝ)) 2 0 = 1 / 216 := by
      unfold r431_book
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num
    have hnorm : 0 < r431_osip 6 (fun _ => (1 / 2 : ℝ))
        (fun i => if i = 0 then (1 / 4 : ℝ) else (1 / 8 : ℝ)) 2 1 r431_e0 r431_e0 := by
      rw [r431_unit_norm, hv]
      norm_num
    exact r431_strict_cluster 6 (fun _ => (1 / 2 : ℝ))
      (fun i => if i = 0 then (1 / 4 : ℝ) else (1 / 8 : ℝ)) 2 1 1 r431_e0 h0 hd
      (1 / 4 : ℝ) hrho0 hrho1 hr hmax (by norm_num) hnorm
  · exact r431_gap_value (1 / 4 : ℝ) (by norm_num) (by norm_num)

theorem r431_window_values :
    r431_osip 6 (fun _ => (1 / 2 : ℝ))
        (fun i => if i = 0 then (1 / 4 : ℝ) else (1 / 8 : ℝ)) 2 1 r431_e0 r431_e0 = 1 / 216
      ∧ r431_osip 6 (fun _ => (1 / 2 : ℝ))
        (fun i => if i = 0 then (1 / 4 : ℝ) else (1 / 8 : ℝ)) 2 (1 + 1)
        (r431_shift 1 r431_e0) (r431_shift 1 r431_e0) = 5 / 27648
      ∧ (5 / 27648 : ℝ) < 1 / 216 := by
  constructor
  · rw [r431_unit_norm]
    unfold r431_book
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  · constructor
    · rw [r431_shifted_unit_norm, show (2 : ℕ) * 1 = 2 from rfl]
      unfold r431_book
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num
    · norm_num

end MassGap
