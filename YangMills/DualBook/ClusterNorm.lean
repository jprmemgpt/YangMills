import Mathlib

/-!
# R430 — THE CLUSTER-NORM LIFT (Wall 5, stone 2; 245th module)

  Baseline: 75956d4 (R429 InfiniteHorizon green, 244/244, 0 warnings,
  8/8 notary clean on standard axioms only). Target: 245/245.

  1. RUNNING OBJECTS & HELPERS (§0–§1): `r430_book`, `r430_pval`,
     `r430_osip`, `r430_shift`, `r430_refl`, `r430_e0`, and
     self-contained shift/Gram helpers.
  2. THE LIFT & ITS FACES (§2): `r430_norm_pos`, `r430_cluster_norm`,
     `r430_rp_window`, `r430_book_recovered`.
  3. CERTIFIED SU(2) WINDOW (§3): `r430_window`, `r430_window_values`.
-/

namespace ClusterNorm

/-! ## §0 The running objects (self-contained) -/

noncomputable def r430_book (beta0 : ℝ) (d r : ℕ → ℝ) (n k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, (d i / beta0 ^ 3) * (r i) ^ k

noncomputable def r430_pval (r : ℕ → ℝ) (N : ℕ) (a : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, a k * (r i) ^ k

noncomputable def r430_osip (beta0 : ℝ) (d r : ℕ → ℝ) (n N : ℕ) (a b : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range n,
    (d i / beta0 ^ 3) * (r430_pval r N a i * r430_pval r N b i)

def r430_shift (m : ℕ) (a : ℕ → ℝ) : ℕ → ℝ :=
  fun j => if j < m then 0 else a (j - m)

def r430_refl (n : ℕ) (a : ℕ → ℝ) : ℕ → ℝ :=
  fun j => if j < n then a (n - 1 - j) else 0

def r430_e0 (k : ℕ) : ℝ := if k = 0 then 1 else 0

/-! ## §1 Private machinery -/

private theorem r430_sq_nonneg (x : ℝ) : 0 ≤ x * x := by
  rw [← pow_two x]
  exact sq_nonneg x

private theorem r430_pow_mono (k : ℕ) (x y : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≤ y) :
    x ^ k ≤ y ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, pow_succ]
      exact le_trans (mul_le_mul_of_nonneg_left hxy (pow_nonneg hx k))
        (mul_le_mul_of_nonneg_right ih hy)

private theorem r430_sum_shift (m K : ℕ) (g : ℕ → ℝ)
    (hg : ∀ j, j < m → g j = 0) :
    ∑ j ∈ Finset.range (m + K), g j = ∑ j ∈ Finset.range K, g (m + j) := by
  induction K with
  | zero =>
      rw [Nat.add_zero, Finset.sum_range_zero]
      exact Finset.sum_eq_zero (fun j hj => hg j (Finset.mem_range.mp hj))
  | succ K ih =>
      have hN : m + (K + 1) = (m + K) + 1 := by ring
      rw [hN, Finset.sum_range_succ, ih, Finset.sum_range_succ]

private theorem r430_pair (beta0 : ℝ) (d r : ℕ → ℝ) (N : ℕ) (a b : ℕ → ℝ) (i : ℕ) :
    (d i / beta0 ^ 3) * (r430_pval r N a i * r430_pval r N b i)
      = ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N,
          (d i / beta0 ^ 3) * (a k * b l * (r i) ^ (k + l)) := by
  unfold r430_pval
  rw [Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [pow_add]
  ring

private theorem r430_triple_swap (n N : ℕ) (F : ℕ → ℕ → ℕ → ℝ) :
    ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N, F i k l
      = ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N, ∑ i ∈ Finset.range n, F i k l := by
  rw [Finset.sum_comm (s := Finset.range n) (t := Finset.range N)]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

private theorem r430_gram (beta0 : ℝ) (d r : ℕ → ℝ) (n N : ℕ) (a b : ℕ → ℝ) :
    r430_osip beta0 d r n N a b
      = ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N,
          a k * b l * r430_book beta0 d r n (k + l) := by
  unfold r430_osip r430_book
  rw [Finset.sum_congr rfl (fun i _ => r430_pair beta0 d r N a b i),
    r430_triple_swap n N (fun i k l => (d i / beta0 ^ 3) * (a k * b l * (r i) ^ (k + l)))]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

private theorem r430_shift_pval (r : ℕ → ℝ) (m M : ℕ) (a : ℕ → ℝ) (i : ℕ) :
    r430_pval r (M + m) (r430_shift m a) i
      = (r i) ^ m * r430_pval r M a i := by
  unfold r430_pval r430_shift
  rw [Nat.add_comm M m,
    r430_sum_shift m M (fun j => (if j < m then 0 else a (j - m)) * (r i) ^ j)
      (fun j hj => by simp [hj]),
    Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hlt : ¬ (m + j < m) := by omega
  rw [ite_eq_right hlt, Nat.add_sub_cancel_left m j, pow_add]
  ring

private theorem r430_pval_one (r : ℕ → ℝ) (a : ℕ → ℝ) (i : ℕ) :
    r430_pval r 1 a i = a 0 := by
  unfold r430_pval
  rw [show (1 : ℕ) = 0 + 1 from rfl, Finset.sum_range_succ, Finset.sum_range_zero]
  simp

private theorem r430_unit_norm (beta0 : ℝ) (d r : ℕ → ℝ) (n : ℕ) :
    r430_osip beta0 d r n 1 r430_e0 r430_e0 = r430_book beta0 d r n 0 := by
  have hp : ∀ i, r430_pval r 1 r430_e0 i = 1 := by
    intro i
    rw [r430_pval_one, show r430_e0 0 = (1 : ℝ) from rfl]
  unfold r430_osip r430_book
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [hp i, pow_zero]
  ring

private theorem r430_shifted_unit_norm (beta0 : ℝ) (d r : ℕ → ℝ) (n m : ℕ) :
    r430_osip beta0 d r n (1 + m) (r430_shift m r430_e0) (r430_shift m r430_e0)
      = r430_book beta0 d r n (2 * m) := by
  have hp : ∀ i, r430_pval r (1 + m) (r430_shift m r430_e0) i = (r i) ^ m := by
    intro i
    rw [r430_shift_pval r m 1 r430_e0 i, r430_pval_one,
      show r430_e0 0 = (1 : ℝ) from rfl, mul_one]
  unfold r430_osip r430_book
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [hp i, two_mul, pow_add]

/-! ## §2 The publics — the lift and its faces -/

theorem r430_norm_pos (beta0 : ℝ) (d r : ℕ → ℝ) (n N : ℕ) (a : ℕ → ℝ)
    (h0 : 0 ≤ beta0) (hd : ∀ i ∈ Finset.range n, 0 ≤ d i) :
    0 ≤ r430_osip beta0 d r n N a a := by
  unfold r430_osip
  refine Finset.sum_nonneg (fun i hi => ?_)
  exact mul_nonneg (div_nonneg (hd i hi) (pow_nonneg h0 3))
    (r430_sq_nonneg (r430_pval r N a i))

theorem r430_cluster_norm (beta0 : ℝ) (d r : ℕ → ℝ) (n M m : ℕ) (a : ℕ → ℝ)
    (h0 : 0 ≤ beta0) (hd : ∀ i ∈ Finset.range n, 0 ≤ d i)
    (rmin rmax : ℝ) (hmin0 : 0 ≤ rmin)
    (hmin : ∀ i ∈ Finset.range n, rmin ≤ r i)
    (hmax : ∀ i ∈ Finset.range n, r i ≤ rmax) :
    rmin ^ (2 * m) * r430_osip beta0 d r n M a a
      ≤ r430_osip beta0 d r n (M + m) (r430_shift m a) (r430_shift m a)
      ∧ r430_osip beta0 d r n (M + m) (r430_shift m a) (r430_shift m a)
        ≤ rmax ^ (2 * m) * r430_osip beta0 d r n M a a := by
  have hw : ∀ i ∈ Finset.range n, 0 ≤ d i / beta0 ^ 3 := fun i hi =>
    div_nonneg (hd i hi) (pow_nonneg h0 3)
  have hrn : ∀ i ∈ Finset.range n, 0 ≤ r i := fun i hi =>
    le_trans hmin0 (hmin i hi)
  have hrm0 : ∀ i ∈ Finset.range n, 0 ≤ rmax := fun i hi =>
    le_trans (hrn i hi) (hmax i hi)
  have hshift : r430_osip beta0 d r n (M + m) (r430_shift m a) (r430_shift m a)
      = ∑ i ∈ Finset.range n,
          (d i / beta0 ^ 3) * ((r i) ^ (2 * m) * (r430_pval r M a i * r430_pval r M a i)) := by
    unfold r430_osip
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [r430_shift_pval r m M a i, two_mul, pow_add]
    ring
  constructor
  · have e : rmin ^ (2 * m) * r430_osip beta0 d r n M a a
        = ∑ i ∈ Finset.range n,
            (d i / beta0 ^ 3) * (rmin ^ (2 * m) * (r430_pval r M a i * r430_pval r M a i)) := by
      unfold r430_osip
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      ring
    rw [e, hshift]
    refine Finset.sum_le_sum (fun i hi => ?_)
    have hpow := r430_pow_mono (2 * m) rmin (r i) hmin0 (hrn i hi) (hmin i hi)
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hpow (r430_sq_nonneg _)) (hw i hi)
  · have e : rmax ^ (2 * m) * r430_osip beta0 d r n M a a
        = ∑ i ∈ Finset.range n,
            (d i / beta0 ^ 3) * (rmax ^ (2 * m) * (r430_pval r M a i * r430_pval r M a i)) := by
      unfold r430_osip
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      ring
    rw [e, hshift]
    refine Finset.sum_le_sum (fun i hi => ?_)
    have hpow := r430_pow_mono (2 * m) (r i) rmax (hrn i hi) (hrm0 i hi) (hmax i hi)
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hpow (r430_sq_nonneg _)) (hw i hi)

theorem r430_rp_window (beta0 : ℝ) (d r : ℕ → ℝ) (n : ℕ) (a : ℕ → ℝ)
    (h0 : 0 ≤ beta0) (hd : ∀ i ∈ Finset.range n, 0 ≤ d i) :
    0 ≤ ∑ j ∈ Finset.range n, ∑ l ∈ Finset.range n,
      r430_refl n a j * r430_refl n a l * r430_book beta0 d r n (j + l) := by
  rw [← r430_gram beta0 d r n n (r430_refl n a) (r430_refl n a)]
  exact r430_norm_pos beta0 d r n n (r430_refl n a) h0 hd

theorem r430_book_recovered (beta0 : ℝ) (d r : ℕ → ℝ) (n m : ℕ)
    (h0 : 0 ≤ beta0) (hd : ∀ i ∈ Finset.range n, 0 ≤ d i)
    (rmin rmax : ℝ) (hmin0 : 0 ≤ rmin)
    (hmin : ∀ i ∈ Finset.range n, rmin ≤ r i)
    (hmax : ∀ i ∈ Finset.range n, r i ≤ rmax) :
    rmin ^ (2 * m) * r430_book beta0 d r n 0 ≤ r430_book beta0 d r n (2 * m)
      ∧ r430_book beta0 d r n (2 * m) ≤ rmax ^ (2 * m) * r430_book beta0 d r n 0 := by
  have h := r430_cluster_norm beta0 d r n 1 m r430_e0 h0 hd rmin rmax hmin0 hmin hmax
  have e0 : r430_osip beta0 d r n 1 r430_e0 r430_e0 = r430_book beta0 d r n 0 :=
    r430_unit_norm beta0 d r n
  have e1 : r430_osip beta0 d r n (1 + m) (r430_shift m r430_e0) (r430_shift m r430_e0)
      = r430_book beta0 d r n (2 * m) := r430_shifted_unit_norm beta0 d r n m
  rw [e0, e1] at h
  exact h

/-! ## §3 The certified window instance -/

theorem r430_window_values :
    r430_osip 6 (fun _ => (1 / 2 : ℝ))
        (fun i => if i = 0 then (1 / 4 : ℝ) else (1 / 8 : ℝ)) 2 1 r430_e0 r430_e0 = 1 / 216
      ∧ r430_osip 6 (fun _ => (1 / 2 : ℝ))
        (fun i => if i = 0 then (1 / 4 : ℝ) else (1 / 8 : ℝ)) 2 (1 + 1)
        (r430_shift 1 r430_e0) (r430_shift 1 r430_e0) = 5 / 27648 := by
  constructor
  · rw [r430_unit_norm]
    unfold r430_book
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  · rw [r430_shifted_unit_norm, show (2 : ℕ) * 1 = 2 from rfl]
    unfold r430_book
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num

theorem r430_window :
    (1 / 8 : ℝ) ^ 2 * r430_osip 6 (fun _ => (1 / 2 : ℝ))
        (fun i => if i = 0 then (1 / 4 : ℝ) else (1 / 8 : ℝ)) 2 1 r430_e0 r430_e0
      ≤ r430_osip 6 (fun _ => (1 / 2 : ℝ))
        (fun i => if i = 0 then (1 / 4 : ℝ) else (1 / 8 : ℝ)) 2 (1 + 1)
        (r430_shift 1 r430_e0) (r430_shift 1 r430_e0)
      ∧ r430_osip 6 (fun _ => (1 / 2 : ℝ))
        (fun i => if i = 0 then (1 / 4 : ℝ) else (1 / 8 : ℝ)) 2 (1 + 1)
        (r430_shift 1 r430_e0) (r430_shift 1 r430_e0)
        ≤ (1 / 4 : ℝ) ^ 2 * r430_osip 6 (fun _ => (1 / 2 : ℝ))
        (fun i => if i = 0 then (1 / 4 : ℝ) else (1 / 8 : ℝ)) 2 1 r430_e0 r430_e0 := by
  have h0 : (0 : ℝ) ≤ 6 := by norm_num
  have hd : ∀ i ∈ Finset.range 2, 0 ≤ (1 / 2 : ℝ) := by
    intro _ _
    norm_num
  have hmin0 : (0 : ℝ) ≤ 1 / 8 := by norm_num
  have hmin : ∀ i ∈ Finset.range 2, (1 / 8 : ℝ)
      ≤ (fun i => if i = 0 then (1 / 4 : ℝ) else (1 / 8 : ℝ)) i := by
    intro i hi
    have hi2 : i < 2 := Finset.mem_range.mp hi
    have hc : i = 0 ∨ i = 1 := by omega
    rcases hc with rfl | rfl <;> norm_num
  have hmax : ∀ i ∈ Finset.range 2, (fun i => if i = 0 then (1 / 4 : ℝ) else (1 / 8 : ℝ)) i
      ≤ (1 / 4 : ℝ) := by
    intro i hi
    have hi2 : i < 2 := Finset.mem_range.mp hi
    have hc : i = 0 ∨ i = 1 := by omega
    rcases hc with rfl | rfl <;> norm_num
  have h := r430_cluster_norm 6 (fun _ => (1 / 2 : ℝ))
    (fun i => if i = 0 then (1 / 4 : ℝ) else (1 / 8 : ℝ)) 2 1 1 r430_e0 h0 hd
    (1 / 8 : ℝ) (1 / 4 : ℝ) hmin0 hmin hmax
  simpa only [show (2 : ℕ) * 1 = 2 from rfl] using h

end ClusterNorm
