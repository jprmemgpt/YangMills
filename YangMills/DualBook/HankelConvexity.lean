import Mathlib

/-!
# R427 — THE HANKEL LOG-CONVEXITY (Wall 4, the second stone; 242nd module)

  Baseline: b0661ab (R426 OSReconstruction green, 241/241, 0 warnings,
  7/7 notary clean on standard axioms only). Target: 242/242.

  1. RUNNING OBJECT & HELPERS (§0–§1): `r427_osbook`, `r427_termwise_zero`,
     `r427_gram2`.
  2. GENERAL LAWS (§2): `r427_cs_sum`, `r427_hankel_log_convex`.
  3. CERTIFIED SU(2) WINDOW (§3): `r427_window_s0`, `r427_window_s1`,
     `r427_window_s2`, `r427_window_hankel`.
-/

namespace HankelConvexity

/-! ## §0 The running object (self-contained) -/

noncomputable def r427_osbook (beta0 : ℝ) (d r : ℕ → ℝ) (n k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, (d i / beta0 ^ 3) * (r i) ^ k

/-! ## §1 Private machinery -/

private theorem r427_termwise_zero (n : ℕ) (x : ℕ → ℝ)
    (hx : ∀ i ∈ Finset.range n, 0 ≤ x i)
    (h : ∑ i ∈ Finset.range n, x i = 0) :
    ∀ i ∈ Finset.range n, x i = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg hx).mp h

private theorem r427_gram2 (beta0 : ℝ) (d r : ℕ → ℝ) (n m : ℕ) (t : ℝ) :
    ∑ i ∈ Finset.range n, (d i / beta0 ^ 3) * (r i) ^ m * (t + r i) ^ 2
      = r427_osbook beta0 d r n m * t ^ 2
          + 2 * t * r427_osbook beta0 d r n (m + 1)
          + r427_osbook beta0 d r n (m + 2) := by
  unfold r427_osbook
  have hpt : ∀ i ∈ Finset.range n,
      (d i / beta0 ^ 3) * (r i) ^ m * (t + r i) ^ 2
      = (d i / beta0 ^ 3) * (r i) ^ m * t ^ 2
          + 2 * t * ((d i / beta0 ^ 3) * (r i) ^ (m + 1))
          + (d i / beta0 ^ 3) * (r i) ^ (m + 2) := by
    intro i _
    have h1 : (r i) ^ (m + 1) = (r i) ^ m * r i := pow_succ (r i) m
    have h2 : (r i) ^ (m + 2) = (r i) ^ m * (r i * r i) := by
      rw [pow_succ, pow_succ]; ring
    rw [h1, h2]; ring
  rw [Finset.sum_congr rfl (fun i hi => hpt i hi),
      Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum]

/-! ## §2 The publics -/

theorem r427_cs_sum (f g : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, f i * g i) ^ 2
      ≤ (∑ i ∈ Finset.range n, (f i) ^ 2)
          * (∑ i ∈ Finset.range n, (g i) ^ 2) := by
  set A := ∑ i ∈ Finset.range n, (f i) ^ 2 with hA
  set B := ∑ i ∈ Finset.range n, f i * g i with hB
  set C := ∑ i ∈ Finset.range n, (g i) ^ 2 with hC
  have hC0 : (0 : ℝ) ≤ C := Finset.sum_nonneg (fun i _ => sq_nonneg (g i))
  have hq : ∀ t : ℝ, ∑ i ∈ Finset.range n, (f i + t * g i) ^ 2
      = A + 2 * t * B + t ^ 2 * C := by
    intro t
    have hpt : ∀ i ∈ Finset.range n,
        (f i + t * g i) ^ 2
        = (f i) ^ 2 + 2 * t * (f i * g i) + t ^ 2 * (g i) ^ 2 := by
      intro i _; ring
    rw [Finset.sum_congr rfl (fun i hi => hpt i hi),
        Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← hA, ← hB, ← hC]
  rcases eq_or_lt_of_le hC0 with hCe | hCl
  · have hg2 : ∀ i ∈ Finset.range n, (g i) ^ 2 = 0 := by
      have hsum : ∑ i ∈ Finset.range n, (g i) ^ 2 = 0 := by
        rw [← hC, ← hCe]
      exact r427_termwise_zero n (fun i => (g i) ^ 2)
        (fun i _ => sq_nonneg (g i)) hsum
    have hg0 : ∀ i ∈ Finset.range n, g i = 0 := by
      intro i hi
      exact sq_eq_zero_iff.mp (hg2 i hi)
    have hB0 : B = 0 := by
      rw [hB, Finset.sum_congr rfl (fun i hi => by
        rw [hg0 i hi, mul_zero])]
      simp
    rw [hB0, ← hCe]
    norm_num
  · have ht := hq (-(B / C))
    have hnn : (0 : ℝ) ≤ A + 2 * (-(B / C)) * B + (-(B / C)) ^ 2 * C := by
      rw [← ht]
      exact Finset.sum_nonneg
        (fun i _ => sq_nonneg (f i + (-(B / C)) * g i))
    have hkey : C * (A + 2 * (-(B / C)) * B + (-(B / C)) ^ 2 * C)
        = A * C - B ^ 2 := by
      field_simp [hCl.ne']
      ring
    have hfin : (0 : ℝ) ≤ A * C - B ^ 2 := by
      rw [← hkey]; exact mul_nonneg hCl.le hnn
    linarith

theorem r427_hankel_log_convex (beta0 : ℝ) (d r : ℕ → ℝ) (n m : ℕ)
    (h0 : 0 < beta0) (hd : ∀ i ∈ Finset.range n, 0 ≤ d i)
    (hr : ∀ i ∈ Finset.range n, 0 ≤ r i) :
    (r427_osbook beta0 d r n (m + 1)) ^ 2
      ≤ r427_osbook beta0 d r n m * r427_osbook beta0 d r n (m + 2) := by
  set A := r427_osbook beta0 d r n m with hA
  set B := r427_osbook beta0 d r n (m + 1) with hB
  set C := r427_osbook beta0 d r n (m + 2) with hC
  have hA0 : (0 : ℝ) ≤ A := by
    rw [hA]
    unfold r427_osbook
    exact Finset.sum_nonneg (fun i hi =>
      mul_nonneg (div_nonneg (hd i hi) (pow_nonneg h0.le 3))
        (pow_nonneg (hr i hi) m))
  have hnonneg : ∀ t : ℝ, (0 : ℝ) ≤ A * t ^ 2 + 2 * B * t + C := by
    intro t
    have hEq : A * t ^ 2 + 2 * B * t + C
        = ∑ i ∈ Finset.range n,
            (d i / beta0 ^ 3) * (r i) ^ m * (t + r i) ^ 2 := by
      rw [r427_gram2 beta0 d r n m t, hA, hB, hC]
      ring
    rw [hEq]
    exact Finset.sum_nonneg (fun i hi =>
      mul_nonneg (mul_nonneg
        (div_nonneg (hd i hi) (pow_nonneg h0.le 3))
        (pow_nonneg (hr i hi) m)) (sq_nonneg (t + r i)))
  rcases eq_or_lt_of_le hA0 with hAe | hAl
  · have hsum : ∑ i ∈ Finset.range n, (d i / beta0 ^ 3) * (r i) ^ m
        = 0 := by
      have hAeq : r427_osbook beta0 d r n m = 0 := by rw [← hA, ← hAe]
      unfold r427_osbook at hAeq
      exact hAeq
    have hterm : ∀ i ∈ Finset.range n,
        (d i / beta0 ^ 3) * (r i) ^ m = 0 :=
      r427_termwise_zero n (fun i => (d i / beta0 ^ 3) * (r i) ^ m)
        (fun i hi =>
          mul_nonneg (div_nonneg (hd i hi) (pow_nonneg h0.le 3))
            (pow_nonneg (hr i hi) m)) hsum
    have hB0 : B = 0 := by
      rw [hB]
      unfold r427_osbook
      apply Finset.sum_eq_zero
      intro i hi
      rw [pow_succ (r i) m, ← mul_assoc, hterm i hi, zero_mul]
    rw [hB0, ← hAe]
    norm_num
  · have ht := hnonneg (-(B / A))
    have hkey : A * (A * (-(B / A)) ^ 2 + 2 * B * (-(B / A)) + C)
        = A * C - B ^ 2 := by
      field_simp [hAl.ne']
      ring
    have hfin : (0 : ℝ) ≤ A * C - B ^ 2 := by
      rw [← hkey]; exact mul_nonneg hAl.le ht
    linarith

/-! ## §3 The certified window instance -/

theorem r427_window_s0 :
    r427_osbook 6 (fun _ => (1 / 2 : ℝ))
      (fun i => if i = 0 then (1 / 4 : ℝ) else (1 / 8 : ℝ)) 2 0
      = 1 / 216 := by
  unfold r427_osbook
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

theorem r427_window_s1 :
    r427_osbook 6 (fun _ => (1 / 2 : ℝ))
      (fun i => if i = 0 then (1 / 4 : ℝ) else (1 / 8 : ℝ)) 2 1
      = 1 / 1152 := by
  unfold r427_osbook
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

theorem r427_window_s2 :
    r427_osbook 6 (fun _ => (1 / 2 : ℝ))
      (fun i => if i = 0 then (1 / 4 : ℝ) else (1 / 8 : ℝ)) 2 2
      = 5 / 27648 := by
  unfold r427_osbook
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

theorem r427_window_hankel :
    (r427_osbook 6 (fun _ => (1 / 2 : ℝ))
        (fun i => if i = 0 then (1 / 4 : ℝ) else (1 / 8 : ℝ)) 2 1) ^ 2
      ≤ r427_osbook 6 (fun _ => (1 / 2 : ℝ))
          (fun i => if i = 0 then (1 / 4 : ℝ) else (1 / 8 : ℝ)) 2 0
        * r427_osbook 6 (fun _ => (1 / 2 : ℝ))
            (fun i => if i = 0 then (1 / 4 : ℝ) else (1 / 8 : ℝ)) 2 2 := by
  have hd : ∀ i ∈ Finset.range 2, (0 : ℝ) ≤ (1 / 2 : ℝ) := by
    intro i _; norm_num
  have hr : ∀ i ∈ Finset.range 2,
      (0 : ℝ) ≤ if i = 0 then (1 / 4 : ℝ) else (1 / 8 : ℝ) := by
    intro i _
    cases i with
    | zero => norm_num
    | succ i' => simp only [Nat.succ_ne_zero, ite_false]; norm_num
  exact r427_hankel_log_convex 6 (fun _ => (1 / 2 : ℝ))
    (fun i => if i = 0 then (1 / 4 : ℝ) else (1 / 8 : ℝ)) 2 0
    (by norm_num) hd hr

end HankelConvexity
