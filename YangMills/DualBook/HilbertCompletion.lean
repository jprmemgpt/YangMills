import Mathlib

/-!
# R428 — THE HILBERT-SPACE COMPLETION (Wall 4, the third stone; 243rd module)

  Baseline: c49ba29 (R427 HankelConvexity green, 242/242, 0 warnings,
  6/6 notary clean on standard axioms only). Target: 243/243.

  1. RUNNING OBJECTS & HELPERS (§0–§1): `r428_osbook`, `r428_pval`,
     `r428_osip`, `r428_mono`, `r428_termwise_zero`, `r428_pval_mono`,
     `r428_qform`.
  2. PRE-HILBERT GATES (§2): `r428_os_psd`, `r428_os_cs`, `r428_os_null`,
     `r428_gram_monomial`.
  3. CERTIFIED SU(2) WINDOW KÄLLÉN-LEHMANN DENSITY (§3): `r428_kl_window`,
     `r428_kl_mass`.
-/

namespace HilbertCompletion

/-! ## §0 The running objects (self-contained) -/

noncomputable def r428_osbook (beta0 : ℝ) (d r : ℕ → ℝ) (n k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, (d i / beta0 ^ 3) * (r i) ^ k

noncomputable def r428_pval (r : ℕ → ℝ) (N : ℕ) (a : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, a k * (r i) ^ k

noncomputable def r428_osip (beta0 : ℝ) (d r : ℕ → ℝ) (n N : ℕ) (a b : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range n,
    (d i / beta0 ^ 3) * (r428_pval r N a i * r428_pval r N b i)

def r428_mono (k : ℕ) : ℕ → ℝ :=
  fun j => if j = k then 1 else 0

/-! ## §1 Private machinery -/

private theorem r428_termwise_zero (n : ℕ) (x : ℕ → ℝ)
    (hx : ∀ i ∈ Finset.range n, 0 ≤ x i)
    (h : ∑ i ∈ Finset.range n, x i = 0) :
    ∀ i ∈ Finset.range n, x i = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg hx).mp h

private theorem r428_pval_mono (r : ℕ → ℝ) (N k : ℕ) (hk : k < N) (i : ℕ) :
    r428_pval r N (r428_mono k) i = (r i) ^ k := by
  unfold r428_pval r428_mono
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    simp [hj]
  · intro h
    exact absurd (Finset.mem_range.mpr hk) h

private theorem r428_qform (beta0 : ℝ) (d r : ℕ → ℝ) (n N : ℕ)
    (a b : ℕ → ℝ) (t : ℝ) :
    ∑ i ∈ Finset.range n,
      (d i / beta0 ^ 3) * (r428_pval r N a i + t * r428_pval r N b i) ^ 2
    = r428_osip beta0 d r n N a a + 2 * t * r428_osip beta0 d r n N a b
        + t ^ 2 * r428_osip beta0 d r n N b b := by
  have hpt : ∀ i ∈ Finset.range n,
      (d i / beta0 ^ 3) * (r428_pval r N a i + t * r428_pval r N b i) ^ 2
      = (d i / beta0 ^ 3) * (r428_pval r N a i * r428_pval r N a i)
          + (2 * t) * ((d i / beta0 ^ 3)
              * (r428_pval r N a i * r428_pval r N b i))
          + (t ^ 2) * ((d i / beta0 ^ 3)
              * (r428_pval r N b i * r428_pval r N b i)) := by
    intro i _; ring
  unfold r428_osip
  rw [Finset.sum_congr rfl (fun i hi => hpt i hi),
      Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]

/-! ## §2 The publics -/

theorem r428_os_psd (beta0 : ℝ) (d r : ℕ → ℝ) (n N : ℕ) (a : ℕ → ℝ)
    (h0 : 0 < beta0) (hd : ∀ i ∈ Finset.range n, 0 ≤ d i) :
    (0 : ℝ) ≤ r428_osip beta0 d r n N a a := by
  unfold r428_osip
  exact Finset.sum_nonneg (fun i hi =>
    mul_nonneg (div_nonneg (hd i hi) (pow_nonneg h0.le 3))
      (mul_self_nonneg (r428_pval r N a i)))

theorem r428_os_cs (beta0 : ℝ) (d r : ℕ → ℝ) (n N : ℕ) (a b : ℕ → ℝ)
    (h0 : 0 < beta0) (hd : ∀ i ∈ Finset.range n, 0 ≤ d i) :
    (r428_osip beta0 d r n N a b) ^ 2
      ≤ r428_osip beta0 d r n N a a * r428_osip beta0 d r n N b b := by
  set A := r428_osip beta0 d r n N a a with hA
  set B := r428_osip beta0 d r n N a b with hB
  set C := r428_osip beta0 d r n N b b with hC
  have hC0 : (0 : ℝ) ≤ C := by
    rw [hC]
    exact r428_os_psd beta0 d r n N b h0 hd
  rcases eq_or_lt_of_le hC0 with hCe | hCl
  · have hCz : C = 0 := hCe.symm
    rw [hC] at hCe
    unfold r428_osip at hCe
    have hsum : ∑ i ∈ Finset.range n,
        (d i / beta0 ^ 3) * (r428_pval r N b i * r428_pval r N b i)
        = 0 := hCe.symm
    have hterm : ∀ i ∈ Finset.range n,
        (d i / beta0 ^ 3) * (r428_pval r N b i * r428_pval r N b i) = 0 :=
      r428_termwise_zero n
        (fun i => (d i / beta0 ^ 3) * (r428_pval r N b i * r428_pval r N b i))
        (fun i hi => mul_nonneg (div_nonneg (hd i hi) (pow_nonneg h0.le 3))
          (mul_self_nonneg (r428_pval r N b i)))
        hsum
    have hbp : ∀ i ∈ Finset.range n,
        (d i / beta0 ^ 3) * r428_pval r N b i = 0 := by
      intro i hi
      rcases mul_eq_zero.mp (hterm i hi) with hw | hsq
      · rw [hw, zero_mul]
      · have hb0 := (mul_eq_zero.mp hsq).elim id id
        rw [hb0, mul_zero]
    have hB0 : B = 0 := by
      rw [hB]
      unfold r428_osip
      apply Finset.sum_eq_zero
      intro i hi
      have hz : (d i / beta0 ^ 3) * (r428_pval r N a i * r428_pval r N b i)
          = r428_pval r N a i * ((d i / beta0 ^ 3) * r428_pval r N b i) := by
        ring
      rw [hz, hbp i hi, mul_zero]
    rw [hB0, hCz]
    norm_num
  · have hq := r428_qform beta0 d r n N a b (-(B / C))
    rw [← hA, ← hB, ← hC] at hq
    have hnn : (0 : ℝ) ≤ ∑ i ∈ Finset.range n,
        (d i / beta0 ^ 3)
          * (r428_pval r N a i + (-(B / C)) * r428_pval r N b i) ^ 2 :=
      Finset.sum_nonneg (fun i hi =>
        mul_nonneg (div_nonneg (hd i hi) (pow_nonneg h0.le 3))
          (sq_nonneg (r428_pval r N a i
            + (-(B / C)) * r428_pval r N b i)))
    have hpos : (0 : ℝ) ≤ A + 2 * (-(B / C)) * B + (-(B / C)) ^ 2 * C := by
      rw [← hq]
      exact hnn
    have hkey : C * (A + 2 * (-(B / C)) * B + (-(B / C)) ^ 2 * C)
        = A * C - B ^ 2 := by
      field_simp [hCl.ne']
      ring
    have hfin : (0 : ℝ) ≤ A * C - B ^ 2 := by
      rw [← hkey]
      exact mul_nonneg hCl.le hpos
    linarith

theorem r428_os_null (beta0 : ℝ) (d r : ℕ → ℝ) (n N : ℕ) (a b : ℕ → ℝ)
    (h0 : 0 < beta0) (hd : ∀ i ∈ Finset.range n, 0 ≤ d i)
    (ha : r428_osip beta0 d r n N a a = 0) :
    r428_osip beta0 d r n N a b = 0 := by
  have hcs := r428_os_cs beta0 d r n N a b h0 hd
  rw [ha, zero_mul] at hcs
  have h2 : (r428_osip beta0 d r n N a b) ^ 2 = 0 :=
    le_antisymm hcs (sq_nonneg _)
  exact sq_eq_zero_iff.mp h2

theorem r428_gram_monomial (beta0 : ℝ) (d r : ℕ → ℝ) (n N k l : ℕ)
    (hk : k < N) (hl : l < N) :
    r428_osip beta0 d r n N (r428_mono k) (r428_mono l)
      = r428_osbook beta0 d r n (k + l) := by
  have hpk := r428_pval_mono r N k hk
  have hpl := r428_pval_mono r N l hl
  unfold r428_osip r428_osbook
  apply Finset.sum_congr rfl
  intro i _
  rw [hpk i, hpl i, ← pow_add]

/-! ## §3 The certified window instance -/

theorem r428_kl_window (k : ℕ) :
    r428_osbook 6 (fun _ => (1 / 2 : ℝ))
      (fun i => if i = 0 then (1 / 4 : ℝ) else (1 / 8 : ℝ)) 2 k
      = 1 / 432 * ((1 / 4 : ℝ) ^ k + (1 / 8 : ℝ) ^ k) := by
  unfold r428_osbook
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  ring

theorem r428_kl_mass :
    1 / 432 * ((1 / 4 : ℝ) ^ 0 + (1 / 8 : ℝ) ^ 0) = 1 / 216
      ∧ (0 : ℝ) < 1 / 216 := by
  norm_num

end HilbertCompletion
