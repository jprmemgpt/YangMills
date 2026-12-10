/-
R323 - FlowingAmplitudes: THE FLOWING AMPLITUDES (Phase 4, fourth stone).
-/

import YangMills.DualBook.FlowingProjection

namespace FlowingAmplitudes

noncomputable section

open ConcreteTransfer OperatorLevel SpectralFlow FlowingGap FlowingProjection

/-! ## Section A - the flowing channel weights -/

def r323_cwm (N : ℕ) (cw : ℕ → (Fin (N + 2) → ℂ)) (m : ℕ) :
    ℕ → (Fin (N + 2) → ℂ) :=
  fun i j => cw i j * ((m + 1 : ℂ) / (m + 2 : ℂ))

theorem r323_bm_eq (N : ℕ) (cw : ℕ → (Fin (N + 2) → ℂ)) (m i : ℕ)
    (v : EuclideanSpace ℂ (Fin (N + 2))) :
    (r320_b N (r323_cwm N cw m) i) v
      = ((m + 1 : ℂ) / (m + 2 : ℂ)) * ((r320_b N cw i) v) := by
  rw [r320_b_apply, r320_b_apply, Finset.mul_sum]
  have h : ∀ j : Fin (N + 2),
      ((m + 1 : ℂ) / (m + 2 : ℂ)) * (cw i j * v j)
        = r323_cwm N cw m i j * v j := by
    intro j
    simp only [r323_cwm]
    ring
  exact Finset.sum_congr rfl fun j _ => (h j).symm

theorem r323_bm_mul (N : ℕ) (cw : ℕ → (Fin (N + 2) → ℂ)) (m i : ℕ)
    (v : EuclideanSpace ℂ (Fin (N + 2))) :
    ‖(r320_b N (r323_cwm N cw m) i) v - (r320_b N cw i) v‖ * ((m : ℝ) + 2)
      = ‖(r320_b N cw i) v‖ := by
  have hne : ((m : ℂ) + 2) ≠ 0 := by
    have h1 : ((m : ℂ) + 2) = ((m + 2 : ℕ) : ℂ) := by push_cast; ring
    rw [h1]
    exact Nat.cast_ne_zero.mpr (by omega)
  have hsub : ((m + 1 : ℂ) / (m + 2 : ℂ)) * ((r320_b N cw i) v)
        - (r320_b N cw i) v
      = ((-1 : ℂ) / ((m : ℂ) + 2)) * ((r320_b N cw i) v) := by
    field_simp [hne]
    ring
  rw [r323_bm_eq N cw m i v, hsub, norm_mul, norm_div, norm_neg, norm_one]
  have hb : ‖((m : ℂ) + 2)‖ = ((m : ℝ) + 2) := by
    have h1 : ((m : ℂ) + 2) = ((m + 2 : ℕ) : ℂ) := by push_cast; ring
    rw [h1, Complex.norm_natCast]
    push_cast
    ring
  have hpos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  rw [hb, div_mul_eq_mul_div, one_mul, div_mul_cancel₀ _ (ne_of_gt hpos)]

/-! ## Section B - the whole system at full flow -/

theorem r323_letter_diff (N : ℕ) (zl : ℕ → ℂ) (wl : ℂ) (ρ : ℝ) (hρ0 : 0 ≤ ρ)
    (hzl : ∀ α, ‖zl α‖ ≤ ρ) (hwl : ‖wl‖ ≤ ρ)
    (cw : ℕ → (Fin (N + 2) → ℂ)) (hcw : ∀ i j, ‖cw i j‖ ≤ 1)
    (x : EuclideanSpace ℂ (Fin (N + 2))) (i k m : ℕ) :
    ‖(r320_b N (r323_cwm N cw m) i)
        ((r319_act (r320_T N (r320_zm zl m) (r321_wm wl m)))^[k + 1] x)
      - (r320_b N cw i)
        ((r319_act (r320_T N zl wl))^[k + 1] x)‖ * ((m : ℝ) + 2)
      ≤ (N + 2 : ℝ) * ((k : ℝ) + 2) * ρ ^ (k + 1) * ‖x‖ := by
  have hFx : ∀ j : Fin (N + 2),
      ‖((r319_act (r320_T N (r320_zm zl m) (r321_wm wl m)))^[k + 1] x) j‖
        ≤ ρ ^ (k + 1) * ‖x‖ := by
    intro j
    rw [r320_iter_T, norm_mul, norm_pow]
    have hvn : ‖r320_ventry N (r320_zm zl m) (r321_wm wl m) j‖ ≤ ρ := by
      by_cases h : j.val < N + 1
      · rw [r320_ventry_principal N _ _ h]
        exact r320_flow_abs zl ρ hzl m j.val
      · rw [r320_ventry_complement N _ _ h]
        exact r321_wm_abs wl ρ hwl m
    have hpn : ∀ n : ℕ,
        ‖r320_ventry N (r320_zm zl m) (r321_wm wl m) j‖ ^ n ≤ ρ ^ n := by
      intro n
      induction n with
      | zero => rw [pow_zero, pow_zero]
      | succ n ih =>
          rw [pow_succ', pow_succ']
          exact (mul_le_mul_of_nonneg_left ih (norm_nonneg _)).trans
            (mul_le_mul_of_nonneg_right hvn (pow_nonneg hρ0 n))
    have hx := r320_coord_le N x j
    calc ‖r320_ventry N (r320_zm zl m) (r321_wm wl m) j‖ ^ (k + 1) * ‖x j‖
        ≤ ρ ^ (k + 1) * ‖x j‖ :=
          mul_le_mul_of_nonneg_right (hpn (k + 1)) (norm_nonneg _)
      _ ≤ ρ ^ (k + 1) * ‖x‖ :=
          mul_le_mul_of_nonneg_left hx (pow_nonneg hρ0 (k + 1))
  have hseatA : ‖(r320_b N cw i)
        ((r319_act (r320_T N (r320_zm zl m) (r321_wm wl m)))^[k + 1] x)‖
      ≤ (N + 2 : ℝ) * ρ ^ (k + 1) * ‖x‖ := by
    rw [r320_b_apply]
    have h1 : ‖∑ j : Fin (N + 2), cw i j
        * ((r319_act (r320_T N (r320_zm zl m) (r321_wm wl m)))^[k + 1] x) j‖
      ≤ ∑ j : Fin (N + 2), ‖cw i j
        * ((r319_act (r320_T N (r320_zm zl m) (r321_wm wl m)))^[k + 1] x) j‖ :=
      norm_sum_le _ _
    have h2 : ∑ j : Fin (N + 2), ‖cw i j
        * ((r319_act (r320_T N (r320_zm zl m) (r321_wm wl m)))^[k + 1] x) j‖
      ≤ ∑ j : Fin (N + 2), (1 : ℝ) * (ρ ^ (k + 1) * ‖x‖) := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul]
      have hfj := hFx j
      have hc := hcw i j
      calc ‖cw i j‖
            * ‖((r319_act (r320_T N (r320_zm zl m) (r321_wm wl m)))^[k + 1] x) j‖
          ≤ ‖cw i j‖ * (ρ ^ (k + 1) * ‖x‖) :=
            mul_le_mul_of_nonneg_left hfj (norm_nonneg _)
        _ ≤ (1 : ℝ) * (ρ ^ (k + 1) * ‖x‖) :=
            mul_le_mul_of_nonneg_right hc
              (mul_nonneg (pow_nonneg hρ0 (k + 1)) (norm_nonneg _))
    have h3 : ∑ j : Fin (N + 2), (1 : ℝ) * (ρ ^ (k + 1) * ‖x‖)
        = (N + 2 : ℝ) * ρ ^ (k + 1) * ‖x‖ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        one_mul]
      push_cast
      ring
    exact h1.trans (h2.trans (le_of_eq h3))
  have hseatB := r322_letter_diff N zl wl ρ hρ0 hzl hwl cw hcw x i k m
  have hsplit : (r320_b N (r323_cwm N cw m) i)
        ((r319_act (r320_T N (r320_zm zl m) (r321_wm wl m)))^[k + 1] x)
      - (r320_b N cw i) ((r319_act (r320_T N zl wl))^[k + 1] x)
      = ((r320_b N (r323_cwm N cw m) i)
          ((r319_act (r320_T N (r320_zm zl m) (r321_wm wl m)))^[k + 1] x)
        - (r320_b N cw i)
          ((r319_act (r320_T N (r320_zm zl m) (r321_wm wl m)))^[k + 1] x))
      + ((r320_b N cw i)
          ((r319_act (r320_T N (r320_zm zl m) (r321_wm wl m)))^[k + 1] x)
        - (r320_b N cw i)
          ((r319_act (r320_T N zl wl))^[k + 1] x)) := by
    ring
  have hA : ‖((r320_b N (r323_cwm N cw m) i)
        ((r319_act (r320_T N (r320_zm zl m) (r321_wm wl m)))^[k + 1] x)
      - (r320_b N cw i)
        ((r319_act (r320_T N (r320_zm zl m) (r321_wm wl m)))^[k + 1] x))‖
      * ((m : ℝ) + 2)
      ≤ (N + 2 : ℝ) * ρ ^ (k + 1) * ‖x‖ := by
    calc ‖((r320_b N (r323_cwm N cw m) i)
          ((r319_act (r320_T N (r320_zm zl m) (r321_wm wl m)))^[k + 1] x)
        - (r320_b N cw i)
          ((r319_act (r320_T N (r320_zm zl m) (r321_wm wl m)))^[k + 1] x))‖
        * ((m : ℝ) + 2)
        = ‖(r320_b N cw i)
            ((r319_act (r320_T N (r320_zm zl m) (r321_wm wl m)))^[k + 1] x)‖ :=
          r323_bm_mul N cw m i
            ((r319_act (r320_T N (r320_zm zl m) (r321_wm wl m)))^[k + 1] x)
      _ ≤ (N + 2 : ℝ) * ρ ^ (k + 1) * ‖x‖ := hseatA
  have hAB := norm_add_le
    ((r320_b N (r323_cwm N cw m) i)
      ((r319_act (r320_T N (r320_zm zl m) (r321_wm wl m)))^[k + 1] x)
    - (r320_b N cw i)
      ((r319_act (r320_T N (r320_zm zl m) (r321_wm wl m)))^[k + 1] x))
    ((r320_b N cw i)
      ((r319_act (r320_T N (r320_zm zl m) (r321_wm wl m)))^[k + 1] x)
    - (r320_b N cw i) ((r319_act (r320_T N zl wl))^[k + 1] x))
  calc ‖(r320_b N (r323_cwm N cw m) i)
        ((r319_act (r320_T N (r320_zm zl m) (r321_wm wl m)))^[k + 1] x)
      - (r320_b N cw i)
        ((r319_act (r320_T N zl wl))^[k + 1] x)‖ * ((m : ℝ) + 2)
      = ‖(((r320_b N (r323_cwm N cw m) i)
            ((r319_act (r320_T N (r320_zm zl m) (r321_wm wl m)))^[k + 1] x)
          - (r320_b N cw i)
            ((r319_act (r320_T N (r320_zm zl m) (r321_wm wl m)))^[k + 1] x))
        + ((r320_b N cw i)
            ((r319_act (r320_T N (r320_zm zl m) (r321_wm wl m)))^[k + 1] x)
          - (r320_b N cw i)
            ((r319_act (r320_T N zl wl))^[k + 1] x)))‖ * ((m : ℝ) + 2) := by
        rw [hsplit]
    _ ≤ (‖((r320_b N (r323_cwm N cw m) i)
            ((r319_act (r320_T N (r320_zm zl m) (r321_wm wl m)))^[k + 1] x)
          - (r320_b N cw i)
            ((r319_act (r320_T N (r320_zm zl m) (r321_wm wl m)))^[k + 1] x))‖
        + ‖((r320_b N cw i)
            ((r319_act (r320_T N (r320_zm zl m) (r321_wm wl m)))^[k + 1] x)
          - (r320_b N cw i)
            ((r319_act (r320_T N zl wl))^[k + 1] x))‖) * ((m : ℝ) + 2) :=
        mul_le_mul_of_nonneg_right hAB (by positivity)
    _ = ‖((r320_b N (r323_cwm N cw m) i)
          ((r319_act (r320_T N (r320_zm zl m) (r321_wm wl m)))^[k + 1] x)
        - (r320_b N cw i)
          ((r319_act (r320_T N (r320_zm zl m) (r321_wm wl m)))^[k + 1] x))‖
        * ((m : ℝ) + 2)
      + ‖((r320_b N cw i)
          ((r319_act (r320_T N (r320_zm zl m) (r321_wm wl m)))^[k + 1] x)
        - (r320_b N cw i)
          ((r319_act (r320_T N zl wl))^[k + 1] x))‖ * ((m : ℝ) + 2) := by
        ring
    _ ≤ (N + 2 : ℝ) * ρ ^ (k + 1) * ‖x‖
      + (N + 2 : ℝ) * ((k : ℝ) + 1) * ρ ^ (k + 1) * ‖x‖ :=
        add_le_add hA hseatB
    _ = (N + 2 : ℝ) * ((k : ℝ) + 2) * ρ ^ (k + 1) * ‖x‖ := by
        ring

theorem r323_letter_conv (N : ℕ) (zl : ℕ → ℂ) (wl : ℂ) (ρ : ℝ) (hρ0 : 0 ≤ ρ)
    (hzl : ∀ α, ‖zl α‖ ≤ ρ) (hwl : ‖wl‖ ≤ ρ)
    (cw : ℕ → (Fin (N + 2) → ℂ)) (hcw : ∀ i j, ‖cw i j‖ ≤ 1)
    (x : EuclideanSpace ℂ (Fin (N + 2))) (i k : ℕ) (ε' : ℝ) (hε' : 0 < ε') :
    ∃ Ml : ℕ, ∀ m : ℕ, Ml ≤ m →
      ‖(r320_b N (r323_cwm N cw m) i)
          ((r319_act (r320_T N (r320_zm zl m) (r321_wm wl m)))^[k + 1] x)
        - (r320_b N cw i)
          ((r319_act (r320_T N zl wl))^[k + 1] x)‖ < ε' := by
  refine ⟨Nat.ceil ((N + 2 : ℝ) * ((k : ℝ) + 2) * ρ ^ (k + 1) * ‖x‖ / ε'),
    fun m hm => ?_⟩
  have hpos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have hkey := r323_letter_diff N zl wl ρ hρ0 hzl hwl cw hcw x i k m
  have h3 : (N + 2 : ℝ) * ((k : ℝ) + 2) * ρ ^ (k + 1) * ‖x‖
      ≤ (m : ℝ) * ε' := by
    have hc := Nat.le_ceil ((N + 2 : ℝ) * ((k : ℝ) + 2) * ρ ^ (k + 1) * ‖x‖
      / ε')
    have hcast : ((Nat.ceil ((N + 2 : ℝ) * ((k : ℝ) + 2) * ρ ^ (k + 1) * ‖x‖
        / ε') : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
    have hdiv : (N + 2 : ℝ) * ((k : ℝ) + 2) * ρ ^ (k + 1) * ‖x‖ / ε'
        ≤ (m : ℝ) := le_trans hc hcast
    have hmul : (N + 2 : ℝ) * ((k : ℝ) + 2) * ρ ^ (k + 1) * ‖x‖
        = ((N + 2 : ℝ) * ((k : ℝ) + 2) * ρ ^ (k + 1) * ‖x‖ / ε') * ε' :=
        (div_mul_cancel₀ _ (ne_of_gt hε')).symm
    rw [hmul]
    exact mul_le_mul_of_nonneg_right hdiv hε'.le
  have hcrux : ‖(r320_b N (r323_cwm N cw m) i)
        ((r319_act (r320_T N (r320_zm zl m) (r321_wm wl m)))^[k + 1] x)
      - (r320_b N cw i)
        ((r319_act (r320_T N zl wl))^[k + 1] x)‖ * ((m : ℝ) + 2)
      ≤ (m : ℝ) * ε' := hkey.trans h3
  by_contra hne
  push Not at hne
  have h4 := mul_le_mul_of_nonneg_right hne hpos.le
  have h5 : (m : ℝ) * ε' < ((m : ℝ) + 2) * ε' := by nlinarith
  linarith

/-! ## Section C - the notary -/

#print axioms r323_bm_eq
#print axioms r323_bm_mul
#print axioms r323_letter_diff
#print axioms r323_letter_conv

end

end FlowingAmplitudes
