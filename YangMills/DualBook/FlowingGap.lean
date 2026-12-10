/-
R321 - FlowingGap: THE FLOWING GAP (Phase 4, second stone).
-/

import YangMills.DualBook.ConcreteTransfer

namespace FlowingGap

noncomputable section

open ConcreteTransfer OperatorLevel SpectralFlow GeneralVolume

/-! ## Section A - the flowed gap: the spacing road the eigenvalues already walk -/

def r321_wm (wl : ℂ) (m : ℕ) : ℂ := wl * ((m + 1 : ℂ) / (m + 2 : ℂ))

theorem r321_wm_mul (wl : ℂ) (m : ℕ) :
    ‖r321_wm wl m - wl‖ * ((m : ℝ) + 2) = ‖wl‖ := by
  have hne : ((m : ℂ) + 2) ≠ 0 := by
    have h1 : ((m : ℂ) + 2) = ((m + 2 : ℕ) : ℂ) := by push_cast; ring
    rw [h1]
    exact Nat.cast_ne_zero.mpr (by omega)
  have hz : r321_wm wl m - wl = -(wl) / ((m : ℂ) + 2) := by
    simp only [r321_wm]
    field_simp [hne]
    ring
  rw [hz, norm_div, norm_neg]
  have hcast : ‖((m : ℂ) + 2)‖ = ((m : ℝ) + 2) := by
    have h1 : ((m : ℂ) + 2) = ((m + 2 : ℕ) : ℂ) := by push_cast; ring
    rw [h1, Complex.norm_natCast]
    push_cast; ring
  rw [hcast, div_mul_cancel₀ _ (by positivity)]

theorem r321_wm_abs (wl : ℂ) (ρ : ℝ) (hwl : ‖wl‖ ≤ ρ) (m : ℕ) :
    ‖r321_wm wl m‖ ≤ ρ := by
  have h1 : ‖r321_wm wl m‖ = ‖wl‖ * (((m : ℝ) + 1) / ((m : ℝ) + 2)) := by
    rw [r321_wm, norm_mul, norm_div]
    have ha : ‖((m : ℂ) + 1)‖ = ((m : ℝ) + 1) := by
      have h : ((m : ℂ) + 1) = ((m + 1 : ℕ) : ℂ) := by push_cast; ring
      rw [h, Complex.norm_natCast]; push_cast; ring
    have hb : ‖((m : ℂ) + 2)‖ = ((m : ℝ) + 2) := by
      have h : ((m : ℂ) + 2) = ((m + 2 : ℕ) : ℂ) := by push_cast; ring
      rw [h, Complex.norm_natCast]; push_cast; ring
    rw [ha, hb]
  have hpos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have hle : (((m : ℝ) + 1) / ((m : ℝ) + 2)) ≤ 1 := by
    rw [div_le_iff₀ hpos, one_mul]; linarith
  have h3 : ‖wl‖ * (((m : ℝ) + 1) / ((m : ℝ) + 2)) ≤ ‖wl‖ * 1 :=
    mul_le_mul_of_nonneg_left hle (norm_nonneg _)
  rw [mul_one] at h3
  rw [h1]
  exact h3.trans hwl

theorem r321_wm_conv (wl : ℂ) (ρ : ℝ) (hwl : ‖wl‖ ≤ ρ)
    (ε' : ℝ) (hε' : 0 < ε') :
    ∃ Mw : ℕ, ∀ m : ℕ, Mw ≤ m → ‖r321_wm wl m - wl‖ < ε' := by
  refine ⟨Nat.ceil (ρ / ε'), fun m hm => ?_⟩
  have hpos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have h1 := r321_wm_mul wl m
  have h2 : ‖wl‖ ≤ ρ := hwl
  have h3 : ρ ≤ (m : ℝ) * ε' := by
    have hc := Nat.le_ceil (ρ / ε')
    have hcast : ((Nat.ceil (ρ / ε') : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
    have hdiv : ρ / ε' ≤ (m : ℝ) := le_trans hc hcast
    have hmul : ρ = (ρ / ε') * ε' := (div_mul_cancel₀ ρ (ne_of_gt hε')).symm
    rw [hmul]
    exact mul_le_mul_of_nonneg_right hdiv hε'.le
  have hkey : ‖r321_wm wl m - wl‖ * ((m : ℝ) + 2) ≤ (m : ℝ) * ε' :=
    (le_of_eq h1).trans (h2.trans h3)
  by_contra hne
  push Not at hne
  have h4 := mul_le_mul_of_nonneg_right hne hpos.le
  have h5 : (m : ℝ) * ε' < ((m : ℝ) + 2) * ε' := by nlinarith
  linarith

/-! ## Section B - the per-scale gap: the bound uniform in the spacing -/

theorem r321_gap (N : ℕ) (z : ℕ → ℂ) (wl : ℂ) (ρ : ℝ) (hwl : ‖wl‖ ≤ ρ)
    (m k : ℕ) (v : EuclideanSpace ℂ (Fin (N + 2))) :
    ‖(r319_TQf (r320_T N z (r321_wm wl m)) (r320_P N))^[k] v‖ ≤ ρ ^ k * ‖v‖ :=
  r320_gap N z (r321_wm wl m) ρ (r321_wm_abs wl ρ hwl m) k v

/-! ## Section C - the iterate convergence: the real theorem R320 never needed -/

theorem r321_iter_diff (N : ℕ) (z z' : ℕ → ℂ) (wl : ℂ) (ρ : ℝ) (hρ0 : 0 ≤ ρ)
    (hwl : ‖wl‖ ≤ ρ) (m k : ℕ) (v : EuclideanSpace ℂ (Fin (N + 2))) :
    ‖(r319_TQf (r320_T N z (r321_wm wl m)) (r320_P N))^[k + 1] v
      - (r319_TQf (r320_T N z' wl) (r320_P N))^[k + 1] v‖ * ((m : ℝ) + 2)
      ≤ ((k : ℝ) + 1) * ρ ^ k * ‖wl‖ * ‖v‖ := by
  have hf : ∀ j : Fin (N + 2),
      ((r319_TQf (r320_T N z (r321_wm wl m)) (r320_P N))^[k + 1] v
        - (r319_TQf (r320_T N z' wl) (r320_P N))^[k + 1] v) j
      = if j.val < N + 1 then 0
        else (r321_wm wl m ^ (k + 1) - wl ^ (k + 1)) * v j := by
    intro j
    change ((r319_TQf (r320_T N z (r321_wm wl m)) (r320_P N))^[k + 1] v) j
      - ((r319_TQf (r320_T N z' wl) (r320_P N))^[k + 1] v) j = _
    rw [r320_TQ_iter_pos, r320_TQ_iter_pos]
    by_cases h : j.val < N + 1
    · rw [ite_eq_left h, ite_eq_left h, sub_self, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, sub_mul, ite_eq_right h]
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ j : Fin (N + 2),
      ‖((r319_TQf (r320_T N z (r321_wm wl m)) (r320_P N))^[k + 1] v
        - (r319_TQf (r320_T N z' wl) (r320_P N))^[k + 1] v) j‖ ^ 2
      = ‖(r321_wm wl m ^ (k + 1) - wl ^ (k + 1))
          * v (Fin.last (N + 1))‖ ^ 2 := by
    rw [Fin.sum_univ_castSucc]
    have hzero : ∑ i : Fin (N + 1),
        ‖((r319_TQf (r320_T N z (r321_wm wl m)) (r320_P N))^[k + 1] v
          - (r319_TQf (r320_T N z' wl) (r320_P N))^[k + 1] v)
          (Fin.castSucc i)‖ ^ 2 = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have hi : (Fin.castSucc i).val < N + 1 := i.isLt
      rw [hf, ite_eq_left hi, norm_zero, zero_pow (by norm_num)]
    rw [hzero, zero_add]
    rw [hf (Fin.last (N + 1))]
    have hlast : ¬ (Fin.last (N + 1)).val < N + 1 := by simp [Fin.val_last]
    rw [ite_eq_right hlast]
  rw [hsum, Real.sqrt_sq (norm_nonneg _), norm_mul]
  have e1 : ‖r321_wm wl m ^ (k + 1) - wl ^ (k + 1)‖
      ≤ ((k : ℝ) + 1) * ρ ^ k * ‖r321_wm wl m - wl‖ :=
    r314_spectral_flow (r321_wm wl m) wl ρ hρ0 (r321_wm_abs wl ρ hwl m) hwl k
  have e2 : ‖r321_wm wl m - wl‖ * ((m : ℝ) + 2) = ‖wl‖ := r321_wm_mul wl m
  have e3 : ‖v (Fin.last (N + 1))‖ ≤ ‖v‖ := r320_coord_le N v _
  have step1 : ‖r321_wm wl m ^ (k + 1) - wl ^ (k + 1)‖ * ((m : ℝ) + 2)
      ≤ ((k : ℝ) + 1) * ρ ^ k * ‖r321_wm wl m - wl‖ * ((m : ℝ) + 2) :=
    mul_le_mul_of_nonneg_right e1 (by positivity)
  calc ‖r321_wm wl m ^ (k + 1) - wl ^ (k + 1)‖ * ‖v (Fin.last (N + 1))‖
        * ((m : ℝ) + 2)
      = (‖r321_wm wl m ^ (k + 1) - wl ^ (k + 1)‖ * ((m : ℝ) + 2))
        * ‖v (Fin.last (N + 1))‖ := by ring
    _ ≤ (((k : ℝ) + 1) * ρ ^ k * ‖r321_wm wl m - wl‖ * ((m : ℝ) + 2))
        * ‖v (Fin.last (N + 1))‖ :=
        mul_le_mul_of_nonneg_right step1 (norm_nonneg _)
    _ = ((k : ℝ) + 1) * ρ ^ k * (‖r321_wm wl m - wl‖ * ((m : ℝ) + 2))
        * ‖v (Fin.last (N + 1))‖ := by ring
    _ = ((k : ℝ) + 1) * ρ ^ k * ‖wl‖ * ‖v (Fin.last (N + 1))‖ := by rw [e2]
    _ ≤ ((k : ℝ) + 1) * ρ ^ k * ‖wl‖ * ‖v‖ :=
        mul_le_mul_of_nonneg_left e3 (by positivity)

theorem r321_b_conv (N : ℕ) (zz : ℕ → ℕ → ℂ) (zl' : ℕ → ℂ) (wl : ℂ) (ρ : ℝ) (hρ0 : 0 ≤ ρ)
    (hwl : ‖wl‖ ≤ ρ) (cw : ℕ → (Fin (N + 2) → ℂ)) (hcw : ∀ i j, ‖cw i j‖ ≤ 1)
    (x : EuclideanSpace ℂ (Fin (N + 2))) (i k : ℕ) (ε' : ℝ) (hε' : 0 < ε') :
    ∃ Mr : ℕ, ∀ m : ℕ, Mr ≤ m →
      ‖(r320_b N cw i)
          ((r319_TQf (r320_T N (zz m) (r321_wm wl m)) (r320_P N))^[k]
            (r319_Q (r320_P N) x))
        - (r320_b N cw i)
          ((r319_TQf (r320_T N zl' wl) (r320_P N))^[k] (r319_Q (r320_P N) x))‖
        < ε' := by
  cases k with
  | zero =>
      refine ⟨0, fun m _ => ?_⟩
      rw [Function.iterate_zero_apply, Function.iterate_zero_apply, sub_self,
        norm_zero]
      exact hε'
  | succ k' =>
      have hkey : ∀ m : ℕ,
          ‖(r320_b N cw i)
              ((r319_TQf (r320_T N (zz m) (r321_wm wl m)) (r320_P N))^[k' + 1]
                (r319_Q (r320_P N) x))
            - (r320_b N cw i)
              ((r319_TQf (r320_T N zl' wl) (r320_P N))^[k' + 1]
                (r319_Q (r320_P N) x))‖
          * ((m : ℝ) + 2)
          ≤ (N + 2 : ℝ) * ((k' : ℝ) + 1) * ρ ^ k' * ‖wl‖
            * ‖r319_Q (r320_P N) x‖ := by
        intro m
        have hsplit :
            (r320_b N cw i)
                ((r319_TQf (r320_T N (zz m) (r321_wm wl m)) (r320_P N))^[k' + 1]
                  (r319_Q (r320_P N) x))
              - (r320_b N cw i)
                ((r319_TQf (r320_T N zl' wl) (r320_P N))^[k' + 1]
                  (r319_Q (r320_P N) x))
            = (r320_b N cw i)
                ((r319_TQf (r320_T N (zz m) (r321_wm wl m)) (r320_P N))^[k' + 1]
                  (r319_Q (r320_P N) x)
                  - (r319_TQf (r320_T N zl' wl) (r320_P N))^[k' + 1]
                    (r319_Q (r320_P N) x)) :=
          (map_sub _ _ _).symm
        have h1 : ‖(r320_b N cw i)
              ((r319_TQf (r320_T N (zz m) (r321_wm wl m)) (r320_P N))^[k' + 1]
                (r319_Q (r320_P N) x)
              - (r319_TQf (r320_T N zl' wl) (r320_P N))^[k' + 1]
                (r319_Q (r320_P N) x))‖
            ≤ (N + 2 : ℝ) * ‖(r319_TQf (r320_T N (zz m) (r321_wm wl m))
                (r320_P N))^[k' + 1]
                (r319_Q (r320_P N) x)
              - (r319_TQf (r320_T N zl' wl) (r320_P N))^[k' + 1]
                (r319_Q (r320_P N) x)‖ :=
          r320_b_bound N cw i hcw _
        have h2 := r321_iter_diff N (zz m) zl' wl ρ hρ0 hwl m k'
          (r319_Q (r320_P N) x)
        calc ‖(r320_b N cw i)
                ((r319_TQf (r320_T N (zz m) (r321_wm wl m)) (r320_P N))^[k' + 1]
                  (r319_Q (r320_P N) x))
              - (r320_b N cw i)
                ((r319_TQf (r320_T N zl' wl) (r320_P N))^[k' + 1]
                  (r319_Q (r320_P N) x))‖
            * ((m : ℝ) + 2)
            = ‖(r320_b N cw i)
                ((r319_TQf (r320_T N (zz m) (r321_wm wl m)) (r320_P N))^[k' + 1]
                  (r319_Q (r320_P N) x)
                - (r319_TQf (r320_T N zl' wl) (r320_P N))^[k' + 1]
                  (r319_Q (r320_P N) x))‖
            * ((m : ℝ) + 2) := by rw [hsplit]
          _ ≤ ((N + 2 : ℝ) * ‖(r319_TQf (r320_T N (zz m) (r321_wm wl m))
                (r320_P N))^[k' + 1]
                (r319_Q (r320_P N) x)
              - (r319_TQf (r320_T N zl' wl) (r320_P N))^[k' + 1]
                (r319_Q (r320_P N) x)‖)
            * ((m : ℝ) + 2) := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = (N + 2 : ℝ) * (‖(r319_TQf (r320_T N (zz m) (r321_wm wl m))
                (r320_P N))^[k' + 1]
                (r319_Q (r320_P N) x)
              - (r319_TQf (r320_T N zl' wl) (r320_P N))^[k' + 1]
                (r319_Q (r320_P N) x)‖
            * ((m : ℝ) + 2)) := by ring
          _ ≤ (N + 2 : ℝ) * (((k' : ℝ) + 1) * ρ ^ k' * ‖wl‖
            * ‖r319_Q (r320_P N) x‖) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = (N + 2 : ℝ) * ((k' : ℝ) + 1) * ρ ^ k' * ‖wl‖
            * ‖r319_Q (r320_P N) x‖ := by ring
      refine ⟨Nat.ceil ((N + 2 : ℝ) * ((k' : ℝ) + 1) * ρ ^ k' * ‖wl‖
          * ‖r319_Q (r320_P N) x‖ / ε'), fun m hm => ?_⟩
      have hpos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have hkeym := hkey m
      have h3 : (N + 2 : ℝ) * ((k' : ℝ) + 1) * ρ ^ k' * ‖wl‖
          * ‖r319_Q (r320_P N) x‖ ≤ (m : ℝ) * ε' := by
        have hc := Nat.le_ceil ((N + 2 : ℝ) * ((k' : ℝ) + 1) * ρ ^ k' * ‖wl‖
          * ‖r319_Q (r320_P N) x‖ / ε')
        have hcast : ((Nat.ceil ((N + 2 : ℝ) * ((k' : ℝ) + 1) * ρ ^ k' * ‖wl‖
          * ‖r319_Q (r320_P N) x‖ / ε') : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
        have hdiv : (N + 2 : ℝ) * ((k' : ℝ) + 1) * ρ ^ k' * ‖wl‖
          * ‖r319_Q (r320_P N) x‖ / ε' ≤ (m : ℝ) := le_trans hc hcast
        have hmul : (N + 2 : ℝ) * ((k' : ℝ) + 1) * ρ ^ k' * ‖wl‖
          * ‖r319_Q (r320_P N) x‖
            = ((N + 2 : ℝ) * ((k' : ℝ) + 1) * ρ ^ k' * ‖wl‖
          * ‖r319_Q (r320_P N) x‖ / ε') * ε' :=
            (div_mul_cancel₀ _ (ne_of_gt hε')).symm
        rw [hmul]
        exact mul_le_mul_of_nonneg_right hdiv hε'.le
      have hcrux : ‖(r320_b N cw i)
              ((r319_TQf (r320_T N (zz m) (r321_wm wl m)) (r320_P N))^[k' + 1]
                (r319_Q (r320_P N) x))
            - (r320_b N cw i)
              ((r319_TQf (r320_T N zl' wl) (r320_P N))^[k' + 1]
                (r319_Q (r320_P N) x))‖
          * ((m : ℝ) + 2) ≤ (m : ℝ) * ε' := hkeym.trans h3
      by_contra hne
      push Not at hne
      have h4 := mul_le_mul_of_nonneg_right hne hpos.le
      have h5 : (m : ℝ) * ε' < ((m : ℝ) + 2) * ε' := by nlinarith
      linarith

/-! ## Section D - the payoff: eigenvalues AND gap flowing on the one spacing -/

theorem r321_continuum (N n : ℕ) (zl : ℕ → ℂ) (wl : ℂ)
    (cw : ℕ → (Fin (N + 2) → ℂ)) (x : EuclideanSpace ℂ (Fin (N + 2))) (ρ : ℝ)
    (hρ0 : 0 < ρ) (hρlt : ρ < 1) (hzl : ∀ α, ‖zl α‖ ≤ ρ) (hwl : ‖wl‖ ≤ ρ)
    (hcw : ∀ i j, ‖cw i j‖ ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, ∃ J : ℕ, ∀ m : ℕ, M ≤ m → ∀ j : ℕ, J ≤ j →
      |∑' k, r310_g n (fun i k =>
          (r320_b N cw i) ((r319_act (r320_T N zl wl))^[k] x)) k
        - ∑' k, r310_book n (fun i k =>
          (r320_b N cw i) ((r319_act (r320_T N (r320_zm zl m) (r321_wm wl m)))^[k] x)) j k|
        < ε :=
  r319_continuum n (N + 1) (fun _ => 1) (fun _ => le_refl 1)
    (fun _ α i r => r320_amp N cw x α i r) (r320_amp N cw x) (r320_zm zl) zl
    (fun α i r => ‖r320_amp N cw x α i r‖) (fun α i r => norm_nonneg _)
    1 (N + 2 : ℝ) ρ zero_le_one (by positivity) hρ0 hρlt
    (fun m α => r320_flow_abs zl ρ hzl m α) (fun α => hzl α)
    (fun α ε' hε' => r320_flow_conv zl ρ hzl α ε' hε')
    (fun m α i r => le_of_eq rfl) (fun α i r => le_of_eq rfl)
    (fun α i r ε' hε' => ⟨0, fun m _ => by rw [sub_self, norm_zero]; exact hε'⟩)
    (fun m => r320_T N (r320_zm zl m) (r321_wm wl m)) (fun _ => r320_P N)
    (r320_T N zl wl) (r320_P N) x (r320_b N cw)
    (fun _ v => r320_P_idem N v)
    (fun m v => r320_PT_comm N (r320_zm zl m) (r321_wm wl m) v)
    (fun v => r320_P_idem N v) (fun v => r320_PT_comm N zl wl v)
    (fun m i k => r320_bind N (r320_zm zl m) (r321_wm wl m) cw x i k)
    (fun i k => r320_bind N zl wl cw x i k)
    (fun m k v => by
      rw [one_mul]
      exact r320_gap N (r320_zm zl m) (r321_wm wl m) ρ (r321_wm_abs wl ρ hwl m) k v)
    (fun k v => by rw [one_mul]; exact r320_gap N zl wl ρ hwl k v)
    (fun i v => r320_b_bound N cw i hcw v)
    (fun _ v => r320_Q_norm N v) (fun v => r320_Q_norm N v)
    (fun i k ε' hε' =>
      r321_b_conv N (r320_zm zl) zl wl ρ (le_of_lt hρ0) hwl cw hcw x i k ε' hε')
    ε hε

end

end FlowingGap
