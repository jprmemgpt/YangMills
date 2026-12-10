/-
R322 - FlowingProjection: THE FLOWING PROJECTION (Phase 4, third stone).
v2 (2026-12-10, pre-Monty review second pass).
-/

import YangMills.DualBook.FlowingGap

namespace FlowingProjection

noncomputable section

open ConcreteTransfer OperatorLevel SpectralFlow FlowingGap

/-! ## Section A - the flowed spectral projection: the leak -/

def r322_pentry (N m : ℕ) : Fin (N + 2) → ℂ :=
  fun j => if j.val < N + 1 then 1 else 1 / ((m : ℂ) + 2)

def r322_Pm (N m : ℕ) :
    EuclideanSpace ℂ (Fin (N + 2)) →L[ℂ] EuclideanSpace ℂ (Fin (N + 2)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => (EuclideanSpace.equiv (Fin (N + 2)) ℂ).symm
        (fun j => r322_pentry N m j * v j)
      map_add' := fun x y => by ext j; simp [mul_add]
      map_smul' := fun c x => by ext j; simp [mul_left_comm] }

theorem r322_pentry_principal (N m : ℕ) {j : Fin (N + 2)}
    (h : j.val < N + 1) : r322_pentry N m j = 1 := ite_eq_left h

theorem r322_pentry_complement (N m : ℕ) {j : Fin (N + 2)}
    (h : ¬ j.val < N + 1) : r322_pentry N m j = 1 / ((m : ℂ) + 2) := ite_eq_right h

theorem r322_Pm_apply (N m : ℕ)
    (v : EuclideanSpace ℂ (Fin (N + 2))) (j : Fin (N + 2)) :
    (r322_Pm N m) v j = r322_pentry N m j * v j := rfl

theorem r322_pm_flow (N : ℕ) (m : ℕ) (v : EuclideanSpace ℂ (Fin (N + 2))) :
    ‖(r322_Pm N m) v - (r320_P N) v‖ * ((m : ℝ) + 2) = ‖v (Fin.last (N + 1))‖ := by
  have hlast : ¬ (Fin.last (N + 1)).val < N + 1 := by simp [Fin.val_last]
  have hsplit : ((r322_Pm N m) v - (r320_P N) v) (Fin.last (N + 1))
      = (1 / ((m : ℂ) + 2)) * v (Fin.last (N + 1)) := by
    change (r322_Pm N m) v (Fin.last (N + 1)) - (r320_P N) v (Fin.last (N + 1)) = _
    rw [r322_Pm_apply, r320_P_apply, r322_pentry_complement N m hlast,
      r320_pentry_complement N hlast, zero_mul, sub_zero]
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ j : Fin (N + 2), ‖((r322_Pm N m) v - (r320_P N) v) j‖ ^ 2
      = ‖(1 / ((m : ℂ) + 2)) * v (Fin.last (N + 1))‖ ^ 2 := by
    rw [Fin.sum_univ_castSucc]
    have hzero : ∑ i : Fin (N + 1),
        ‖((r322_Pm N m) v - (r320_P N) v) (Fin.castSucc i)‖ ^ 2 = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have hi : (Fin.castSucc i).val < N + 1 := i.isLt
      have hsub : ((r322_Pm N m) v - (r320_P N) v) (Fin.castSucc i) = 0 := by
        change (r322_Pm N m) v (Fin.castSucc i) - (r320_P N) v (Fin.castSucc i) = 0
        rw [r322_Pm_apply, r320_P_apply, r322_pentry_principal N m hi,
          r320_pentry_principal N hi, one_mul, sub_self]
      rw [hsub, norm_zero, zero_pow (by norm_num)]
    rw [hzero, zero_add, hsplit]
  rw [hsum, Real.sqrt_sq (norm_nonneg _), norm_mul]
  have hcast : ‖(1 : ℂ) / ((m : ℂ) + 2)‖ = 1 / ((m : ℝ) + 2) := by
    have hb : ‖((m : ℂ) + 2)‖ = ((m : ℝ) + 2) := by
      have h1 : ((m : ℂ) + 2) = ((m + 2 : ℕ) : ℂ) := by push_cast; ring
      rw [h1, Complex.norm_natCast]
      push_cast; ring
    rw [norm_div, norm_one, hb]
  have hpos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  rw [hcast, div_mul_eq_mul_div, one_mul, div_mul_cancel₀ _ (ne_of_gt hpos)]

theorem r322_pm_conv (N : ℕ) (v : EuclideanSpace ℂ (Fin (N + 2)))
    (ε' : ℝ) (hε' : 0 < ε') :
    ∃ Mp : ℕ, ∀ m : ℕ, Mp ≤ m → ‖(r322_Pm N m) v - (r320_P N) v‖ < ε' := by
  refine ⟨Nat.ceil (‖v (Fin.last (N + 1))‖ / ε'), fun m hm => ?_⟩
  have hpos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have h1 := r322_pm_flow N m v
  have h3 : ‖v (Fin.last (N + 1))‖ ≤ (m : ℝ) * ε' := by
    have hc := Nat.le_ceil (‖v (Fin.last (N + 1))‖ / ε')
    have hcast : ((Nat.ceil (‖v (Fin.last (N + 1))‖ / ε') : ℕ) : ℝ) ≤ (m : ℝ) :=
      Nat.cast_le.mpr hm
    have hdiv : ‖v (Fin.last (N + 1))‖ / ε' ≤ (m : ℝ) := le_trans hc hcast
    have hmul : ‖v (Fin.last (N + 1))‖
        = (‖v (Fin.last (N + 1))‖ / ε') * ε' :=
      (div_mul_cancel₀ _ (ne_of_gt hε')).symm
    rw [hmul]
    exact mul_le_mul_of_nonneg_right hdiv hε'.le
  have hkey : ‖(r322_Pm N m) v - (r320_P N) v‖ * ((m : ℝ) + 2) ≤ (m : ℝ) * ε' :=
    (le_of_eq h1).trans h3
  by_contra hne
  push Not at hne
  have h4 := mul_le_mul_of_nonneg_right hne hpos.le
  have h5 : (m : ℝ) * ε' < ((m : ℝ) + 2) * ε' := by nlinarith
  linarith

/-! ## Section B - the flowed complement and THE BRIDGE -/

theorem r322_Qm_app (N m : ℕ) (v : EuclideanSpace ℂ (Fin (N + 2))) (j : Fin (N + 2)) :
    (r319_Q (r322_Pm N m) v) j
      = if j.val < N + 1 then 0 else ((m + 1 : ℂ) / (m + 2 : ℂ)) * v j := by
  have hArith : ∀ (t : ℂ), t - (1 : ℂ) / ((m : ℂ) + 2) * t
      = ((m + 1 : ℂ) / (m + 2 : ℂ)) * t := by
    intro t
    have hne : ((m : ℂ) + 2) ≠ 0 := by
      have h1 : ((m : ℂ) + 2) = ((m + 2 : ℕ) : ℂ) := by push_cast; ring
      rw [h1]
      exact Nat.cast_ne_zero.mpr (by omega)
    field_simp [hne]
    ring
  rw [r319_Q_app]
  change v j - (r322_Pm N m v) j = _
  rw [r322_Pm_apply]
  by_cases h : j.val < N + 1
  · rw [r322_pentry_principal N m h, one_mul, sub_self, ite_eq_left h]
  · rw [r322_pentry_complement N m h, ite_eq_right h]
    exact hArith (v j)

theorem r322_TQf_eq (N : ℕ) (z : ℕ → ℂ) (wl : ℂ) (m : ℕ)
    (v : EuclideanSpace ℂ (Fin (N + 2))) (j : Fin (N + 2)) :
    (r319_TQf (r320_T N z (r321_wm wl m)) (r322_Pm N m) v) j
      = (r319_TQf (r320_T N z (r321_wm (r321_wm wl m) m)) (r320_P N) v) j := by
  rw [r319_TQf_app, r319_TQf_app, r320_diag_apply, r320_diag_apply,
    r322_Qm_app, r320_Q_app]
  by_cases h : j.val < N + 1
  · rw [r320_ventry_principal N z (r321_wm wl m) h,
      r320_ventry_principal N z (r321_wm (r321_wm wl m) m) h,
      ite_eq_left h, ite_eq_left h, mul_zero]
  · rw [r320_ventry_complement N z (r321_wm wl m) h,
      r320_ventry_complement N z (r321_wm (r321_wm wl m) m) h,
      ite_eq_right h, ite_eq_right h]
    simp only [r321_wm]
    ring

theorem r322_TQ_iter_eq (N : ℕ) (z : ℕ → ℂ) (wl : ℂ) (m : ℕ) (k : ℕ)
    (v : EuclideanSpace ℂ (Fin (N + 2))) :
    (r319_TQf (r320_T N z (r321_wm wl m)) (r322_Pm N m))^[k] v
      = (r319_TQf (r320_T N z (r321_wm (r321_wm wl m) m)) (r320_P N))^[k] v := by
  induction k generalizing v with
  | zero => rw [Function.iterate_zero_apply, Function.iterate_zero_apply]
  | succ k ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      have hve : (r319_TQf (r320_T N z (r321_wm wl m)) (r322_Pm N m)) v
          = (r319_TQf (r320_T N z (r321_wm (r321_wm wl m) m)) (r320_P N)) v := by
        ext j
        exact r322_TQf_eq N z wl m v j
      rw [hve]
      exact ih _

/-! ## Section C - the per-scale gap: pure instantiation -/

theorem r322_gap (N : ℕ) (z : ℕ → ℂ) (wl : ℂ) (ρ : ℝ) (hwl : ‖wl‖ ≤ ρ)
    (m k : ℕ) (v : EuclideanSpace ℂ (Fin (N + 2))) :
    ‖(r319_TQf (r320_T N z (r321_wm wl m)) (r322_Pm N m))^[k] v‖ ≤ ρ ^ k * ‖v‖ := by
  rw [r322_TQ_iter_eq]
  exact r321_gap N z (r321_wm wl m) ρ (r321_wm_abs wl ρ hwl m) m k v

/-! ## Section D - the new stone: the flowed projection's iterate difference -/

theorem r322_iter_diff_zero (N : ℕ) (m : ℕ)
    (x : EuclideanSpace ℂ (Fin (N + 2))) :
    ‖(r319_Q (r322_Pm N m)) x - (r319_Q (r320_P N)) x‖ * ((m : ℝ) + 2)
      = ‖x (Fin.last (N + 1))‖ := by
  have hsplit : (r319_Q (r322_Pm N m)) x - (r319_Q (r320_P N)) x
      = -((r322_Pm N m) x - (r320_P N) x) := by
    rw [r319_Q_app, r319_Q_app]
    abel
  rw [hsplit, norm_neg]
  exact r322_pm_flow N m x

theorem r322_iter_diff (N : ℕ) (z z' : ℕ → ℂ) (wl : ℂ) (ρ : ℝ) (hρ0 : 0 ≤ ρ)
    (hwl : ‖wl‖ ≤ ρ) (m k : ℕ) (x : EuclideanSpace ℂ (Fin (N + 2))) :
    ‖(r319_TQf (r320_T N z (r321_wm wl m)) (r322_Pm N m))^[k + 1]
        ((r319_Q (r322_Pm N m)) x)
      - (r319_TQf (r320_T N z' wl) (r320_P N))^[k + 1]
        ((r319_Q (r320_P N)) x)‖ * ((m : ℝ) + 2)
      ≤ (2 * (k : ℝ) + 3) * ρ ^ (k + 1) * ‖x‖ := by
  let qm := (r319_Q (r322_Pm N m)) x
  let q0 := (r319_Q (r320_P N)) x
  let F2 := r319_TQf (r320_T N z (r321_wm (r321_wm wl m) m)) (r320_P N)
  let F1 := r319_TQf (r320_T N z (r321_wm wl m)) (r320_P N)
  let F0 := r319_TQf (r320_T N z' wl) (r320_P N)
  have hD : qm = q0 + (qm - q0) := by abel
  have hadd : F2^[k + 1] (q0 + (qm - q0))
      = F2^[k + 1] q0 + F2^[k + 1] (qm - q0) :=
    r319_iter_add_gen (r319_TQf_add _ _) (k + 1) q0 (qm - q0)
  rw [r322_TQ_iter_eq]
  change ‖F2^[k + 1] qm - F0^[k + 1] q0‖ * ((m : ℝ) + 2) ≤ _
  rw [hD, hadd]
  have seat : ‖F2^[k + 1] (qm - q0)‖ * ((m : ℝ) + 2)
      ≤ ρ ^ (k + 1) * ‖x‖ := by
    have g1 : ‖F2^[k + 1] (qm - q0)‖ ≤ ρ ^ (k + 1) * ‖qm - q0‖ :=
      r321_gap N z (r321_wm wl m) ρ (r321_wm_abs wl ρ hwl m) m (k + 1) (qm - q0)
    have g2 : ‖qm - q0‖ * ((m : ℝ) + 2) = ‖x (Fin.last (N + 1))‖ :=
      r322_iter_diff_zero N m x
    have g3 : ‖x (Fin.last (N + 1))‖ ≤ ‖x‖ := r320_coord_le N x _
    calc ‖F2^[k + 1] (qm - q0)‖ * ((m : ℝ) + 2)
        ≤ (ρ ^ (k + 1) * ‖qm - q0‖) * ((m : ℝ) + 2) :=
          mul_le_mul_of_nonneg_right g1 (by positivity)
      _ = ρ ^ (k + 1) * (‖qm - q0‖ * ((m : ℝ) + 2)) := by ring
      _ = ρ ^ (k + 1) * ‖x (Fin.last (N + 1))‖ := by rw [g2]
      _ ≤ ρ ^ (k + 1) * ‖x‖ := mul_le_mul_of_nonneg_left g3 (pow_nonneg hρ0 (k + 1))
  have m1' : ‖F2^[k + 1] q0 - F1^[k + 1] q0‖ * ((m : ℝ) + 2)
      ≤ ((k : ℝ) + 1) * ρ ^ (k + 1) * ‖x‖ := by
    have m1 := r321_iter_diff N z z (r321_wm wl m) ρ hρ0
      (r321_wm_abs wl ρ hwl m) m k q0
    have hwm : ‖r321_wm wl m‖ ≤ ρ := r321_wm_abs wl ρ hwl m
    have hqx : ‖q0‖ ≤ ‖x‖ := r320_Q_norm N x
    have hnn : (0 : ℝ) ≤ ((k : ℝ) + 1) * ρ ^ k :=
      mul_nonneg (by positivity) (pow_nonneg hρ0 k)
    calc ‖F2^[k + 1] q0 - F1^[k + 1] q0‖ * ((m : ℝ) + 2)
        ≤ ((k : ℝ) + 1) * ρ ^ k * ‖r321_wm wl m‖ * ‖q0‖ := m1
      _ ≤ ((k : ℝ) + 1) * ρ ^ k * ρ * ‖q0‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwm hnn) (norm_nonneg _)
      _ = ((k : ℝ) + 1) * ρ ^ (k + 1) * ‖q0‖ := by rw [pow_succ ρ k]; ring
      _ ≤ ((k : ℝ) + 1) * ρ ^ (k + 1) * ‖x‖ :=
          mul_le_mul_of_nonneg_left hqx
            (mul_nonneg (by positivity) (pow_nonneg hρ0 (k + 1)))
  have m2 : ‖F1^[k + 1] q0 - F0^[k + 1] q0‖ * ((m : ℝ) + 2)
      ≤ ((k : ℝ) + 1) * ρ ^ (k + 1) * ‖x‖ := by
    have h2 := r321_iter_diff N z z' wl ρ hρ0 hwl m k q0
    have hqx : ‖q0‖ ≤ ‖x‖ := r320_Q_norm N x
    have hnn : (0 : ℝ) ≤ ((k : ℝ) + 1) * ρ ^ k :=
      mul_nonneg (by positivity) (pow_nonneg hρ0 k)
    calc ‖F1^[k + 1] q0 - F0^[k + 1] q0‖ * ((m : ℝ) + 2)
        ≤ ((k : ℝ) + 1) * ρ ^ k * ‖wl‖ * ‖q0‖ := h2
      _ ≤ ((k : ℝ) + 1) * ρ ^ k * ρ * ‖q0‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwl hnn) (norm_nonneg _)
      _ = ((k : ℝ) + 1) * ρ ^ (k + 1) * ‖q0‖ := by rw [pow_succ ρ k]; ring
      _ ≤ ((k : ℝ) + 1) * ρ ^ (k + 1) * ‖x‖ :=
          mul_le_mul_of_nonneg_left hqx
            (mul_nonneg (by positivity) (pow_nonneg hρ0 (k + 1)))
  have hsp : F2^[k + 1] q0 + F2^[k + 1] (qm - q0) - F0^[k + 1] q0
      = F2^[k + 1] (qm - q0) + (F2^[k + 1] q0 - F1^[k + 1] q0)
        + (F1^[k + 1] q0 - F0^[k + 1] q0) := by abel
  rw [hsp]
  have hn1 : ‖F2^[k + 1] (qm - q0) + (F2^[k + 1] q0 - F1^[k + 1] q0)
        + (F1^[k + 1] q0 - F0^[k + 1] q0)‖
      ≤ ‖F2^[k + 1] (qm - q0)‖ + ‖F2^[k + 1] q0 - F1^[k + 1] q0‖
        + ‖F1^[k + 1] q0 - F0^[k + 1] q0‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  calc ‖F2^[k + 1] (qm - q0) + (F2^[k + 1] q0 - F1^[k + 1] q0)
        + (F1^[k + 1] q0 - F0^[k + 1] q0)‖ * ((m : ℝ) + 2)
      ≤ (‖F2^[k + 1] (qm - q0)‖ + ‖F2^[k + 1] q0 - F1^[k + 1] q0‖
          + ‖F1^[k + 1] q0 - F0^[k + 1] q0‖) * ((m : ℝ) + 2) :=
        mul_le_mul_of_nonneg_right hn1 (by positivity)
    _ = (‖F2^[k + 1] (qm - q0)‖ * ((m : ℝ) + 2))
        + (‖F2^[k + 1] q0 - F1^[k + 1] q0‖ * ((m : ℝ) + 2))
        + (‖F1^[k + 1] q0 - F0^[k + 1] q0‖ * ((m : ℝ) + 2)) := by ring
    _ ≤ (ρ ^ (k + 1) * ‖x‖)
        + (((k : ℝ) + 1) * ρ ^ (k + 1) * ‖x‖)
        + (((k : ℝ) + 1) * ρ ^ (k + 1) * ‖x‖) :=
          add_le_add (add_le_add seat m1') m2
    _ = (2 * (k : ℝ) + 3) * ρ ^ (k + 1) * ‖x‖ := by ring

theorem r322_b_conv (N : ℕ) (zz : ℕ → ℕ → ℂ) (zl' : ℕ → ℂ) (wl : ℂ) (ρ : ℝ)
    (hρ0 : 0 ≤ ρ) (hwl : ‖wl‖ ≤ ρ)
    (cw : ℕ → (Fin (N + 2) → ℂ)) (hcw : ∀ i j, ‖cw i j‖ ≤ 1)
    (x : EuclideanSpace ℂ (Fin (N + 2))) (i k : ℕ) (ε' : ℝ) (hε' : 0 < ε') :
    ∃ Mr : ℕ, ∀ m : ℕ, Mr ≤ m →
      ‖(r320_b N cw i) ((r319_TQf (r320_T N (zz m) (r321_wm wl m)) (r322_Pm N m))^[k]
            ((r319_Q (r322_Pm N m)) x))
        - (r320_b N cw i) ((r319_TQf (r320_T N zl' wl) (r320_P N))^[k]
            ((r319_Q (r320_P N)) x))‖ < ε' := by
  cases k with
  | zero =>
      refine ⟨Nat.ceil ((N + 2 : ℝ) * ‖x‖ / ε'), fun m hm => ?_⟩
      rw [Function.iterate_zero_apply, Function.iterate_zero_apply]
      have hsplit : (r320_b N cw i) ((r319_Q (r322_Pm N m)) x)
            - (r320_b N cw i) ((r319_Q (r320_P N)) x)
          = (r320_b N cw i) ((r319_Q (r322_Pm N m)) x - (r319_Q (r320_P N)) x) :=
        (map_sub _ _ _).symm
      rw [hsplit]
      have h1 : ‖(r320_b N cw i) ((r319_Q (r322_Pm N m)) x - (r319_Q (r320_P N)) x)‖
          ≤ (N + 2 : ℝ) * ‖(r319_Q (r322_Pm N m)) x - (r319_Q (r320_P N)) x‖ :=
        r320_b_bound N cw i hcw _
      have h2 : ‖(r319_Q (r322_Pm N m)) x - (r319_Q (r320_P N)) x‖ * ((m : ℝ) + 2)
          = ‖x (Fin.last (N + 1))‖ := r322_iter_diff_zero N m x
      have h3' : ‖x (Fin.last (N + 1))‖ ≤ ‖x‖ := r320_coord_le N x _
      have hpos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have hw : (N + 2 : ℝ) * ‖x‖ ≤ (m : ℝ) * ε' := by
        have hc := Nat.le_ceil ((N + 2 : ℝ) * ‖x‖ / ε')
        have hcast : ((Nat.ceil ((N + 2 : ℝ) * ‖x‖ / ε') : ℕ) : ℝ) ≤ (m : ℝ) :=
          Nat.cast_le.mpr hm
        have hdiv : (N + 2 : ℝ) * ‖x‖ / ε' ≤ (m : ℝ) := le_trans hc hcast
        have hmul : (N + 2 : ℝ) * ‖x‖
            = ((N + 2 : ℝ) * ‖x‖ / ε') * ε' := (div_mul_cancel₀ _ (ne_of_gt hε')).symm
        rw [hmul]
        exact mul_le_mul_of_nonneg_right hdiv hε'.le
      have hcrux : ‖(r320_b N cw i) ((r319_Q (r322_Pm N m)) x - (r319_Q (r320_P N)) x)‖
          * ((m : ℝ) + 2) ≤ (m : ℝ) * ε' := by
        calc ‖(r320_b N cw i) ((r319_Q (r322_Pm N m)) x - (r319_Q (r320_P N)) x)‖
                * ((m : ℝ) + 2)
            ≤ ((N + 2 : ℝ) * ‖(r319_Q (r322_Pm N m)) x - (r319_Q (r320_P N)) x‖)
                * ((m : ℝ) + 2) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = (N + 2 : ℝ)
              * (‖(r319_Q (r322_Pm N m)) x - (r319_Q (r320_P N)) x‖ * ((m : ℝ) + 2)) := by
              ring
          _ = (N + 2 : ℝ) * ‖x (Fin.last (N + 1))‖ := by rw [h2]
          _ ≤ (N + 2 : ℝ) * ‖x‖ := mul_le_mul_of_nonneg_left h3' (by positivity)
          _ ≤ (m : ℝ) * ε' := hw
      by_contra hne
      push Not at hne
      have h4 := mul_le_mul_of_nonneg_right hne hpos.le
      have h5 : (m : ℝ) * ε' < ((m : ℝ) + 2) * ε' := by nlinarith
      linarith
  | succ k' =>
      have hkey : ∀ m : ℕ,
          ‖(r320_b N cw i) ((r319_TQf (r320_T N (zz m) (r321_wm wl m)) (r322_Pm N m))^[k' + 1]
                ((r319_Q (r322_Pm N m)) x))
            - (r320_b N cw i) ((r319_TQf (r320_T N zl' wl) (r320_P N))^[k' + 1]
                ((r319_Q (r320_P N)) x))‖ * ((m : ℝ) + 2)
          ≤ (N + 2 : ℝ) * (2 * (k' : ℝ) + 3) * ρ ^ (k' + 1) * ‖x‖ := by
        intro m
        have hsplit : (r320_b N cw i) ((r319_TQf (r320_T N (zz m) (r321_wm wl m))
                (r322_Pm N m))^[k' + 1] ((r319_Q (r322_Pm N m)) x))
              - (r320_b N cw i) ((r319_TQf (r320_T N zl' wl) (r320_P N))^[k' + 1]
                ((r319_Q (r320_P N)) x))
            = (r320_b N cw i) ((r319_TQf (r320_T N (zz m) (r321_wm wl m)) (r322_Pm N m))^[k' + 1]
                ((r319_Q (r322_Pm N m)) x)
              - (r319_TQf (r320_T N zl' wl) (r320_P N))^[k' + 1]
                ((r319_Q (r320_P N)) x)) := (map_sub _ _ _).symm
        have h1 : ‖(r320_b N cw i) ((r319_TQf (r320_T N (zz m) (r321_wm wl m)) (r322_Pm N m))^[k' + 1]
                ((r319_Q (r322_Pm N m)) x)
              - (r319_TQf (r320_T N zl' wl) (r320_P N))^[k' + 1]
                ((r319_Q (r320_P N)) x))‖
            ≤ (N + 2 : ℝ)
              * ‖(r319_TQf (r320_T N (zz m) (r321_wm wl m)) (r322_Pm N m))^[k' + 1]
                  ((r319_Q (r322_Pm N m)) x)
                - (r319_TQf (r320_T N zl' wl) (r320_P N))^[k' + 1]
                  ((r319_Q (r320_P N)) x)‖ :=
          r320_b_bound N cw i hcw _
        have h2 := r322_iter_diff N (zz m) zl' wl ρ hρ0 hwl m k' x
        calc ‖(r320_b N cw i) ((r319_TQf (r320_T N (zz m) (r321_wm wl m)) (r322_Pm N m))^[k' + 1]
                  ((r319_Q (r322_Pm N m)) x))
                - (r320_b N cw i) ((r319_TQf (r320_T N zl' wl) (r320_P N))^[k' + 1]
                  ((r319_Q (r320_P N)) x))‖ * ((m : ℝ) + 2)
            = ‖(r320_b N cw i) ((r319_TQf (r320_T N (zz m) (r321_wm wl m)) (r322_Pm N m))^[k' + 1]
                  ((r319_Q (r322_Pm N m)) x)
                - (r319_TQf (r320_T N zl' wl) (r320_P N))^[k' + 1]
                  ((r319_Q (r320_P N)) x))‖ * ((m : ℝ) + 2) := by rw [hsplit]
          _ ≤ ((N + 2 : ℝ)
              * ‖(r319_TQf (r320_T N (zz m) (r321_wm wl m)) (r322_Pm N m))^[k' + 1]
                  ((r319_Q (r322_Pm N m)) x)
                - (r319_TQf (r320_T N zl' wl) (r320_P N))^[k' + 1]
                  ((r319_Q (r320_P N)) x)‖) * ((m : ℝ) + 2) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = (N + 2 : ℝ)
              * (‖(r319_TQf (r320_T N (zz m) (r321_wm wl m)) (r322_Pm N m))^[k' + 1]
                  ((r319_Q (r322_Pm N m)) x)
                - (r319_TQf (r320_T N zl' wl) (r320_P N))^[k' + 1]
                  ((r319_Q (r320_P N)) x)‖ * ((m : ℝ) + 2)) := by ring
          _ ≤ (N + 2 : ℝ) * ((2 * (k' : ℝ) + 3) * ρ ^ (k' + 1) * ‖x‖) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = (N + 2 : ℝ) * (2 * (k' : ℝ) + 3) * ρ ^ (k' + 1) * ‖x‖ := by ring
      refine ⟨Nat.ceil ((N + 2 : ℝ) * (2 * (k' : ℝ) + 3) * ρ ^ (k' + 1) * ‖x‖ / ε'),
        fun m hm => ?_⟩
      have hpos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have hkeym := hkey m
      have h3 : (N + 2 : ℝ) * (2 * (k' : ℝ) + 3) * ρ ^ (k' + 1) * ‖x‖ ≤ (m : ℝ) * ε' := by
        have hc := Nat.le_ceil ((N + 2 : ℝ) * (2 * (k' : ℝ) + 3) * ρ ^ (k' + 1) * ‖x‖ / ε')
        have hcast : ((Nat.ceil ((N + 2 : ℝ) * (2 * (k' : ℝ) + 3) * ρ ^ (k' + 1)
            * ‖x‖ / ε') : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
        have hdiv : (N + 2 : ℝ) * (2 * (k' : ℝ) + 3) * ρ ^ (k' + 1) * ‖x‖ / ε'
            ≤ (m : ℝ) := le_trans hc hcast
        have hmul : (N + 2 : ℝ) * (2 * (k' : ℝ) + 3) * ρ ^ (k' + 1) * ‖x‖
            = ((N + 2 : ℝ) * (2 * (k' : ℝ) + 3) * ρ ^ (k' + 1) * ‖x‖ / ε') * ε' :=
          (div_mul_cancel₀ _ (ne_of_gt hε')).symm
        rw [hmul]
        exact mul_le_mul_of_nonneg_right hdiv hε'.le
      have hcrux : ‖(r320_b N cw i) ((r319_TQf (r320_T N (zz m) (r321_wm wl m)) (r322_Pm N m))^[k' + 1]
              ((r319_Q (r322_Pm N m)) x))
            - (r320_b N cw i) ((r319_TQf (r320_T N zl' wl) (r320_P N))^[k' + 1]
              ((r319_Q (r320_P N)) x))‖ * ((m : ℝ) + 2)
          ≤ (m : ℝ) * ε' := hkeym.trans h3
      by_contra hne
      push Not at hne
      have h4 := mul_le_mul_of_nonneg_right hne hpos.le
      have h5 : (m : ℝ) * ε' < ((m : ℝ) + 2) * ε' := by nlinarith
      linarith

/-! ## Section E - the whole flowed system's letters -/

theorem r322_letter_diff (N : ℕ) (zl : ℕ → ℂ) (wl : ℂ) (ρ : ℝ) (hρ0 : 0 ≤ ρ)
    (hzl : ∀ α, ‖zl α‖ ≤ ρ) (hwl : ‖wl‖ ≤ ρ)
    (cw : ℕ → (Fin (N + 2) → ℂ)) (hcw : ∀ i j, ‖cw i j‖ ≤ 1)
    (x : EuclideanSpace ℂ (Fin (N + 2))) (i k m : ℕ) :
    ‖(r320_b N cw i)
        ((r319_act (r320_T N (r320_zm zl m) (r321_wm wl m)))^[k + 1] x)
      - (r320_b N cw i)
        ((r319_act (r320_T N zl wl))^[k + 1] x)‖ * ((m : ℝ) + 2)
      ≤ (N + 2 : ℝ) * ((k : ℝ) + 1) * ρ ^ (k + 1) * ‖x‖ := by
  have hnn : (0 : ℝ) ≤ ((k : ℝ) + 1) * ρ ^ k :=
    mul_nonneg (by positivity) (pow_nonneg hρ0 k)
  have hper : ∀ j : Fin (N + 2),
      ‖((r319_act (r320_T N (r320_zm zl m) (r321_wm wl m)))^[k + 1] x
          - (r319_act (r320_T N zl wl))^[k + 1] x) j‖ * ((m : ℝ) + 2)
      ≤ ((k : ℝ) + 1) * ρ ^ (k + 1) * ‖x‖ := by
    intro j
    have hu : ((r319_act (r320_T N (r320_zm zl m) (r321_wm wl m)))^[k + 1] x
          - (r319_act (r320_T N zl wl))^[k + 1] x) j
        = (r320_ventry N (r320_zm zl m) (r321_wm wl m) j ^ (k + 1)
            - r320_ventry N zl wl j ^ (k + 1)) * x j := by
      change ((r319_act (r320_T N (r320_zm zl m) (r321_wm wl m)))^[k + 1] x) j
        - ((r319_act (r320_T N zl wl))^[k + 1] x) j = _
      rw [r320_iter_T, r320_iter_T, sub_mul]
    rw [hu, norm_mul]
    by_cases h : j.val < N + 1
    · rw [r320_ventry_principal N _ _ h, r320_ventry_principal N zl wl h]
      have e1 := r314_spectral_flow (r320_zm zl m j.val) (zl j.val) ρ hρ0
        (r320_flow_abs zl ρ hzl m j.val) (hzl j.val) k
      have e2 := r320_flow_mul zl m j.val
      have hA : ‖r320_zm zl m j.val ^ (k + 1) - zl j.val ^ (k + 1)‖ * ((m : ℝ) + 2)
          ≤ ((k : ℝ) + 1) * ρ ^ k * ‖zl j.val‖ := by
        calc ‖r320_zm zl m j.val ^ (k + 1) - zl j.val ^ (k + 1)‖ * ((m : ℝ) + 2)
            ≤ (((k : ℝ) + 1) * ρ ^ k * ‖r320_zm zl m j.val - zl j.val‖)
              * ((m : ℝ) + 2) :=
              mul_le_mul_of_nonneg_right e1 (by positivity)
          _ = ((k : ℝ) + 1) * ρ ^ k
              * (‖r320_zm zl m j.val - zl j.val‖ * ((m : ℝ) + 2)) := by ring
          _ = ((k : ℝ) + 1) * ρ ^ k * ‖zl j.val‖ := by rw [e2]
      have hx : ‖x j‖ ≤ ‖x‖ := r320_coord_le N x j
      calc ‖r320_zm zl m j.val ^ (k + 1) - zl j.val ^ (k + 1)‖ * ‖x j‖
            * ((m : ℝ) + 2)
          = ‖r320_zm zl m j.val ^ (k + 1) - zl j.val ^ (k + 1)‖ * ((m : ℝ) + 2)
            * ‖x j‖ := by ring
        _ ≤ ((k : ℝ) + 1) * ρ ^ k * ‖zl j.val‖ * ‖x j‖ :=
            mul_le_mul_of_nonneg_right hA (norm_nonneg _)
        _ ≤ ((k : ℝ) + 1) * ρ ^ k * ρ * ‖x j‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            exact mul_le_mul_of_nonneg_left (hzl j.val) hnn
        _ ≤ ((k : ℝ) + 1) * ρ ^ k * ρ * ‖x‖ :=
            mul_le_mul_of_nonneg_left hx (mul_nonneg hnn hρ0)
        _ = ((k : ℝ) + 1) * ρ ^ (k + 1) * ‖x‖ := by rw [pow_succ ρ k]; ring
    · rw [r320_ventry_complement N _ _ h, r320_ventry_complement N zl wl h]
      have e1 := r314_spectral_flow (r321_wm wl m) wl ρ hρ0
        (r321_wm_abs wl ρ hwl m) hwl k
      have e2 := r321_wm_mul wl m
      have hA : ‖r321_wm wl m ^ (k + 1) - wl ^ (k + 1)‖ * ((m : ℝ) + 2)
          ≤ ((k : ℝ) + 1) * ρ ^ k * ‖wl‖ := by
        calc ‖r321_wm wl m ^ (k + 1) - wl ^ (k + 1)‖ * ((m : ℝ) + 2)
            ≤ (((k : ℝ) + 1) * ρ ^ k * ‖r321_wm wl m - wl‖)
              * ((m : ℝ) + 2) :=
              mul_le_mul_of_nonneg_right e1 (by positivity)
          _ = ((k : ℝ) + 1) * ρ ^ k
              * (‖r321_wm wl m - wl‖ * ((m : ℝ) + 2)) := by ring
          _ = ((k : ℝ) + 1) * ρ ^ k * ‖wl‖ := by rw [e2]
      have hx : ‖x j‖ ≤ ‖x‖ := r320_coord_le N x j
      calc ‖r321_wm wl m ^ (k + 1) - wl ^ (k + 1)‖ * ‖x j‖ * ((m : ℝ) + 2)
          = ‖r321_wm wl m ^ (k + 1) - wl ^ (k + 1)‖ * ((m : ℝ) + 2)
            * ‖x j‖ := by ring
        _ ≤ ((k : ℝ) + 1) * ρ ^ k * ‖wl‖ * ‖x j‖ :=
            mul_le_mul_of_nonneg_right hA (norm_nonneg _)
        _ ≤ ((k : ℝ) + 1) * ρ ^ k * ρ * ‖x j‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            exact mul_le_mul_of_nonneg_left hwl hnn
        _ ≤ ((k : ℝ) + 1) * ρ ^ k * ρ * ‖x‖ :=
            mul_le_mul_of_nonneg_left hx (mul_nonneg hnn hρ0)
        _ = ((k : ℝ) + 1) * ρ ^ (k + 1) * ‖x‖ := by rw [pow_succ ρ k]; ring
  have hsplit : (r320_b N cw i)
      ((r319_act (r320_T N (r320_zm zl m) (r321_wm wl m)))^[k + 1] x)
      - (r320_b N cw i) ((r319_act (r320_T N zl wl))^[k + 1] x)
      = (r320_b N cw i)
        ((r319_act (r320_T N (r320_zm zl m) (r321_wm wl m)))^[k + 1] x
          - (r319_act (r320_T N zl wl))^[k + 1] x) :=
    (map_sub _ _ _).symm
  rw [hsplit, r320_b_apply]
  have h1 : ‖∑ j : Fin (N + 2), cw i j
      * ((r319_act (r320_T N (r320_zm zl m) (r321_wm wl m)))^[k + 1] x
          - (r319_act (r320_T N zl wl))^[k + 1] x) j‖
      ≤ ∑ j : Fin (N + 2), ‖cw i j
      * ((r319_act (r320_T N (r320_zm zl m) (r321_wm wl m)))^[k + 1] x
          - (r319_act (r320_T N zl wl))^[k + 1] x) j‖ :=
    norm_sum_le _ _
  have h2 : ∑ j : Fin (N + 2), ‖cw i j
      * ((r319_act (r320_T N (r320_zm zl m) (r321_wm wl m)))^[k + 1] x
          - (r319_act (r320_T N zl wl))^[k + 1] x) j‖ * ((m : ℝ) + 2)
      ≤ ∑ j : Fin (N + 2),
          (1 : ℝ) * (((k : ℝ) + 1) * ρ ^ (k + 1) * ‖x‖) := by
    apply Finset.sum_le_sum
    intro j _
    rw [norm_mul]
    have hp := hper j
    have hc := hcw i j
    calc ‖cw i j‖ * ‖((r319_act (r320_T N (r320_zm zl m) (r321_wm wl m)))^[k + 1] x
            - (r319_act (r320_T N zl wl))^[k + 1] x) j‖ * ((m : ℝ) + 2)
        = ‖cw i j‖ * (‖((r319_act (r320_T N (r320_zm zl m) (r321_wm wl m)))^[k + 1] x
            - (r319_act (r320_T N zl wl))^[k + 1] x) j‖ * ((m : ℝ) + 2)) := by ring
      _ ≤ ‖cw i j‖ * (((k : ℝ) + 1) * ρ ^ (k + 1) * ‖x‖) :=
          mul_le_mul_of_nonneg_left hp (norm_nonneg _)
      _ ≤ (1 : ℝ) * (((k : ℝ) + 1) * ρ ^ (k + 1) * ‖x‖) :=
          mul_le_mul_of_nonneg_right hc
            (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hρ0 (k + 1)))
              (norm_nonneg _))
  have h3 : ∑ j : Fin (N + 2),
      (1 : ℝ) * (((k : ℝ) + 1) * ρ ^ (k + 1) * ‖x‖)
      = (N + 2 : ℝ) * ((k : ℝ) + 1) * ρ ^ (k + 1) * ‖x‖ := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_mul]
    push_cast; ring
  calc ‖∑ j : Fin (N + 2), cw i j
        * ((r319_act (r320_T N (r320_zm zl m) (r321_wm wl m)))^[k + 1] x
          - (r319_act (r320_T N zl wl))^[k + 1] x) j‖ * ((m : ℝ) + 2)
      ≤ (∑ j : Fin (N + 2), ‖cw i j
          * ((r319_act (r320_T N (r320_zm zl m) (r321_wm wl m)))^[k + 1] x
              - (r319_act (r320_T N zl wl))^[k + 1] x) j‖) * ((m : ℝ) + 2) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = ∑ j : Fin (N + 2), ‖cw i j
          * ((r319_act (r320_T N (r320_zm zl m) (r321_wm wl m)))^[k + 1] x
              - (r319_act (r320_T N zl wl))^[k + 1] x) j‖ * ((m : ℝ) + 2) :=
        Finset.sum_mul _ _ _
    _ ≤ ∑ j : Fin (N + 2),
          (1 : ℝ) * (((k : ℝ) + 1) * ρ ^ (k + 1) * ‖x‖) := h2
    _ = (N + 2 : ℝ) * ((k : ℝ) + 1) * ρ ^ (k + 1) * ‖x‖ := h3

theorem r322_letter_conv (N : ℕ) (zl : ℕ → ℂ) (wl : ℂ) (ρ : ℝ) (hρ0 : 0 ≤ ρ)
    (hzl : ∀ α, ‖zl α‖ ≤ ρ) (hwl : ‖wl‖ ≤ ρ)
    (cw : ℕ → (Fin (N + 2) → ℂ)) (hcw : ∀ i j, ‖cw i j‖ ≤ 1)
    (x : EuclideanSpace ℂ (Fin (N + 2))) (i k : ℕ) (ε' : ℝ) (hε' : 0 < ε') :
    ∃ Ml : ℕ, ∀ m : ℕ, Ml ≤ m →
      ‖(r320_b N cw i)
          ((r319_act (r320_T N (r320_zm zl m) (r321_wm wl m)))^[k + 1] x)
        - (r320_b N cw i)
          ((r319_act (r320_T N zl wl))^[k + 1] x)‖ < ε' := by
  refine ⟨Nat.ceil ((N + 2 : ℝ) * ((k : ℝ) + 1) * ρ ^ (k + 1) * ‖x‖ / ε'),
    fun m hm => ?_⟩
  have hpos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have hkey := r322_letter_diff N zl wl ρ hρ0 hzl hwl cw hcw x i k m
  have h3 : (N + 2 : ℝ) * ((k : ℝ) + 1) * ρ ^ (k + 1) * ‖x‖ ≤ (m : ℝ) * ε' := by
    have hc := Nat.le_ceil ((N + 2 : ℝ) * ((k : ℝ) + 1) * ρ ^ (k + 1) * ‖x‖ / ε')
    have hcast : ((Nat.ceil ((N + 2 : ℝ) * ((k : ℝ) + 1) * ρ ^ (k + 1) * ‖x‖
        / ε') : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
    have hdiv : (N + 2 : ℝ) * ((k : ℝ) + 1) * ρ ^ (k + 1) * ‖x‖ / ε'
        ≤ (m : ℝ) := le_trans hc hcast
    have hmul : (N + 2 : ℝ) * ((k : ℝ) + 1) * ρ ^ (k + 1) * ‖x‖
        = ((N + 2 : ℝ) * ((k : ℝ) + 1) * ρ ^ (k + 1) * ‖x‖ / ε') * ε' :=
        (div_mul_cancel₀ _ (ne_of_gt hε')).symm
    rw [hmul]
    exact mul_le_mul_of_nonneg_right hdiv hε'.le
  have hcrux : ‖(r320_b N cw i)
        ((r319_act (r320_T N (r320_zm zl m) (r321_wm wl m)))^[k + 1] x)
      - (r320_b N cw i)
        ((r319_act (r320_T N zl wl))^[k + 1] x)‖ * ((m : ℝ) + 2)
      ≤ (m : ℝ) * ε' := hkey.trans h3
  by_contra hne
  push Not at hne
  have h4 := mul_le_mul_of_nonneg_right hne hpos.le
  have h5 : (m : ℝ) * ε' < ((m : ℝ) + 2) * ε' := by nlinarith
  linarith

/-! ## Section F - the notary -/

#print axioms r322_pentry_principal
#print axioms r322_pentry_complement
#print axioms r322_Pm_apply
#print axioms r322_pm_flow
#print axioms r322_pm_conv
#print axioms r322_Qm_app
#print axioms r322_TQf_eq
#print axioms r322_TQ_iter_eq
#print axioms r322_gap
#print axioms r322_iter_diff_zero
#print axioms r322_iter_diff
#print axioms r322_b_conv
#print axioms r322_letter_diff
#print axioms r322_letter_conv

end

end FlowingProjection
