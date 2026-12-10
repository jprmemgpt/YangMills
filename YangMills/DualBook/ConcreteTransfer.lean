/-
R320 - ConcreteTransfer: THE CONCRETE HILBERT-SPACE TRANSFER OPERATOR (Phase 4, first stone).
Patched for Monty: LinearMap.toContinuousLinearMap + EuclideanSpace.norm_eq.
-/

import YangMills.DualBook.OperatorLevel

namespace ConcreteTransfer

noncomputable section

open ScaleFusion TailDecay TsumBound HeadTail TruncError CutFormula CauchyLimit GeneralVolume UVUniform EnvelopeFamily SpectralFlow MultiBlock MultiEigen SpectralTail OperatorLevel

/-! ## Section A - the concrete slice: entries, operator, projection -/

def r320_ventry (N : ℕ) (z : ℕ → ℂ) (w : ℂ) : Fin (N + 2) → ℂ :=
  fun j => if j.val < N + 1 then z j.val else w

def r320_pentry (N : ℕ) : Fin (N + 2) → ℂ :=
  fun j => if j.val < N + 1 then 1 else 0

def r320_T (N : ℕ) (z : ℕ → ℂ) (w : ℂ) :
    EuclideanSpace ℂ (Fin (N + 2)) →L[ℂ] EuclideanSpace ℂ (Fin (N + 2)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => (EuclideanSpace.equiv (Fin (N + 2)) ℂ).symm (fun j => r320_ventry N z w j * v j)
      map_add' := fun x y => by ext j; simp [mul_add]
      map_smul' := fun c x => by ext j; simp [mul_left_comm] }

def r320_P (N : ℕ) :
    EuclideanSpace ℂ (Fin (N + 2)) →L[ℂ] EuclideanSpace ℂ (Fin (N + 2)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => (EuclideanSpace.equiv (Fin (N + 2)) ℂ).symm (fun j => r320_pentry N j * v j)
      map_add' := fun x y => by ext j; simp [mul_add]
      map_smul' := fun c x => by ext j; simp [mul_left_comm] }

theorem r320_ventry_principal (N : ℕ) (z : ℕ → ℂ) (w : ℂ) {j : Fin (N + 2)}
    (h : j.val < N + 1) : r320_ventry N z w j = z j.val := ite_eq_left h

theorem r320_ventry_complement (N : ℕ) (z : ℕ → ℂ) (w : ℂ) {j : Fin (N + 2)}
    (h : ¬ j.val < N + 1) : r320_ventry N z w j = w := ite_eq_right h

theorem r320_pentry_principal (N : ℕ) {j : Fin (N + 2)}
    (h : j.val < N + 1) : r320_pentry N j = 1 := ite_eq_left h

theorem r320_pentry_complement (N : ℕ) {j : Fin (N + 2)}
    (h : ¬ j.val < N + 1) : r320_pentry N j = 0 := ite_eq_right h

theorem r320_act_app {N : ℕ}
    (T : EuclideanSpace ℂ (Fin (N + 2)) →L[ℂ] EuclideanSpace ℂ (Fin (N + 2)))
    (u : EuclideanSpace ℂ (Fin (N + 2))) : (r319_act T) u = T u := rfl

theorem r320_diag_apply (N : ℕ) (z : ℕ → ℂ) (w : ℂ)
    (v : EuclideanSpace ℂ (Fin (N + 2))) (j : Fin (N + 2)) :
    (r320_T N z w) v j = r320_ventry N z w j * v j := rfl

theorem r320_P_apply (N : ℕ)
    (v : EuclideanSpace ℂ (Fin (N + 2))) (j : Fin (N + 2)) :
    (r320_P N) v j = r320_pentry N j * v j := rfl

theorem r320_P_idem (N : ℕ) (v : EuclideanSpace ℂ (Fin (N + 2))) :
    r320_P N (r320_P N v) = r320_P N v := by
  ext j
  rw [r320_P_apply, r320_P_apply]
  by_cases h : j.val < N + 1
  · rw [r320_pentry_principal N h, one_mul]
  · rw [r320_pentry_complement N h, zero_mul, zero_mul]

theorem r320_PT_comm (N : ℕ) (z : ℕ → ℂ) (w : ℂ) (v : EuclideanSpace ℂ (Fin (N + 2))) :
    r320_P N (r320_T N z w v) = r320_T N z w (r320_P N v) := by
  ext j
  rw [r320_P_apply, r320_diag_apply, r320_diag_apply, r320_P_apply]
  ring

/-! ## Section B - the complement and the spectral gap -/

theorem r320_Q_app (N : ℕ) (v : EuclideanSpace ℂ (Fin (N + 2))) (j : Fin (N + 2)) :
    (r319_Q (r320_P N) v) j = if j.val < N + 1 then 0 else v j := by
  rw [r319_Q_app]
  change v j - (r320_P N v) j = _
  rw [r320_P_apply]
  by_cases h : j.val < N + 1
  · rw [r320_pentry_principal N h, one_mul, sub_self, ite_eq_left h]
  · rw [r320_pentry_complement N h, zero_mul, sub_zero, ite_eq_right h]

theorem r320_coord_le (N : ℕ) (v : EuclideanSpace ℂ (Fin (N + 2))) (j : Fin (N + 2)) :
    ‖v j‖ ≤ ‖v‖ := by
  rw [EuclideanSpace.norm_eq]
  have h1 : ‖v j‖ ^ 2 ≤ ∑ i : Fin (N + 2), ‖v i‖ ^ 2 :=
    Finset.single_le_sum (fun i _ => sq_nonneg ‖v i‖) (Finset.mem_univ j)
  have h2 := Real.sqrt_le_sqrt h1
  rwa [Real.sqrt_sq (norm_nonneg _)] at h2

theorem r320_Q_norm (N : ℕ) (v : EuclideanSpace ℂ (Fin (N + 2))) :
    ‖r319_Q (r320_P N) v‖ ≤ ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro j _
  rw [r320_Q_app]
  by_cases h : j.val < N + 1
  · rw [ite_eq_left h, norm_zero, zero_pow (by norm_num)]
    exact sq_nonneg _
  · rw [ite_eq_right h]

theorem r320_TQ_one (N : ℕ) (z : ℕ → ℂ) (w : ℂ) (v : EuclideanSpace ℂ (Fin (N + 2)))
    (j : Fin (N + 2)) :
    (r319_TQf (r320_T N z w) (r320_P N) v) j
      = if j.val < N + 1 then 0 else w * v j := by
  rw [r319_TQf_app, r320_diag_apply, r320_Q_app]
  by_cases h : j.val < N + 1
  · rw [r320_ventry_principal N z w h, ite_eq_left h, mul_zero, ite_eq_left h]
  · rw [r320_ventry_complement N z w h, ite_eq_right h, ite_eq_right h]

theorem r320_TQ_iter_pos (N : ℕ) (z : ℕ → ℂ) (w : ℂ) (k : ℕ)
    (v : EuclideanSpace ℂ (Fin (N + 2))) (j : Fin (N + 2)) :
    (r319_TQf (r320_T N z w) (r320_P N))^[k + 1] v j
      = if j.val < N + 1 then 0 else w ^ (k + 1) * v j := by
  induction k generalizing v with
  | zero => rw [Function.iterate_succ_apply, Function.iterate_zero_apply, pow_one, r320_TQ_one]
  | succ k ih =>
      rw [Function.iterate_succ_apply, ih]
      have hstep := r320_TQ_one N z w v j
      by_cases h : j.val < N + 1
      · rw [ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h] at hstep
        rw [ite_eq_right h, ite_eq_right h, hstep, pow_succ]; ring

theorem r320_gap (N : ℕ) (z : ℕ → ℂ) (w : ℂ) (ρ : ℝ) (hw : ‖w‖ ≤ ρ) (k : ℕ)
    (v : EuclideanSpace ℂ (Fin (N + 2))) :
    ‖(r319_TQf (r320_T N z w) (r320_P N))^[k] v‖ ≤ ρ ^ k * ‖v‖ := by
  cases k with
  | zero => rw [Function.iterate_zero_apply, pow_zero, one_mul]
  | succ k =>
      have hρ : 0 ≤ ρ := le_trans (norm_nonneg w) hw
      have hpow : ‖w‖ ^ (k + 1) ≤ ρ ^ (k + 1) := pow_le_pow_left₀ (norm_nonneg w) hw (k + 1)
      rw [EuclideanSpace.norm_eq]
      have hsum : ∑ j : Fin (N + 2), ‖(r319_TQf (r320_T N z w) (r320_P N))^[k + 1] v j‖ ^ 2
          = ‖w ^ (k + 1) * v (Fin.last (N + 1))‖ ^ 2 := by
        rw [Fin.sum_univ_castSucc]
        have hzero : ∑ i : Fin (N + 1), ‖(r319_TQf (r320_T N z w) (r320_P N))^[k + 1] v (Fin.castSucc i)‖ ^ 2 = 0 := by
          apply Finset.sum_eq_zero
          intro i _
          have hi : (Fin.castSucc i).val < N + 1 := i.isLt
          rw [r320_TQ_iter_pos, ite_eq_left hi, norm_zero, zero_pow (by norm_num)]
        rw [hzero, zero_add, r320_TQ_iter_pos]
        have hlast : ¬ (Fin.last (N + 1)).val < N + 1 := by simp [Fin.val_last]
        rw [ite_eq_right hlast]
      rw [hsum, Real.sqrt_sq (norm_nonneg _), norm_mul, norm_pow]
      have h2 := r320_coord_le N v (Fin.last (N + 1))
      exact (mul_le_mul_of_nonneg_left h2 (pow_nonneg (norm_nonneg w) (k + 1))).trans
        (mul_le_mul_of_nonneg_right hpow (norm_nonneg v))

/-! ## Section C - the observation channels -/

def r320_b (N : ℕ) (cw : ℕ → (Fin (N + 2) → ℂ)) (i : ℕ) :
    EuclideanSpace ℂ (Fin (N + 2)) →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => ∑ j : Fin (N + 2), cw i j * v j
      map_add' := fun x y => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by simp [Finset.mul_sum, mul_left_comm] }

theorem r320_b_apply (N : ℕ) (cw : ℕ → (Fin (N + 2) → ℂ)) (i : ℕ)
    (v : EuclideanSpace ℂ (Fin (N + 2))) :
    (r320_b N cw i) v = ∑ j : Fin (N + 2), cw i j * v j := rfl

theorem r320_b_bound (N : ℕ) (cw : ℕ → (Fin (N + 2) → ℂ)) (i : ℕ)
    (hcw : ∀ i j, ‖cw i j‖ ≤ 1) (v : EuclideanSpace ℂ (Fin (N + 2))) :
    ‖(r320_b N cw i) v‖ ≤ (N + 2 : ℝ) * ‖v‖ := by
  rw [r320_b_apply]
  have h1 : ‖∑ j : Fin (N + 2), cw i j * v j‖ ≤ ∑ j : Fin (N + 2), ‖cw i j * v j‖ :=
    norm_sum_le _ _
  have h2 : ∑ j : Fin (N + 2), ‖cw i j * v j‖ ≤ ∑ j : Fin (N + 2), (1 : ℝ) * ‖v‖ := by
    apply Finset.sum_le_sum
    intro j _
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (r320_coord_le N v j) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (hcw i j) (norm_nonneg v))
  have h3 : ∑ j : Fin (N + 2), (1 : ℝ) * ‖v‖ = (N + 2 : ℝ) * ‖v‖ := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_mul]
    push_cast; ring
  exact h1.trans (h2.trans (le_of_eq h3))

/-! ## Section D - the binding: the observed matrix elements ARE the letter -/

def r320_toCoord (N : ℕ) (α : ℕ) : Fin (N + 2) :=
  if h : α < N + 1 then Fin.castSucc (Fin.mk α h) else Fin.last (N + 1)

theorem r320_toCoord_val (N : ℕ) (α : Fin (N + 1)) :
    r320_toCoord N α.val = Fin.castSucc α := by
  have h : r320_toCoord N α.val = Fin.castSucc (Fin.mk α.val α.isLt) := dite_eq_left α.isLt
  exact h

def r320_amp (N : ℕ) (cw : ℕ → (Fin (N + 2) → ℂ)) (x : EuclideanSpace ℂ (Fin (N + 2)))
    (α i r : ℕ) : ℂ :=
  if r = 0 then cw i (r320_toCoord N α) * x (r320_toCoord N α) else 0

theorem r320_amp_zero (N : ℕ) (cw : ℕ → (Fin (N + 2) → ℂ))
    (x : EuclideanSpace ℂ (Fin (N + 2))) (α i : ℕ) :
    r320_amp N cw x α i 0 = cw i (r320_toCoord N α) * x (r320_toCoord N α) :=
  ite_eq_left rfl

theorem r320_amp_pos (N : ℕ) (cw : ℕ → (Fin (N + 2) → ℂ))
    (x : EuclideanSpace ℂ (Fin (N + 2))) (α i r : ℕ) (hr : r ≠ 0) :
    r320_amp N cw x α i r = 0 := ite_eq_right hr

theorem r320_L_one (a : ℕ → ℂ) (z : ℂ) (k : ℕ) :
    r315_L 1 a z k = z ^ k * a 0 := by
  rw [r315_L_eq, r315_shadow_succ, r315_shadow_zero, Nat.choose_zero_right,
    Nat.cast_one, one_mul, add_zero]

theorem r320_Tsum_eq_sum (N : ℕ) (a : ℕ → ℕ → ℕ → ℂ) (z : ℕ → ℂ) (i k : ℕ) :
    r317_Tsum (N + 1) (fun _ => 1) a z i k
      = ∑ α : Fin (N + 1), z α.val ^ k * a α.val i 0 := by
  induction N with
  | zero =>
      rw [r317_Tsum_succ, r317_Tsum_zero, r320_L_one, Fin.sum_univ_one]
      simp
  | succ N ih =>
      rw [r317_Tsum_succ, ih]
      conv_rhs => rw [Fin.sum_univ_castSucc]
      rw [Fin.val_last, r320_L_one, add_comm]
      rfl

theorem r320_iter_T (N : ℕ) (z : ℕ → ℂ) (w : ℂ) (k : ℕ)
    (u : EuclideanSpace ℂ (Fin (N + 2))) (j : Fin (N + 2)) :
    (r319_act (r320_T N z w))^[k] u j = r320_ventry N z w j ^ k * u j := by
  induction k generalizing u with
  | zero => rw [Function.iterate_zero_apply, pow_zero, one_mul]
  | succ k ih =>
      rw [Function.iterate_succ_apply, ih, r320_act_app, r320_diag_apply, pow_succ]; ring

theorem r320_bind (N : ℕ) (z : ℕ → ℂ) (w : ℂ) (cw : ℕ → (Fin (N + 2) → ℂ))
    (x : EuclideanSpace ℂ (Fin (N + 2))) (i k : ℕ) :
    (r320_b N cw i) ((r319_act (r320_T N z w))^[k] ((r320_P N) x))
      = r317_Tsum (N + 1) (fun _ => 1) (r320_amp N cw x) z i k := by
  have hcast : ∀ α : Fin (N + 1),
      cw i (Fin.castSucc α) * ((r319_act (r320_T N z w))^[k] ((r320_P N) x)) (Fin.castSucc α)
        = z α.val ^ k * r320_amp N cw x α.val i 0 := by
    intro α
    have hlt2 : (Fin.castSucc α).val < N + 1 := α.isLt
    rw [r320_iter_T, r320_P_apply, r320_pentry_principal N hlt2, one_mul,
      r320_ventry_principal N z w hlt2, r320_amp_zero, r320_toCoord_val N α]
    change cw i (Fin.castSucc α) * (z α.val ^ k * x (Fin.castSucc α)) = _
    ring
  have hlast : cw i (Fin.last (N + 1))
      * ((r319_act (r320_T N z w))^[k] ((r320_P N) x)) (Fin.last (N + 1)) = 0 := by
    have hlastn : ¬ (Fin.last (N + 1)).val < N + 1 := by simp [Fin.val_last]
    rw [r320_iter_T, r320_P_apply, r320_pentry_complement N hlastn, zero_mul, mul_zero, mul_zero]
  rw [r320_b_apply, r320_Tsum_eq_sum]
  conv_lhs => rw [Fin.sum_univ_castSucc]
  rw [hlast, add_zero]
  exact Finset.sum_congr rfl (fun α _ => hcast α)

/-! ## Section E - the flow: the lattice spacing's own arrival -/

def r320_zm (zl : ℕ → ℂ) (m α : ℕ) : ℂ := zl α * ((m + 1 : ℂ) / (m + 2 : ℂ))

theorem r320_flow_mul (zl : ℕ → ℂ) (m α : ℕ) :
    ‖r320_zm zl m α - zl α‖ * ((m : ℝ) + 2) = ‖zl α‖ := by
  have hne : ((m : ℂ) + 2) ≠ 0 := by
    have h1 : ((m : ℂ) + 2) = ((m + 2 : ℕ) : ℂ) := by push_cast; ring
    rw [h1]
    exact Nat.cast_ne_zero.mpr (by omega)
  have hz : r320_zm zl m α - zl α = -(zl α) / ((m : ℂ) + 2) := by
    simp only [r320_zm]
    field_simp [hne]
    ring
  rw [hz, norm_div, norm_neg]
  have hcast : ‖((m : ℂ) + 2)‖ = ((m : ℝ) + 2) := by
    have h1 : ((m : ℂ) + 2) = ((m + 2 : ℕ) : ℂ) := by push_cast; ring
    rw [h1, Complex.norm_natCast]
    push_cast; ring
  rw [hcast, div_mul_cancel₀ _ (by positivity)]

theorem r320_flow_abs (zl : ℕ → ℂ) (ρ : ℝ) (hzl : ∀ α, ‖zl α‖ ≤ ρ) (m α : ℕ) :
    ‖r320_zm zl m α‖ ≤ ρ := by
  have h1 : ‖r320_zm zl m α‖ = ‖zl α‖ * (((m : ℝ) + 1) / ((m : ℝ) + 2)) := by
    rw [r320_zm, norm_mul, norm_div]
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
  have h3 : ‖zl α‖ * (((m : ℝ) + 1) / ((m : ℝ) + 2)) ≤ ‖zl α‖ * 1 :=
    mul_le_mul_of_nonneg_left hle (norm_nonneg _)
  rw [mul_one] at h3
  rw [h1]
  exact h3.trans (hzl α)

theorem r320_flow_conv (zl : ℕ → ℂ) (ρ : ℝ) (hzl : ∀ α, ‖zl α‖ ≤ ρ)
    (α : ℕ) (ε' : ℝ) (hε' : 0 < ε') :
    ∃ Mz : ℕ, ∀ m : ℕ, Mz ≤ m → ‖r320_zm zl m α - zl α‖ < ε' := by
  refine ⟨Nat.ceil (ρ / ε'), fun m hm => ?_⟩
  have hpos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have h1 := r320_flow_mul zl m α
  have h2 : ‖zl α‖ ≤ ρ := hzl α
  have h3 : ρ ≤ (m : ℝ) * ε' := by
    have hc := Nat.le_ceil (ρ / ε')
    have hcast : ((Nat.ceil (ρ / ε') : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
    have hdiv : ρ / ε' ≤ (m : ℝ) := le_trans hc hcast
    have hmul : ρ = (ρ / ε') * ε' := (div_mul_cancel₀ ρ (ne_of_gt hε')).symm
    rw [hmul]
    exact mul_le_mul_of_nonneg_right hdiv hε'.le
  have hkey : ‖r320_zm zl m α - zl α‖ * ((m : ℝ) + 2) ≤ (m : ℝ) * ε' :=
    (le_of_eq h1).trans (h2.trans h3)
  by_contra hne
  push Not at hne
  have h4 := mul_le_mul_of_nonneg_right hne hpos.le
  have h5 : (m : ℝ) * ε' < ((m : ℝ) + 2) * ε' := by nlinarith
  linarith

/-! ## Section F - the payoffs: the hypotheses discharged whole -/

theorem r320_uv_concrete (N n : ℕ) (zc : ℕ → ℂ) (w : ℂ) (cw : ℕ → (Fin (N + 2) → ℂ))
    (x : EuclideanSpace ℂ (Fin (N + 2))) (ρ : ℝ) (hρ0 : 0 < ρ) (hρlt : ρ < 1)
    (hzz : ∀ α, ‖zc α‖ ≤ ρ) (hw : ‖w‖ ≤ ρ) (hcw : ∀ i j, ‖cw i j‖ ≤ 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
      |∑' k, r310_g n (fun i k => (r320_b N cw i) ((r319_act (r320_T N zc w))^[k] x)) k
        - ∑' k, r310_book n (fun i k => (r320_b N cw i) ((r319_act (r320_T N zc w))^[k] x)) j k|
        < ε := by
  obtain ⟨J, hJ⟩ := r319_uv_onecut n (N + 1) (fun _ => 1)
    (fun _ α i r => r320_amp N cw x α i r) (fun (_ : Unit) => zc)
    (fun α i r => ‖r320_amp N cw x α i r‖) (fun α i r => norm_nonneg _)
    (fun (_ : Unit) => r320_T N zc w) (fun (_ : Unit) => r320_P N) x (r320_b N cw)
    1 (N + 2 : ℝ) ρ zero_le_one (by positivity) hρ0 hρlt
    (fun _ v => r320_P_idem N v) (fun _ v => r320_PT_comm N zc w v)
    (fun _ α => hzz α)
    (fun _ α i r => le_of_eq rfl)
    (fun _ i k => r320_bind N zc w cw x i k)
    (fun _ k v => by rw [one_mul]; exact r320_gap N zc w ρ hw k v)
    (fun i v => r320_b_bound N cw i hcw v) (fun _ v => r320_Q_norm N v) ε hε
  exact ⟨J, fun j hj => hJ () j hj⟩

theorem r320_continuum_concrete (N n : ℕ) (zl : ℕ → ℂ) (w : ℂ)
    (cw : ℕ → (Fin (N + 2) → ℂ)) (x : EuclideanSpace ℂ (Fin (N + 2))) (ρ : ℝ)
    (hρ0 : 0 < ρ) (hρlt : ρ < 1) (hzl : ∀ α, ‖zl α‖ ≤ ρ) (hw : ‖w‖ ≤ ρ)
    (hcw : ∀ i j, ‖cw i j‖ ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, ∃ J : ℕ, ∀ m : ℕ, M ≤ m → ∀ j : ℕ, J ≤ j →
      |∑' k, r310_g n (fun i k => (r320_b N cw i) ((r319_act (r320_T N zl w))^[k] x)) k
        - ∑' k, r310_book n (fun i k => (r320_b N cw i) ((r319_act (r320_T N (r320_zm zl m) w))^[k] x)) j k|
        < ε :=
  r319_continuum n (N + 1) (fun _ => 1) (fun _ => le_refl 1)
    (fun _ α i r => r320_amp N cw x α i r) (r320_amp N cw x)
    (r320_zm zl) zl (fun α i r => ‖r320_amp N cw x α i r‖)
    (fun α i r => norm_nonneg _)
    1 (N + 2 : ℝ) ρ zero_le_one (by positivity) hρ0 hρlt
    (fun m α => r320_flow_abs zl ρ hzl m α) (fun α => hzl α)
    (fun α ε' hε' => r320_flow_conv zl ρ hzl α ε' hε')
    (fun m α i r => le_of_eq rfl)
    (fun α i r => le_of_eq rfl)
    (fun α i r ε' hε' => ⟨0, fun m _ => by rw [sub_self, norm_zero]; exact hε'⟩)
    (fun m => r320_T N (r320_zm zl m) w) (fun _ => r320_P N)
    (r320_T N zl w) (r320_P N) x (r320_b N cw)
    (fun _ v => r320_P_idem N v) (fun _ v => r320_PT_comm N _ w v)
    (fun v => r320_P_idem N v) (fun v => r320_PT_comm N _ w v)
    (fun m i k => r320_bind N (r320_zm zl m) w cw x i k)
    (fun i k => r320_bind N zl w cw x i k)
    (fun m k v => by rw [one_mul]; exact r320_gap N _ w ρ hw k v)
    (fun k v => by rw [one_mul]; exact r320_gap N zl w ρ hw k v)
    (fun i v => r320_b_bound N cw i hcw v)
    (fun _ v => r320_Q_norm N v) (fun v => r320_Q_norm N v)
    (fun i k ε' hε' => ⟨0, fun m _ => by
      have key : (r319_TQf (r320_T N (r320_zm zl m) w) (r320_P N))^[k]
          (r319_Q (r320_P N) x)
          = (r319_TQf (r320_T N zl w) (r320_P N))^[k] (r319_Q (r320_P N) x) := by
        cases k with
        | zero => rfl
        | succ k =>
            ext j
            rw [r320_TQ_iter_pos, r320_TQ_iter_pos]
      rw [key, sub_self, norm_zero]
      exact hε'⟩)
    ε hε

end

end ConcreteTransfer
