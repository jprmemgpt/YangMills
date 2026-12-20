/-
  R409 — THE TWO-PLAQUETTE ACTION STONE
  (THE SEVENTY-EIGHTH INFINITE-VOLUME STONE; 224TH MODULE.)

  1. THE FAMILY & TWO-FACE WEIGHT LAW (§1): `r409_sumV`, `r409_boltzmann`.
  2. THE LIFT MACHINERY & SITE EMBEDDINGS (§2): `r409_liftSet`,
     `r409_lift_card`, `r409_baseE`..`r409_eighthE`, `r409_01ne`.
  3. THE FIBRE AS A PI-FINSET (§3): `r409_pointSet`, `r409_fiber_eq_pi`,
     `r409_pi_closedℝ`, `r409_card_div_*`.
  4. PRODUCT SPLITS & RANK-8 CLOSING LAW (§4): `r409_prod_split4`,
     `r409_prod_split8`, `r409_wlaw3_1`, `r409_wlaw3_2`, `r409_wlaw6`.
  5. V-RESTRUCTURES & MEMBERSHIP COUNTS (§5–§6): `r409_vt1`, `r409_vt2`,
     `r409_vt12`, `r409_sum_factor2`.
  6. DIAGONAL & CROSS COUNTS (§7): `r409_diag_sum1`, `r409_diag_sum2`,
     `r409_diag_sum12`.
  7. FIBRE SUM, ENGINE & UNIFORM RE-DERIVATION (§8–§10): `r409_fiber_sum`,
     `r409_fiberRider_sum`, `r409_sigmaRider_sum`, `r409_pmf_fiber_sum`,
     `r409_mu_box_eq`, `r409_mu_cyl_eq`, `r409_mu_univ`, `r409_mu_unique`,
     `r409_nonuniform`, `r409_uniform_of_zero`,
     `r409_fiberRider_uniform_rederived`.

  Baseline: 0ad0286 (R408 GaugeCylinderPlaquette green, 223/223, 0 warnings,
  12/12 notary clean). Target: 224/224.
-/

import YangMills.DualBook.GaugeCylinderPlaquette
import Mathlib

noncomputable section
open scoped Classical ENNReal
namespace GaugeCylinderSum
open MeasureTheory GaugeThread CylinderZMod CylinderFraction GaugeCylinderMeasure
  GaugeCylinderMarginal GaugeCylinderFiber GaugeCylinderPremeasure
  GaugeCylinderAlgebra GaugeCylinderOuter GaugeCylinderCaratheodory
  GaugeCylinderGibbs GaugeCylinderPlaquette

/-! ### 1. The family and the exactly-solvable two-face weight law -/

private def r409_base (M : ℕ) : Fin 4 → ZMod M := fun _ => 0
private def r409_step (M : ℕ) : Fin 4 → ZMod M := fun i => if i = 0 then 1 else 0
private def r409_third (M : ℕ) : Fin 4 → ZMod M := fun i => if i = 1 then 1 else 0
private def r409_fourth (M : ℕ) : Fin 4 → ZMod M :=
  fun i => if i = 0 then 1 else if i = 1 then 1 else 0
private def r409_fifth (M : ℕ) : Fin 4 → ZMod M := fun i => if i = 2 then 1 else 0
private def r409_sixth (M : ℕ) : Fin 4 → ZMod M :=
  fun i => if i = 0 then 1 else if i = 2 then 1 else 0
private def r409_seventh (M : ℕ) : Fin 4 → ZMod M :=
  fun i => if i = 1 then 1 else if i = 2 then 1 else 0
private def r409_eighth (M : ℕ) : Fin 4 → ZMod M :=
  fun i => if i = 0 then 1 else if i = 1 then 1 else if i = 2 then 1 else 0

private def r409_agree1 {M : ℕ} (g : ((Fin 4 → ZMod M) → ZMod M)) : ℝ :=
  if g (r409_base M) = g (r409_step M) ∧ g (r409_step M) = g (r409_third M)
      ∧ g (r409_third M) = g (r409_fourth M) then 1 else 0

private def r409_agree2 {M : ℕ} (g : ((Fin 4 → ZMod M) → ZMod M)) : ℝ :=
  if g (r409_fifth M) = g (r409_sixth M) ∧ g (r409_sixth M) = g (r409_seventh M)
      ∧ g (r409_seventh M) = g (r409_eighth M) then 1 else 0

def r409_sumV (β k : ℝ) (M : ℕ) (g : ((Fin 4 → ZMod M) → ZMod M)) : ℝ :=
  -(1 / β) * Real.log (1 + k * ((M : ℕ) : ℝ) ^ 3) * r409_agree1 g
    - (1 / β) * Real.log (1 + k * ((M : ℕ) : ℝ) ^ 3) * r409_agree2 g

theorem r409_boltzmann (β k : ℝ) (hβ : β ≠ 0) (hk : 0 ≤ k) {M : ℕ} [NeZero M]
    (g : ((Fin 4 → ZMod M) → ZMod M)) :
    Real.exp (-(β * r409_sumV β k M g))
      = (1 + k * ((M : ℕ) : ℝ) ^ 3 * r409_agree1 g)
        * (1 + k * ((M : ℕ) : ℝ) ^ 3 * r409_agree2 g) := by
  have hw : 0 < 1 + k * ((M : ℕ) : ℝ) ^ 3 := by
    have hM3 : 0 ≤ ((M : ℕ) : ℝ) ^ 3 := by positivity
    have hkm : 0 ≤ k * ((M : ℕ) : ℝ) ^ 3 := mul_nonneg hk hM3
    linarith
  have hbb : β * (1 / β) = 1 := mul_div_cancel₀ 1 hβ
  have hV : -(β * r409_sumV β k M g)
      = Real.log (1 + k * ((M : ℕ) : ℝ) ^ 3)
        * (r409_agree1 g + r409_agree2 g) := by
    simp only [r409_sumV]
    calc -(β * (-(1 / β) * Real.log (1 + k * ((M : ℕ) : ℝ) ^ 3) * r409_agree1 g
            - (1 / β) * Real.log (1 + k * ((M : ℕ) : ℝ) ^ 3) * r409_agree2 g))
        = (β * (1 / β))
            * (Real.log (1 + k * ((M : ℕ) : ℝ) ^ 3)
              * (r409_agree1 g + r409_agree2 g)) := by ring
      _ = Real.log (1 + k * ((M : ℕ) : ℝ) ^ 3)
            * (r409_agree1 g + r409_agree2 g) := by rw [hbb, one_mul]
  rw [hV]
  by_cases hA1 : g (r409_base M) = g (r409_step M)
      ∧ g (r409_step M) = g (r409_third M)
      ∧ g (r409_third M) = g (r409_fourth M)
  · by_cases hA2 : g (r409_fifth M) = g (r409_sixth M)
      ∧ g (r409_sixth M) = g (r409_seventh M)
      ∧ g (r409_seventh M) = g (r409_eighth M)
    · simp only [r409_agree1, r409_agree2, hA1, hA2, and_self, ite_true]
      have h2 : Real.log (1 + k * ((M : ℕ) : ℝ) ^ 3) * (1 + 1)
          = Real.log (1 + k * ((M : ℕ) : ℝ) ^ 3)
            + Real.log (1 + k * ((M : ℕ) : ℝ) ^ 3) := by ring
      rw [h2, Real.exp_add, Real.exp_log hw]
      ring
    · simp only [r409_agree1, r409_agree2, hA1, hA2, and_self, ite_true, ite_false]
      have h1 : Real.log (1 + k * ((M : ℕ) : ℝ) ^ 3) * (1 + 0)
          = Real.log (1 + k * ((M : ℕ) : ℝ) ^ 3) := by ring
      rw [h1, Real.exp_log hw]
      ring
  · by_cases hA2 : g (r409_fifth M) = g (r409_sixth M)
      ∧ g (r409_sixth M) = g (r409_seventh M)
      ∧ g (r409_seventh M) = g (r409_eighth M)
    · simp only [r409_agree1, r409_agree2, hA1, hA2, and_self, ite_true, ite_false]
      have h1 : Real.log (1 + k * ((M : ℕ) : ℝ) ^ 3) * (0 + 1)
          = Real.log (1 + k * ((M : ℕ) : ℝ) ^ 3) := by ring
      rw [h1, Real.exp_log hw]
      ring
    · simp only [r409_agree1, r409_agree2, hA1, hA2, ite_false]
      have h0 : Real.log (1 + k * ((M : ℕ) : ℝ) ^ 3) * (0 + 0) = 0 := by ring
      rw [h0, Real.exp_zero]
      ring

/-! ### 2. The lift machinery (the one-point cards, the site embeddings) -/

private def r409_liftSet {P Q : ℕ} [NeZero P] [NeZero Q] (a : ZMod P) :
    Finset (ZMod Q) :=
  Finset.univ.filter (fun v : ZMod Q => ZMod.cast v = a)

private theorem r409_lift_card {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (a : ZMod P) : (r409_liftSet (P := P) (Q := Q) a).card = Q / P := by
  have hPpos : 0 < P := Nat.pos_of_ne_zero (NeZero.ne P)
  have hlt : (a : ZMod P).val < P := ZMod.val_lt a
  have hdvd : P * (Q / P) = Q := Nat.mul_div_cancel' Fact.out
  have hb : ∀ j : ℕ, j < Q / P → a.val + j * P < Q := by
    intro j hj
    have hQ : (Q / P) * P = Q := by rw [Nat.mul_comm]; exact hdvd
    have hprod : (j + 1) * P ≤ (Q / P) * P :=
      Nat.mul_le_mul_right P (Nat.succ_le_of_lt hj)
    have hle : P + j * P ≤ Q := by
      have hexp : P + j * P = (j + 1) * P := by ring
      rw [hexp, ← hQ]
      exact hprod
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right hlt (j * P)) hle
  have hmem : ∀ v : ZMod Q,
      (ZMod.cast v = a) ↔ ∃ j < Q / P,
        v = ((a.val + j * P : ℕ) : ZMod Q) := by
    intro v
    constructor
    · intro hv
      rw [← ZMod.natCast_val v] at hv
      have hmod : (v : ZMod Q).val % P = (a : ZMod P).val := by
        have hval := congrArg (ZMod.val : ZMod P → ℕ) hv
        rw [ZMod.val_natCast] at hval
        exact hval
      have hPj := Nat.div_add_mod (v : ZMod Q).val P
      rw [hmod] at hPj
      have hval : (v : ZMod Q).val
          = a.val + (v : ZMod Q).val / P * P := by
        have hPj' : a.val + P * ((v : ZMod Q).val / P)
            = (v : ZMod Q).val := by
          rw [Nat.add_comm]
          exact hPj
        rw [Nat.mul_comm ((v : ZMod Q).val / P) P, hPj']
      have hjlt : (v : ZMod Q).val / P < Q / P := by
        have hle : P * ((v : ZMod Q).val / P) ≤ (v : ZMod Q).val := by
          calc P * ((v : ZMod Q).val / P)
              ≤ P * ((v : ZMod Q).val / P) + a.val :=
                Nat.le_add_right _ _
            _ = (v : ZMod Q).val := hPj
        have hPjlt : P * ((v : ZMod Q).val / P) < Q :=
          Nat.lt_of_le_of_lt hle (ZMod.val_lt v)
        exact Nat.lt_of_mul_lt_mul_left (hPjlt.trans_eq hdvd.symm)
      refine ⟨(v : ZMod Q).val / P, hjlt, ?_⟩
      have hcast : ((a.val + (v : ZMod Q).val / P * P : ℕ) : ZMod Q)
          = (((v : ZMod Q).val : ℕ) : ZMod Q) :=
        congrArg (fun n : ℕ => (n : ZMod Q)) hval.symm
      rw [ZMod.natCast_zmod_val v] at hcast
      exact hcast.symm
    · rintro ⟨j, _, rfl⟩
      have hcast : ZMod.cast ((a.val + j * P : ℕ) : ZMod Q)
          = ((a.val + j * P : ℕ) : ZMod P) := ZMod.cast_natCast (Fact.out : P ∣ Q) _
      rw [hcast]
      apply ZMod.val_injective
      rw [ZMod.val_natCast, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  have hfin : (Finset.univ.filter (fun v : ZMod Q => ZMod.cast v = a))
      = (Finset.range (Q / P)).image
          (fun j => ((a.val + j * P : ℕ) : ZMod Q)) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, Finset.mem_range]
    rw [hmem v]
    exact ⟨fun ⟨j, hj, hv⟩ => ⟨j, hj, hv.symm⟩,
      fun ⟨j, hj, hv⟩ => ⟨j, hj, hv.symm⟩⟩
  have hinj : ∀ j₁ ∈ Finset.range (Q / P), ∀ j₂ ∈ Finset.range (Q / P),
      ((a.val + j₁ * P : ℕ) : ZMod Q) = ((a.val + j₂ * P : ℕ) : ZMod Q) →
        j₁ = j₂ := by
    intro j₁ h₁ j₂ h₂ hij
    apply Nat.mul_right_cancel hPpos
    apply Nat.add_left_cancel (n := a.val)
    have hval := congrArg (ZMod.val : ZMod Q → ℕ) hij
    rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (hb j₁ (Finset.mem_range.mp h₁)),
      Nat.mod_eq_of_lt (hb j₂ (Finset.mem_range.mp h₂))] at hval
    exact hval
  have hc : (Finset.univ.filter (fun v : ZMod Q => ZMod.cast v = a)).card
      = ∑ _v ∈ Finset.univ.filter (fun v : ZMod Q => ZMod.cast v = a), (1 : ℕ) := by
    rw [Finset.sum_const, Nat.nsmul_eq_mul, mul_one]
  show (Finset.univ.filter (fun v : ZMod Q => ZMod.cast v = a)).card = Q / P
  rw [hc, hfin, Finset.sum_image hinj, Finset.sum_const,
    Nat.nsmul_eq_mul, mul_one, Finset.card_range]

private theorem r409_baseE {P Q : ℕ} [NeZero P] [NeZero Q] :
    zmodE (L := P) (L' := Q) (r409_base P) = r409_base Q := by
  funext i
  simp only [zmodE, r409_base, ZMod.val_zero, Nat.cast_zero]

private theorem r409_base_step_one : r409_base 1 = r409_step 1 := by
  funext i; exact Subsingleton.elim _ _
private theorem r409_base_third_one : r409_base 1 = r409_third 1 := by
  funext i; exact Subsingleton.elim _ _
private theorem r409_base_fourth_one : r409_base 1 = r409_fourth 1 := by
  funext i; exact Subsingleton.elim _ _
private theorem r409_step_third_one : r409_step 1 = r409_third 1 := by
  funext i; exact Subsingleton.elim _ _
private theorem r409_third_fourth_one : r409_third 1 = r409_fourth 1 := by
  funext i; exact Subsingleton.elim _ _
private theorem r409_fifth_sixth_one : r409_fifth 1 = r409_sixth 1 := by
  funext i; exact Subsingleton.elim _ _
private theorem r409_sixth_seventh_one : r409_sixth 1 = r409_seventh 1 := by
  funext i; exact Subsingleton.elim _ _
private theorem r409_seventh_eighth_one : r409_seventh 1 = r409_eighth 1 := by
  funext i; exact Subsingleton.elim _ _
private theorem r409_base_fifth_one : r409_base 1 = r409_fifth 1 := by
  funext i; exact Subsingleton.elim _ _
private theorem r409_base_sixth_one : r409_base 1 = r409_sixth 1 := by
  funext i; exact Subsingleton.elim _ _
private theorem r409_base_seventh_one : r409_base 1 = r409_seventh 1 := by
  funext i; exact Subsingleton.elim _ _
private theorem r409_base_eighth_one : r409_base 1 = r409_eighth 1 := by
  funext i; exact Subsingleton.elim _ _

private theorem r409_stepE {P Q : ℕ} [NeZero P] [NeZero Q] (h2P : 2 ≤ P) :
    zmodE (L := P) (L' := Q) (r409_step P) = r409_step Q := by
  funext i
  by_cases h0 : i = 0
  · have : Fact (1 < P) := ⟨by omega⟩
    have h1 : ((1 : ZMod P).val : ℕ) = 1 := ZMod.val_one P
    simp [zmodE, r409_step, h0, h1]
  · simp [zmodE, r409_step, h0]

private theorem r409_thirdE {P Q : ℕ} [NeZero P] [NeZero Q] (h2P : 2 ≤ P) :
    zmodE (L := P) (L' := Q) (r409_third P) = r409_third Q := by
  funext i
  by_cases h1 : i = 1
  · have : Fact (1 < P) := ⟨by omega⟩
    have hv : ((1 : ZMod P).val : ℕ) = 1 := ZMod.val_one P
    simp [zmodE, r409_third, h1, hv]
  · simp [zmodE, r409_third, h1]

private theorem r409_fourthE {P Q : ℕ} [NeZero P] [NeZero Q] (h2P : 2 ≤ P) :
    zmodE (L := P) (L' := Q) (r409_fourth P) = r409_fourth Q := by
  funext i
  by_cases h0 : i = 0
  · have : Fact (1 < P) := ⟨by omega⟩
    have hv : ((1 : ZMod P).val : ℕ) = 1 := ZMod.val_one P
    simp [zmodE, r409_fourth, h0, hv]
  · by_cases h1 : i = 1
    · have : Fact (1 < P) := ⟨by omega⟩
      have hv : ((1 : ZMod P).val : ℕ) = 1 := ZMod.val_one P
      simp [zmodE, r409_fourth, h1, hv]
    · simp [zmodE, r409_fourth, h0, h1]

private theorem r409_fifthE {P Q : ℕ} [NeZero P] [NeZero Q] (h2P : 2 ≤ P) :
    zmodE (L := P) (L' := Q) (r409_fifth P) = r409_fifth Q := by
  funext i
  by_cases h2 : i = 2
  · have : Fact (1 < P) := ⟨by omega⟩
    have hv : ((1 : ZMod P).val : ℕ) = 1 := ZMod.val_one P
    simp [zmodE, r409_fifth, h2, hv]
  · simp [zmodE, r409_fifth, h2]

private theorem r409_sixthE {P Q : ℕ} [NeZero P] [NeZero Q] (h2P : 2 ≤ P) :
    zmodE (L := P) (L' := Q) (r409_sixth P) = r409_sixth Q := by
  funext i
  by_cases h0 : i = 0
  · have : Fact (1 < P) := ⟨by omega⟩
    have hv : ((1 : ZMod P).val : ℕ) = 1 := ZMod.val_one P
    simp [zmodE, r409_sixth, h0, hv]
  · by_cases h2 : i = 2
    · have : Fact (1 < P) := ⟨by omega⟩
      have hv : ((1 : ZMod P).val : ℕ) = 1 := ZMod.val_one P
      simp [zmodE, r409_sixth, h2, hv]
    · simp [zmodE, r409_sixth, h0, h2]

private theorem r409_seventhE {P Q : ℕ} [NeZero P] [NeZero Q] (h2P : 2 ≤ P) :
    zmodE (L := P) (L' := Q) (r409_seventh P) = r409_seventh Q := by
  funext i
  by_cases h1 : i = 1
  · have : Fact (1 < P) := ⟨by omega⟩
    have hv : ((1 : ZMod P).val : ℕ) = 1 := ZMod.val_one P
    simp [zmodE, r409_seventh, h1, hv]
  · by_cases h2 : i = 2
    · have : Fact (1 < P) := ⟨by omega⟩
      have hv : ((1 : ZMod P).val : ℕ) = 1 := ZMod.val_one P
      simp [zmodE, r409_seventh, h2, hv]
    · simp [zmodE, r409_seventh, h1, h2]

private theorem r409_eighthE {P Q : ℕ} [NeZero P] [NeZero Q] (h2P : 2 ≤ P) :
    zmodE (L := P) (L' := Q) (r409_eighth P) = r409_eighth Q := by
  funext i
  by_cases h0 : i = 0
  · have : Fact (1 < P) := ⟨by omega⟩
    have hv : ((1 : ZMod P).val : ℕ) = 1 := ZMod.val_one P
    simp [zmodE, r409_eighth, h0, hv]
  · by_cases h1 : i = 1
    · have : Fact (1 < P) := ⟨by omega⟩
      have hv : ((1 : ZMod P).val : ℕ) = 1 := ZMod.val_one P
      simp [zmodE, r409_eighth, h1, hv]
    · by_cases h2 : i = 2
      · have : Fact (1 < P) := ⟨by omega⟩
        have hv : ((1 : ZMod P).val : ℕ) = 1 := ZMod.val_one P
        simp [zmodE, r409_eighth, h2, hv]
      · simp [zmodE, r409_eighth, h0, h1, h2]

private theorem r409_w_img_pos_step {P Q : ℕ} [NeZero P] [NeZero Q]
    (hwz : r409_base Q ≠ r409_step Q)
    (h : ∃ x : Fin 4 → ZMod P, zmodE (L := P) (L' := Q) x = r409_step Q) :
    2 ≤ P := by
  by_contra hc
  have hP1 : P = 1 := by have h0 : P ≠ 0 := NeZero.ne P; omega
  obtain ⟨x, hx⟩ := h
  have hc0 : ((x 0).val : ZMod Q) = (1 : ZMod Q) := by
    have h0 := congrFun hx 0; simp only [zmodE, r409_step] at h0; simpa using h0
  have hvx : ((x 0).val : ℕ) = 0 := by have hlt := ZMod.val_lt (x 0); omega
  rw [hvx, Nat.cast_zero] at hc0
  have hQ1 : Q = 1 := by
    by_contra hQne; have h0 : Q ≠ 0 := NeZero.ne Q
    have : Fact (1 < Q) := ⟨by omega⟩
    have hval := congrArg (ZMod.val : ZMod Q → ℕ) hc0
    rw [ZMod.val_zero, ZMod.val_one] at hval; omega
  apply hwz; rw [hQ1]; exact r409_base_step_one

private theorem r409_w_img_pos_third {P Q : ℕ} [NeZero P] [NeZero Q]
    (hwz : r409_base Q ≠ r409_third Q)
    (h : ∃ x : Fin 4 → ZMod P, zmodE (L := P) (L' := Q) x = r409_third Q) :
    2 ≤ P := by
  by_contra hc
  have hP1 : P = 1 := by have h0 : P ≠ 0 := NeZero.ne P; omega
  obtain ⟨x, hx⟩ := h
  have hc0 : ((x 1).val : ZMod Q) = (1 : ZMod Q) := by
    have h0 := congrFun hx 1; simp only [zmodE, r409_third] at h0; simpa using h0
  have hvx : ((x 1).val : ℕ) = 0 := by have hlt := ZMod.val_lt (x 1); omega
  rw [hvx, Nat.cast_zero] at hc0
  have hQ1 : Q = 1 := by
    by_contra hQne; have h0 : Q ≠ 0 := NeZero.ne Q
    have : Fact (1 < Q) := ⟨by omega⟩
    have hval := congrArg (ZMod.val : ZMod Q → ℕ) hc0
    rw [ZMod.val_zero, ZMod.val_one] at hval; omega
  apply hwz; rw [hQ1]; exact r409_base_third_one

private theorem r409_w_img_pos_fourth {P Q : ℕ} [NeZero P] [NeZero Q]
    (hwz : r409_base Q ≠ r409_fourth Q)
    (h : ∃ x : Fin 4 → ZMod P, zmodE (L := P) (L' := Q) x = r409_fourth Q) :
    2 ≤ P := by
  by_contra hc
  have hP1 : P = 1 := by have h0 : P ≠ 0 := NeZero.ne P; omega
  obtain ⟨x, hx⟩ := h
  have hc0 : ((x 0).val : ZMod Q) = (1 : ZMod Q) := by
    have h0 := congrFun hx 0; simp only [zmodE, r409_fourth] at h0; simpa using h0
  have hvx : ((x 0).val : ℕ) = 0 := by have hlt := ZMod.val_lt (x 0); omega
  rw [hvx, Nat.cast_zero] at hc0
  have hQ1 : Q = 1 := by
    by_contra hQne; have h0 : Q ≠ 0 := NeZero.ne Q
    have : Fact (1 < Q) := ⟨by omega⟩
    have hval := congrArg (ZMod.val : ZMod Q → ℕ) hc0
    rw [ZMod.val_zero, ZMod.val_one] at hval; omega
  apply hwz; rw [hQ1]; exact r409_base_fourth_one

private theorem r409_w_img_pos_fifth {P Q : ℕ} [NeZero P] [NeZero Q]
    (hwz : r409_base Q ≠ r409_fifth Q)
    (h : ∃ x : Fin 4 → ZMod P, zmodE (L := P) (L' := Q) x = r409_fifth Q) :
    2 ≤ P := by
  by_contra hc
  have hP1 : P = 1 := by have h0 : P ≠ 0 := NeZero.ne P; omega
  obtain ⟨x, hx⟩ := h
  have hc0 : ((x 2).val : ZMod Q) = (1 : ZMod Q) := by
    have h0 := congrFun hx 2; simp only [zmodE, r409_fifth] at h0; simpa using h0
  have hvx : ((x 2).val : ℕ) = 0 := by have hlt := ZMod.val_lt (x 2); omega
  rw [hvx, Nat.cast_zero] at hc0
  have hQ1 : Q = 1 := by
    by_contra hQne; have h0 : Q ≠ 0 := NeZero.ne Q
    have : Fact (1 < Q) := ⟨by omega⟩
    have hval := congrArg (ZMod.val : ZMod Q → ℕ) hc0
    rw [ZMod.val_zero, ZMod.val_one] at hval; omega
  apply hwz; rw [hQ1]; exact r409_base_fifth_one

private theorem r409_w_img_pos_sixth {P Q : ℕ} [NeZero P] [NeZero Q]
    (hwz : r409_base Q ≠ r409_sixth Q)
    (h : ∃ x : Fin 4 → ZMod P, zmodE (L := P) (L' := Q) x = r409_sixth Q) :
    2 ≤ P := by
  by_contra hc
  have hP1 : P = 1 := by have h0 : P ≠ 0 := NeZero.ne P; omega
  obtain ⟨x, hx⟩ := h
  have hc0 : ((x 0).val : ZMod Q) = (1 : ZMod Q) := by
    have h0 := congrFun hx 0; simp only [zmodE, r409_sixth] at h0; simpa using h0
  have hvx : ((x 0).val : ℕ) = 0 := by have hlt := ZMod.val_lt (x 0); omega
  rw [hvx, Nat.cast_zero] at hc0
  have hQ1 : Q = 1 := by
    by_contra hQne; have h0 : Q ≠ 0 := NeZero.ne Q
    have : Fact (1 < Q) := ⟨by omega⟩
    have hval := congrArg (ZMod.val : ZMod Q → ℕ) hc0
    rw [ZMod.val_zero, ZMod.val_one] at hval; omega
  apply hwz; rw [hQ1]; exact r409_base_sixth_one

private theorem r409_w_img_pos_seventh {P Q : ℕ} [NeZero P] [NeZero Q]
    (hwz : r409_base Q ≠ r409_seventh Q)
    (h : ∃ x : Fin 4 → ZMod P, zmodE (L := P) (L' := Q) x = r409_seventh Q) :
    2 ≤ P := by
  by_contra hc
  have hP1 : P = 1 := by have h0 : P ≠ 0 := NeZero.ne P; omega
  obtain ⟨x, hx⟩ := h
  have hc0 : ((x 1).val : ZMod Q) = (1 : ZMod Q) := by
    have h0 := congrFun hx 1; simp only [zmodE, r409_seventh] at h0; simpa using h0
  have hvx : ((x 1).val : ℕ) = 0 := by have hlt := ZMod.val_lt (x 1); omega
  rw [hvx, Nat.cast_zero] at hc0
  have hQ1 : Q = 1 := by
    by_contra hQne; have h0 : Q ≠ 0 := NeZero.ne Q
    have : Fact (1 < Q) := ⟨by omega⟩
    have hval := congrArg (ZMod.val : ZMod Q → ℕ) hc0
    rw [ZMod.val_zero, ZMod.val_one] at hval; omega
  apply hwz; rw [hQ1]; exact r409_base_seventh_one

private theorem r409_w_img_pos_eighth {P Q : ℕ} [NeZero P] [NeZero Q]
    (hwz : r409_base Q ≠ r409_eighth Q)
    (h : ∃ x : Fin 4 → ZMod P, zmodE (L := P) (L' := Q) x = r409_eighth Q) :
    2 ≤ P := by
  by_contra hc
  have hP1 : P = 1 := by have h0 : P ≠ 0 := NeZero.ne P; omega
  obtain ⟨x, hx⟩ := h
  have hc0 : ((x 0).val : ZMod Q) = (1 : ZMod Q) := by
    have h0 := congrFun hx 0; simp only [zmodE, r409_eighth] at h0; simpa using h0
  have hvx : ((x 0).val : ℕ) = 0 := by have hlt := ZMod.val_lt (x 0); omega
  rw [hvx, Nat.cast_zero] at hc0
  have hQ1 : Q = 1 := by
    by_contra hQne; have h0 : Q ≠ 0 := NeZero.ne Q
    have : Fact (1 < Q) := ⟨by omega⟩
    have hval := congrArg (ZMod.val : ZMod Q → ℕ) hc0
    rw [ZMod.val_zero, ZMod.val_one] at hval; omega
  apply hwz; rw [hQ1]; exact r409_base_eighth_one

private theorem r409_01ne {M : ℕ} [NeZero M] (h2M : 2 ≤ M)
    (x y : Fin 4 → ZMod M) (i : Fin 4)
    (hx : x i = 0) (hy : y i = 1) : x ≠ y := by
  intro hc
  have h := congrFun hc i
  rw [hx, hy] at h
  have : Fact (1 < M) := ⟨by omega⟩
  have hval := congrArg (ZMod.val : ZMod M → ℕ) h
  rw [ZMod.val_zero, ZMod.val_one] at hval
  omega

/-! ### 3. The fibre as a pi-finset -/

private def r409_pointSet {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P)) (y : Fin 4 → ZMod Q) :
    Finset (ZMod Q) :=
  if h : ∃ x : Fin 4 → ZMod P, zmodE x = y then
    Finset.univ.filter (fun v : ZMod Q => ZMod.cast v = m (Classical.choose h))
  else Finset.univ

private theorem r409_fiber_eq_pi {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P)) :
    (Finset.univ.filter
        (fun k : ((Fin 4 → ZMod Q) → ZMod Q) =>
          r394_cfgProj (L := P) (L' := Q) k = m))
      = Fintype.piFinset (r409_pointSet (Q := Q) m) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
  constructor
  · intro hk y
    by_cases hx : ∃ x : Fin 4 → ZMod P, zmodE x = y
    · have hy : zmodE (Classical.choose hx) = y := Classical.choose_spec hx
      have hcast : ZMod.cast (k (zmodE (Classical.choose hx)))
          = m (Classical.choose hx) :=
        congrFun hk (Classical.choose hx)
      rw [hy] at hcast
      simp only [r409_pointSet, hx, dite_true]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcast⟩
    · simp only [r409_pointSet, hx, dite_false]
      exact Finset.mem_univ _
  · intro hk
    funext x
    have hx : ∃ x' : Fin 4 → ZMod P,
        zmodE (L := P) (L' := Q) x' = zmodE (L := P) (L' := Q) x := ⟨x, rfl⟩
    have hmem := hk (zmodE x)
    simp only [r409_pointSet, hx, dite_true] at hmem
    have hcast : ZMod.cast (k (zmodE x)) = m (Classical.choose hx) :=
      (Finset.mem_filter.mp hmem).2
    have hxe : Classical.choose hx = x :=
      r334_zmod_e_injective (Classical.choose_spec hx)
    rw [hxe] at hcast
    exact hcast

private theorem r409_site_card_img {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P)) (y : Fin 4 → ZMod Q)
    (hy : ∃ x : Fin 4 → ZMod P, zmodE (L := P) (L' := Q) x = y) :
    (r409_pointSet m y).card = Q / P := by
  simp only [r409_pointSet, hy, dite_true]
  exact r409_lift_card (P := P) (Q := Q) (m (Classical.choose hy))

private theorem r409_site_card_free {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P)) (y : Fin 4 → ZMod Q)
    (hy : ¬∃ x : Fin 4 → ZMod P, zmodE (L := P) (L' := Q) x = y) :
    (r409_pointSet m y).card = Q := by
  simp only [r409_pointSet, hy, dite_false]
  rw [Finset.card_univ, ZMod.card]

private theorem r409_pi_prod {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P)) :
    (Fintype.piFinset (r409_pointSet (Q := Q) m)).card
      = ∏ y : Fin 4 → ZMod Q, (r409_pointSet m y).card := by
  have h := Finset.prod_univ_sum (t := r409_pointSet (Q := Q) m)
    (f := fun (_y : Fin 4 → ZMod Q) (_u : ZMod Q) => (1 : ℕ))
  rw [Finset.prod_congr rfl (fun y _ => by
    rw [Finset.sum_const, Nat.nsmul_eq_mul, mul_one])] at h
  rw [Finset.sum_congr rfl (fun _ _ => by
    rw [Finset.prod_const, one_pow])] at h
  rw [Finset.sum_const, Nat.nsmul_eq_mul, mul_one] at h
  exact h.symm

private theorem r409_castDiv {P Q : ℕ} [NeZero P] [Fact (P ∣ Q)] :
    ((Q / P : ℕ) : ℝ) = ((Q : ℕ) : ℝ) / ((P : ℕ) : ℝ) := by
  rw [eq_div_iff (Nat.cast_ne_zero.mpr (NeZero.ne P))]
  have h : (Q / P) * P = Q := by
    rw [Nat.mul_comm]
    exact Nat.mul_div_cancel' Fact.out
  exact_mod_cast h

private theorem r409_pi_closedℝ {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P)) :
    ((Fintype.piFinset (r409_pointSet (Q := Q) m)).card : ℝ)
      = r408_fiberConst P Q := by
  rw [r409_pi_prod m, Nat.cast_prod]
  set img : Finset (Fin 4 → ZMod Q) :=
    Finset.univ.image (zmodE (L := P) (L' := Q)) with himg
  have hun : img ∪ (Finset.univ \ img) = Finset.univ :=
    Finset.union_sdiff_of_subset (Finset.subset_univ img)
  have hdisj : Disjoint img (Finset.univ \ img) :=
    Finset.disjoint_right.mpr fun _ ha => (Finset.mem_sdiff.mp ha).2
  have himgcard : img.card = P ^ 4 := by
    rw [himg, Finset.card_image_of_injective Finset.univ r334_zmod_e_injective,
      Finset.card_univ, r335_torus_card]
  have hsdcard : (Finset.univ \ img).card = Q ^ 4 - P ^ 4 := by
    rw [Finset.card_sdiff, Finset.inter_univ,
      Finset.card_univ, r335_torus_card, himgcard]
  have h1 : ∏ y ∈ img, ((r409_pointSet m y).card : ℝ)
      = ((Q / P : ℕ) : ℝ) ^ (P ^ 4) := by
    rw [himg, Finset.prod_image (fun x _ y _ hxy => r334_zmod_e_injective hxy)]
    rw [Finset.prod_congr rfl (fun x _ => by
      rw [r409_site_card_img m (zmodE (L := P) (L' := Q) x) ⟨x, rfl⟩])]
    rw [Finset.prod_const, Finset.card_univ, r335_torus_card]
  have h2 : ∏ y ∈ Finset.univ \ img, ((r409_pointSet m y).card : ℝ)
      = ((Q : ℕ) : ℝ) ^ (Q ^ 4 - P ^ 4) := by
    rw [Finset.prod_congr rfl (fun y hy => by
      have hy' : y ∉ img := (Finset.mem_sdiff.mp hy).2
      have hnex : ¬∃ x : Fin 4 → ZMod P, zmodE (L := P) (L' := Q) x = y := by
        rintro ⟨x, hx⟩
        exact hy' (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, hx⟩)
      rw [r409_site_card_free m y hnex])]
    rw [Finset.prod_const, hsdcard]
  rw [← hun, Finset.prod_union hdisj, h1, h2, r408_fiberConst]

private theorem r409_card_div_fifth {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P)) :
    (((r409_pointSet (Q := Q) m (r409_fifth Q)).card : ℕ) : ℝ)
      = ((Q / P : ℕ) : ℝ) := by
  by_cases hw : ∃ x : Fin 4 → ZMod P, zmodE (L := P) (L' := Q) x = r409_fifth Q
  · rw [r409_site_card_img m (r409_fifth Q) hw]
  · rw [r409_site_card_free m (r409_fifth Q) hw]
    have hP1 : P = 1 := by
      by_contra hc
      have h2 : 2 ≤ P := by have h0 : P ≠ 0 := NeZero.ne P; omega
      exact hw ⟨r409_fifth P, r409_fifthE h2⟩
    rw [hP1, Nat.div_one]

/-! ### 4. The product splits and rank-8 closing law -/

private theorem r409_prod_split4 {Q : ℕ} [NeZero Q]
    (a b c d : Fin 4 → ZMod Q)
    (h1 : a ≠ b) (h2 : b ≠ c) (h3 : a ≠ c)
    (h4 : c ≠ d) (h5 : b ≠ d) (h6 : a ≠ d)
    (f : (Fin 4 → ZMod Q) → ℝ) :
    (Finset.univ : Finset (Fin 4 → ZMod Q)).prod f
      = f a * f b * f c * f d
        * ∏ y ∈ (((Finset.univ.erase a).erase b).erase c).erase d, f y := by
  have hU : (Finset.univ : Finset (Fin 4 → ZMod Q))
      = insert a (insert b (insert c (insert d
          ((((Finset.univ.erase a).erase b).erase c).erase d)))) := by
    ext y
    by_cases ha : y = a
    · simp [ha]
    · by_cases hb : y = b
      · simp [hb]
      · by_cases hcc : y = c
        · simp [hcc]
        · by_cases hd : y = d
          · simp [hd]
          · simp [ha, hb, hcc, hd]
  have hz1 : a ∉ insert b (insert c (insert d
      ((((Finset.univ.erase a).erase b).erase c).erase d))) := by
    intro hc
    rcases Finset.mem_insert.mp hc with hc' | hc'
    · exact h1 hc'
    · rcases Finset.mem_insert.mp hc' with hc'' | hc''
      · exact h3 hc''
      · rcases Finset.mem_insert.mp hc'' with hc''' | hc'''
        · exact h6 hc'''
        · exact absurd rfl
            (Finset.mem_erase.mp
              (Finset.mem_erase.mp (Finset.mem_erase.mp
                (Finset.mem_erase.mp hc''').2).2).2).1
  have hz2 : b ∉ insert c (insert d
      ((((Finset.univ.erase a).erase b).erase c).erase d)) := by
    intro hc
    rcases Finset.mem_insert.mp hc with hc' | hc'
    · exact h2 hc'
    · rcases Finset.mem_insert.mp hc' with hc'' | hc''
      · exact h5 hc''
      · exact absurd rfl (Finset.mem_erase.mp
          (Finset.mem_erase.mp (Finset.mem_erase.mp hc'').2).2).1
  have hz3 : c ∉ insert d ((((Finset.univ.erase a).erase b).erase c).erase d) := by
    intro hc
    rcases Finset.mem_insert.mp hc with hc' | hc'
    · exact h4 hc'
    · exact absurd rfl (Finset.mem_erase.mp (Finset.mem_erase.mp hc').2).1
  have hz4 : d ∉ (((Finset.univ.erase a).erase b).erase c).erase d :=
    fun hc => absurd rfl (Finset.mem_erase.mp hc).1
  nth_rw 1 [hU]
  rw [Finset.prod_insert hz1, Finset.prod_insert hz2, Finset.prod_insert hz3,
    Finset.prod_insert hz4]
  ring

private def r409_E8 {Q : ℕ} [NeZero Q] : Finset (Fin 4 → ZMod Q) :=
  ((((((((Finset.univ.erase (r409_base Q)).erase (r409_step Q)).erase
    (r409_third Q)).erase (r409_fourth Q)).erase (r409_fifth Q)).erase
    (r409_sixth Q)).erase (r409_seventh Q)).erase (r409_eighth Q))

private theorem r409_E8_ne {Q : ℕ} [NeZero Q] (y : Fin 4 → ZMod Q)
    (hy : y ∈ r409_E8 (Q := Q)) :
    y ≠ r409_base Q ∧ y ≠ r409_step Q ∧ y ≠ r409_third Q ∧ y ≠ r409_fourth Q
      ∧ y ≠ r409_fifth Q ∧ y ≠ r409_sixth Q ∧ y ≠ r409_seventh Q
      ∧ y ≠ r409_eighth Q := by
  have h8 := Finset.mem_erase.mp hy
  have h7 := Finset.mem_erase.mp h8.2
  have h6 := Finset.mem_erase.mp h7.2
  have h5 := Finset.mem_erase.mp h6.2
  have h4 := Finset.mem_erase.mp h5.2
  have h3 := Finset.mem_erase.mp h4.2
  have h2 := Finset.mem_erase.mp h3.2
  have h1 := Finset.mem_erase.mp h2.2
  exact ⟨h1.1, h2.1, h3.1, h4.1, h5.1, h6.1, h7.1, h8.1⟩

private theorem r409_prod_split8 {Q : ℕ} [NeZero Q]
    (h01 : r409_base Q ≠ r409_step Q) (h02 : r409_base Q ≠ r409_third Q)
    (h03 : r409_base Q ≠ r409_fourth Q) (h04 : r409_base Q ≠ r409_fifth Q)
    (h05 : r409_base Q ≠ r409_sixth Q) (h06 : r409_base Q ≠ r409_seventh Q)
    (h07 : r409_base Q ≠ r409_eighth Q)
    (h12 : r409_step Q ≠ r409_third Q) (h13 : r409_step Q ≠ r409_fourth Q)
    (h14 : r409_step Q ≠ r409_fifth Q) (h15 : r409_step Q ≠ r409_sixth Q)
    (h16 : r409_step Q ≠ r409_seventh Q) (h17 : r409_step Q ≠ r409_eighth Q)
    (h23 : r409_third Q ≠ r409_fourth Q) (h24 : r409_third Q ≠ r409_fifth Q)
    (h25 : r409_third Q ≠ r409_sixth Q) (h26 : r409_third Q ≠ r409_seventh Q)
    (h27 : r409_third Q ≠ r409_eighth Q)
    (h34 : r409_fourth Q ≠ r409_fifth Q) (h35 : r409_fourth Q ≠ r409_sixth Q)
    (h36 : r409_fourth Q ≠ r409_seventh Q) (h37 : r409_fourth Q ≠ r409_eighth Q)
    (h45 : r409_fifth Q ≠ r409_sixth Q) (h46 : r409_fifth Q ≠ r409_seventh Q)
    (h47 : r409_fifth Q ≠ r409_eighth Q)
    (h56 : r409_sixth Q ≠ r409_seventh Q) (h57 : r409_sixth Q ≠ r409_eighth Q)
    (h67 : r409_seventh Q ≠ r409_eighth Q)
    (f : (Fin 4 → ZMod Q) → ℝ) :
    (Finset.univ : Finset (Fin 4 → ZMod Q)).prod f
      = f (r409_base Q) * f (r409_step Q) * f (r409_third Q) * f (r409_fourth Q)
        * f (r409_fifth Q) * f (r409_sixth Q) * f (r409_seventh Q)
        * f (r409_eighth Q)
        * ∏ y ∈ r409_E8 (Q := Q), f y := by
  have hU : (Finset.univ : Finset (Fin 4 → ZMod Q))
      = insert (r409_base Q)
          (insert (r409_step Q)
            (insert (r409_third Q)
              (insert (r409_fourth Q)
                (insert (r409_fifth Q)
                  (insert (r409_sixth Q)
                    (insert (r409_seventh Q)
                      (insert (r409_eighth Q)
                        (r409_E8 (Q := Q))))))))) := by
    ext y
    by_cases h1 : y = r409_base Q
    · simp [h1]
    · by_cases h2 : y = r409_step Q
      · simp [h2]
      · by_cases h3 : y = r409_third Q
        · simp [h3]
        · by_cases h4 : y = r409_fourth Q
          · simp [h4]
          · by_cases h5 : y = r409_fifth Q
            · simp [h5]
            · by_cases h6 : y = r409_sixth Q
              · simp [h6]
              · by_cases h7 : y = r409_seventh Q
                · simp [h7]
                · by_cases h8 : y = r409_eighth Q
                  · simp [h8]
                  · simp [r409_E8, h1, h2, h3, h4, h5, h6, h7, h8]
  have hz1 : r409_base Q ∉ insert (r409_step Q)
      (insert (r409_third Q) (insert (r409_fourth Q) (insert (r409_fifth Q)
        (insert (r409_sixth Q) (insert (r409_seventh Q)
          (insert (r409_eighth Q) (r409_E8 (Q := Q)))))))) := by
    intro hc
    rcases Finset.mem_insert.mp hc with hc' | hc'
    · exact h01 hc'
    · rcases Finset.mem_insert.mp hc' with hc'' | hc''
      · exact h02 hc''
      · rcases Finset.mem_insert.mp hc'' with hc''' | hc'''
        · exact h03 hc'''
        · rcases Finset.mem_insert.mp hc''' with hc'''' | hc''''
          · exact h04 hc''''
          · rcases Finset.mem_insert.mp hc'''' with hc5 | hc5
            · exact h05 hc5
            · rcases Finset.mem_insert.mp hc5 with hc6 | hc6
              · exact h06 hc6
              · rcases Finset.mem_insert.mp hc6 with hc7 | hc7
                · exact h07 hc7
                · exact absurd rfl (r409_E8_ne _ hc7).1
  have hz2 : r409_step Q ∉ insert (r409_third Q)
      (insert (r409_fourth Q) (insert (r409_fifth Q)
        (insert (r409_sixth Q) (insert (r409_seventh Q)
          (insert (r409_eighth Q) (r409_E8 (Q := Q))))))) := by
    intro hc
    rcases Finset.mem_insert.mp hc with hc' | hc'
    · exact h12 hc'
    · rcases Finset.mem_insert.mp hc' with hc'' | hc''
      · exact h13 hc''
      · rcases Finset.mem_insert.mp hc'' with hc''' | hc'''
        · exact h14 hc'''
        · rcases Finset.mem_insert.mp hc''' with hc'''' | hc''''
          · exact h15 hc''''
          · rcases Finset.mem_insert.mp hc'''' with hc5 | hc5
            · exact h16 hc5
            · rcases Finset.mem_insert.mp hc5 with hc6 | hc6
              · exact h17 hc6
              · exact absurd rfl (r409_E8_ne _ hc6).2.1
  have hz3 : r409_third Q ∉ insert (r409_fourth Q)
      (insert (r409_fifth Q) (insert (r409_sixth Q)
        (insert (r409_seventh Q) (insert (r409_eighth Q)
          (r409_E8 (Q := Q)))))) := by
    intro hc
    rcases Finset.mem_insert.mp hc with hc' | hc'
    · exact h23 hc'
    · rcases Finset.mem_insert.mp hc' with hc'' | hc''
      · exact h24 hc''
      · rcases Finset.mem_insert.mp hc'' with hc''' | hc'''
        · exact h25 hc'''
        · rcases Finset.mem_insert.mp hc''' with hc'''' | hc''''
          · exact h26 hc''''
          · rcases Finset.mem_insert.mp hc'''' with hc5 | hc5
            · exact h27 hc5
            · exact absurd rfl (r409_E8_ne _ hc5).2.2.1
  have hz4 : r409_fourth Q ∉ insert (r409_fifth Q)
      (insert (r409_sixth Q) (insert (r409_seventh Q)
        (insert (r409_eighth Q) (r409_E8 (Q := Q))))) := by
    intro hc
    rcases Finset.mem_insert.mp hc with hc' | hc'
    · exact h34 hc'
    · rcases Finset.mem_insert.mp hc' with hc'' | hc''
      · exact h35 hc''
      · rcases Finset.mem_insert.mp hc'' with hc''' | hc'''
        · exact h36 hc'''
        · rcases Finset.mem_insert.mp hc''' with hc'''' | hc''''
          · exact h37 hc''''
          · exact absurd rfl (r409_E8_ne _ hc'''').2.2.2.1
  have hz5 : r409_fifth Q ∉ insert (r409_sixth Q)
      (insert (r409_seventh Q) (insert (r409_eighth Q)
        (r409_E8 (Q := Q)))) := by
    intro hc
    rcases Finset.mem_insert.mp hc with hc' | hc'
    · exact h45 hc'
    · rcases Finset.mem_insert.mp hc' with hc'' | hc''
      · exact h46 hc''
      · rcases Finset.mem_insert.mp hc'' with hc''' | hc'''
        · exact h47 hc'''
        · exact absurd rfl (r409_E8_ne _ hc''').2.2.2.2.1
  have hz6 : r409_sixth Q ∉ insert (r409_seventh Q)
      (insert (r409_eighth Q) (r409_E8 (Q := Q))) := by
    intro hc
    rcases Finset.mem_insert.mp hc with hc' | hc'
    · exact h56 hc'
    · rcases Finset.mem_insert.mp hc' with hc'' | hc''
      · exact h57 hc''
      · exact absurd rfl (r409_E8_ne _ hc'').2.2.2.2.2.1
  have hz7 : r409_seventh Q ∉ insert (r409_eighth Q) (r409_E8 (Q := Q)) := by
    intro hc
    rcases Finset.mem_insert.mp hc with hc' | hc'
    · exact h67 hc'
    · exact absurd rfl (r409_E8_ne _ hc').2.2.2.2.2.2.1
  have hz8 : r409_eighth Q ∉ r409_E8 (Q := Q) :=
    fun hc => absurd rfl (r409_E8_ne _ hc).2.2.2.2.2.2.2
  nth_rw 1 [hU]
  rw [Finset.prod_insert hz1, Finset.prod_insert hz2, Finset.prod_insert hz3,
    Finset.prod_insert hz4, Finset.prod_insert hz5, Finset.prod_insert hz6,
    Finset.prod_insert hz7, Finset.prod_insert hz8]
  ring

private def r409_R''1 {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P)) : ℝ :=
  ∏ y ∈ (((Finset.univ.erase (r409_base Q)).erase (r409_step Q)).erase
      (r409_third Q)).erase (r409_fourth Q),
    (((r409_pointSet (Q := Q) m y).card : ℕ) : ℝ)

private def r409_R''2 {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P)) : ℝ :=
  ∏ y ∈ (((Finset.univ.erase (r409_fifth Q)).erase (r409_sixth Q)).erase
      (r409_seventh Q)).erase (r409_eighth Q),
    (((r409_pointSet (Q := Q) m y).card : ℕ) : ℝ)

private def r409_R''8 {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P)) : ℝ :=
  ∏ y ∈ r409_E8 (Q := Q),
    (((r409_pointSet (Q := Q) m y).card : ℕ) : ℝ)

private theorem r409_wlaw_step {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P)) :
    (((r409_pointSet (Q := Q) m (r409_step Q)).card : ℕ) : ℝ) * ((P : ℕ) : ℝ)
      = ((Q : ℕ) : ℝ) := by
  by_cases hw : ∃ x : Fin 4 → ZMod P, zmodE (L := P) (L' := Q) x = r409_step Q
  · rw [r409_site_card_img m (r409_step Q) hw, r409_castDiv,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne P))]
  · rw [r409_site_card_free m (r409_step Q) hw]
    have hP1 : P = 1 := by
      by_contra hc
      have h2 : 2 ≤ P := by have h0 : P ≠ 0 := NeZero.ne P; omega
      exact hw ⟨r409_step P, r409_stepE h2⟩
    rw [hP1, Nat.cast_one, mul_one]

private theorem r409_wlaw_third {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P)) :
    (((r409_pointSet (Q := Q) m (r409_third Q)).card : ℕ) : ℝ) * ((P : ℕ) : ℝ)
      = ((Q : ℕ) : ℝ) := by
  by_cases hw : ∃ x : Fin 4 → ZMod P, zmodE (L := P) (L' := Q) x = r409_third Q
  · rw [r409_site_card_img m (r409_third Q) hw, r409_castDiv,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne P))]
  · rw [r409_site_card_free m (r409_third Q) hw]
    have hP1 : P = 1 := by
      by_contra hc
      have h2 : 2 ≤ P := by have h0 : P ≠ 0 := NeZero.ne P; omega
      exact hw ⟨r409_third P, r409_thirdE h2⟩
    rw [hP1, Nat.cast_one, mul_one]

private theorem r409_wlaw_fourth {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P)) :
    (((r409_pointSet (Q := Q) m (r409_fourth Q)).card : ℕ) : ℝ) * ((P : ℕ) : ℝ)
      = ((Q : ℕ) : ℝ) := by
  by_cases hw : ∃ x : Fin 4 → ZMod P, zmodE (L := P) (L' := Q) x = r409_fourth Q
  · rw [r409_site_card_img m (r409_fourth Q) hw, r409_castDiv,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne P))]
  · rw [r409_site_card_free m (r409_fourth Q) hw]
    have hP1 : P = 1 := by
      by_contra hc
      have h2 : 2 ≤ P := by have h0 : P ≠ 0 := NeZero.ne P; omega
      exact hw ⟨r409_fourth P, r409_fourthE h2⟩
    rw [hP1, Nat.cast_one, mul_one]

private theorem r409_wlaw_sixth {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P)) :
    (((r409_pointSet (Q := Q) m (r409_sixth Q)).card : ℕ) : ℝ) * ((P : ℕ) : ℝ)
      = ((Q : ℕ) : ℝ) := by
  by_cases hw : ∃ x : Fin 4 → ZMod P, zmodE (L := P) (L' := Q) x = r409_sixth Q
  · rw [r409_site_card_img m (r409_sixth Q) hw, r409_castDiv,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne P))]
  · rw [r409_site_card_free m (r409_sixth Q) hw]
    have hP1 : P = 1 := by
      by_contra hc
      have h2 : 2 ≤ P := by have h0 : P ≠ 0 := NeZero.ne P; omega
      exact hw ⟨r409_sixth P, r409_sixthE h2⟩
    rw [hP1, Nat.cast_one, mul_one]

private theorem r409_wlaw_seventh {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P)) :
    (((r409_pointSet (Q := Q) m (r409_seventh Q)).card : ℕ) : ℝ) * ((P : ℕ) : ℝ)
      = ((Q : ℕ) : ℝ) := by
  by_cases hw : ∃ x : Fin 4 → ZMod P, zmodE (L := P) (L' := Q) x = r409_seventh Q
  · rw [r409_site_card_img m (r409_seventh Q) hw, r409_castDiv,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne P))]
  · rw [r409_site_card_free m (r409_seventh Q) hw]
    have hP1 : P = 1 := by
      by_contra hc
      have h2 : 2 ≤ P := by have h0 : P ≠ 0 := NeZero.ne P; omega
      exact hw ⟨r409_seventh P, r409_seventhE h2⟩
    rw [hP1, Nat.cast_one, mul_one]

private theorem r409_wlaw_eighth {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P)) :
    (((r409_pointSet (Q := Q) m (r409_eighth Q)).card : ℕ) : ℝ) * ((P : ℕ) : ℝ)
      = ((Q : ℕ) : ℝ) := by
  by_cases hw : ∃ x : Fin 4 → ZMod P, zmodE (L := P) (L' := Q) x = r409_eighth Q
  · rw [r409_site_card_img m (r409_eighth Q) hw, r409_castDiv,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne P))]
  · rw [r409_site_card_free m (r409_eighth Q) hw]
    have hP1 : P = 1 := by
      by_contra hc
      have h2 : 2 ≤ P := by have h0 : P ≠ 0 := NeZero.ne P; omega
      exact hw ⟨r409_eighth P, r409_eighthE h2⟩
    rw [hP1, Nat.cast_one, mul_one]

private theorem r409_wlaw3_1 {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P)) :
    (((r409_pointSet (Q := Q) m (r409_step Q)).card : ℕ) : ℝ)
      * (((r409_pointSet (Q := Q) m (r409_third Q)).card : ℕ) : ℝ)
      * (((r409_pointSet (Q := Q) m (r409_fourth Q)).card : ℕ) : ℝ)
      * ((P : ℕ) : ℝ) ^ 3
      = ((Q : ℕ) : ℝ) ^ 3 := by
  have h1 := r409_wlaw_step (Q := Q) m
  have h2 := r409_wlaw_third (Q := Q) m
  have h3 := r409_wlaw_fourth (Q := Q) m
  calc (((r409_pointSet (Q := Q) m (r409_step Q)).card : ℕ) : ℝ)
        * (((r409_pointSet (Q := Q) m (r409_third Q)).card : ℕ) : ℝ)
        * (((r409_pointSet (Q := Q) m (r409_fourth Q)).card : ℕ) : ℝ)
        * ((P : ℕ) : ℝ) ^ 3
      = (((r409_pointSet (Q := Q) m (r409_step Q)).card : ℕ) : ℝ)
          * ((P : ℕ) : ℝ)
          * ((((r409_pointSet (Q := Q) m (r409_third Q)).card : ℕ) : ℝ)
          * ((P : ℕ) : ℝ))
          * ((((r409_pointSet (Q := Q) m (r409_fourth Q)).card : ℕ) : ℝ)
          * ((P : ℕ) : ℝ)) := by ring
    _ = ((Q : ℕ) : ℝ) * ((Q : ℕ) : ℝ) * ((Q : ℕ) : ℝ) := by rw [h1, h2, h3]
    _ = ((Q : ℕ) : ℝ) ^ 3 := by ring

private theorem r409_wlaw3_2 {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P)) :
    (((r409_pointSet (Q := Q) m (r409_sixth Q)).card : ℕ) : ℝ)
      * (((r409_pointSet (Q := Q) m (r409_seventh Q)).card : ℕ) : ℝ)
      * (((r409_pointSet (Q := Q) m (r409_eighth Q)).card : ℕ) : ℝ)
      * ((P : ℕ) : ℝ) ^ 3
      = ((Q : ℕ) : ℝ) ^ 3 := by
  have h1 := r409_wlaw_sixth (Q := Q) m
  have h2 := r409_wlaw_seventh (Q := Q) m
  have h3 := r409_wlaw_eighth (Q := Q) m
  calc (((r409_pointSet (Q := Q) m (r409_sixth Q)).card : ℕ) : ℝ)
        * (((r409_pointSet (Q := Q) m (r409_seventh Q)).card : ℕ) : ℝ)
        * (((r409_pointSet (Q := Q) m (r409_eighth Q)).card : ℕ) : ℝ)
        * ((P : ℕ) : ℝ) ^ 3
      = (((r409_pointSet (Q := Q) m (r409_sixth Q)).card : ℕ) : ℝ)
          * ((P : ℕ) : ℝ)
          * ((((r409_pointSet (Q := Q) m (r409_seventh Q)).card : ℕ) : ℝ)
          * ((P : ℕ) : ℝ))
          * ((((r409_pointSet (Q := Q) m (r409_eighth Q)).card : ℕ) : ℝ)
          * ((P : ℕ) : ℝ)) := by ring
    _ = ((Q : ℕ) : ℝ) * ((Q : ℕ) : ℝ) * ((Q : ℕ) : ℝ) := by rw [h1, h2, h3]
    _ = ((Q : ℕ) : ℝ) ^ 3 := by ring

private theorem r409_wlaw6 {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P)) :
    (((r409_pointSet (Q := Q) m (r409_step Q)).card : ℕ) : ℝ)
      * (((r409_pointSet (Q := Q) m (r409_third Q)).card : ℕ) : ℝ)
      * (((r409_pointSet (Q := Q) m (r409_fourth Q)).card : ℕ) : ℝ)
      * (((r409_pointSet (Q := Q) m (r409_sixth Q)).card : ℕ) : ℝ)
      * (((r409_pointSet (Q := Q) m (r409_seventh Q)).card : ℕ) : ℝ)
      * (((r409_pointSet (Q := Q) m (r409_eighth Q)).card : ℕ) : ℝ)
      * ((P : ℕ) : ℝ) ^ 6
      = ((Q : ℕ) : ℝ) ^ 6 := by
  calc (((r409_pointSet (Q := Q) m (r409_step Q)).card : ℕ) : ℝ)
        * (((r409_pointSet (Q := Q) m (r409_third Q)).card : ℕ) : ℝ)
        * (((r409_pointSet (Q := Q) m (r409_fourth Q)).card : ℕ) : ℝ)
        * (((r409_pointSet (Q := Q) m (r409_sixth Q)).card : ℕ) : ℝ)
        * (((r409_pointSet (Q := Q) m (r409_seventh Q)).card : ℕ) : ℝ)
        * (((r409_pointSet (Q := Q) m (r409_eighth Q)).card : ℕ) : ℝ)
        * ((P : ℕ) : ℝ) ^ 6
      = ((((r409_pointSet (Q := Q) m (r409_step Q)).card : ℕ) : ℝ)
          * (((r409_pointSet (Q := Q) m (r409_third Q)).card : ℕ) : ℝ)
          * (((r409_pointSet (Q := Q) m (r409_fourth Q)).card : ℕ) : ℝ)
          * ((P : ℕ) : ℝ) ^ 3)
        * ((((r409_pointSet (Q := Q) m (r409_sixth Q)).card : ℕ) : ℝ)
          * (((r409_pointSet (Q := Q) m (r409_seventh Q)).card : ℕ) : ℝ)
          * (((r409_pointSet (Q := Q) m (r409_eighth Q)).card : ℕ) : ℝ)
          * ((P : ℕ) : ℝ) ^ 3) := by ring
    _ = ((Q : ℕ) : ℝ) ^ 3 * ((Q : ℕ) : ℝ) ^ 3 := by
        rw [r409_wlaw3_1 (Q := Q) m, r409_wlaw3_2 (Q := Q) m]
    _ = ((Q : ℕ) : ℝ) ^ 6 := by ring

/-! ### 5. The diagonal site functions and the v-restructures -/

private theorem r409_vt1 {Q : ℕ} [NeZero Q]
    (j : ((Fin 4 → ZMod Q) → ZMod Q)) :
    r409_agree1 j
      = ∑ v : ZMod Q,
          (if j (r409_base Q) = v then (1 : ℝ) else 0)
          * (if j (r409_step Q) = v then (1 : ℝ) else 0)
          * (if j (r409_third Q) = v then (1 : ℝ) else 0)
          * (if j (r409_fourth Q) = v then (1 : ℝ) else 0) := by
  by_cases h : j (r409_base Q) = j (r409_step Q)
        ∧ j (r409_step Q) = j (r409_third Q)
        ∧ j (r409_third Q) = j (r409_fourth Q)
  · simp only [r409_agree1, h, and_self, ite_true]
    rw [Finset.sum_eq_single (j (r409_fourth Q))]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · simp only [r409_agree1, h, ite_false]
    symm
    apply Finset.sum_eq_zero
    intro v _
    by_cases h1 : j (r409_base Q) = v
    · by_cases h2 : j (r409_step Q) = v
      · by_cases h3 : j (r409_third Q) = v
        · by_cases h4 : j (r409_fourth Q) = v
          · exact absurd ⟨h1.trans h2.symm, h2.trans h3.symm, h3.trans h4.symm⟩ h
          · simp [h1, h2, h3, h4]
        · simp [h1, h2, h3]
      · simp [h1, h2]
    · simp [h1]

private theorem r409_vt2 {Q : ℕ} [NeZero Q]
    (j : ((Fin 4 → ZMod Q) → ZMod Q)) :
    r409_agree2 j
      = ∑ v : ZMod Q,
          (if j (r409_fifth Q) = v then (1 : ℝ) else 0)
          * (if j (r409_sixth Q) = v then (1 : ℝ) else 0)
          * (if j (r409_seventh Q) = v then (1 : ℝ) else 0)
          * (if j (r409_eighth Q) = v then (1 : ℝ) else 0) := by
  by_cases h : j (r409_fifth Q) = j (r409_sixth Q)
        ∧ j (r409_sixth Q) = j (r409_seventh Q)
        ∧ j (r409_seventh Q) = j (r409_eighth Q)
  · simp only [r409_agree2, h, and_self, ite_true]
    rw [Finset.sum_eq_single (j (r409_eighth Q))]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · simp only [r409_agree2, h, ite_false]
    symm
    apply Finset.sum_eq_zero
    intro v _
    by_cases h1 : j (r409_fifth Q) = v
    · by_cases h2 : j (r409_sixth Q) = v
      · by_cases h3 : j (r409_seventh Q) = v
        · by_cases h4 : j (r409_eighth Q) = v
          · exact absurd ⟨h1.trans h2.symm, h2.trans h3.symm, h3.trans h4.symm⟩ h
          · simp [h1, h2, h3, h4]
        · simp [h1, h2, h3]
      · simp [h1, h2]
    · simp [h1]

private theorem r409_vt12 {Q : ℕ} [NeZero Q]
    (j : ((Fin 4 → ZMod Q) → ZMod Q)) :
    r409_agree1 j * r409_agree2 j
      = ∑ v₁ : ZMod Q, ∑ v₂ : ZMod Q,
          (if j (r409_base Q) = v₁ then (1 : ℝ) else 0)
          * (if j (r409_step Q) = v₁ then (1 : ℝ) else 0)
          * (if j (r409_third Q) = v₁ then (1 : ℝ) else 0)
          * (if j (r409_fourth Q) = v₁ then (1 : ℝ) else 0)
          * (if j (r409_fifth Q) = v₂ then (1 : ℝ) else 0)
          * (if j (r409_sixth Q) = v₂ then (1 : ℝ) else 0)
          * (if j (r409_seventh Q) = v₂ then (1 : ℝ) else 0)
          * (if j (r409_eighth Q) = v₂ then (1 : ℝ) else 0) := by
  rw [r409_vt1 j, r409_vt2 j, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun v₁ _ => ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun v₂ _ => by ring)

private theorem r409_sum_comm2 {α β γ : Type*} {M : Type*} [AddCommMonoid M]
    {s : Finset α} {t : Finset β} {u : Finset γ} {f : α → β → γ → M} :
    ∑ j ∈ s, ∑ v₁ ∈ t, ∑ v₂ ∈ u, f j v₁ v₂
      = ∑ v₁ ∈ t, ∑ v₂ ∈ u, ∑ j ∈ s, f j v₁ v₂ := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun v₁ _ => ?_)
  rw [Finset.sum_comm]

private def r409_diagF1 {Q : ℕ} (v : ZMod Q) (y : Fin 4 → ZMod Q) (u : ZMod Q) :
    ℝ :=
  if y = r409_base Q then (if u = v then (1 : ℝ) else 0)
  else if y = r409_step Q then (if u = v then (1 : ℝ) else 0)
  else if y = r409_third Q then (if u = v then (1 : ℝ) else 0)
  else if y = r409_fourth Q then (if u = v then (1 : ℝ) else 0)
  else 1

private theorem r409_diagF1_z {Q : ℕ} (v u : ZMod Q) :
    r409_diagF1 v (r409_base Q) u = (if u = v then (1 : ℝ) else 0) := by
  simp [r409_diagF1]

private theorem r409_diagF1_w {Q : ℕ} (v u : ZMod Q)
    (hwz1 : r409_base Q ≠ r409_step Q) :
    r409_diagF1 v (r409_step Q) u = (if u = v then (1 : ℝ) else 0) := by
  simp [r409_diagF1, Ne.symm hwz1]

private theorem r409_diagF1_t {Q : ℕ} (v u : ZMod Q)
    (hwz2 : r409_step Q ≠ r409_third Q) (hwz3 : r409_base Q ≠ r409_third Q) :
    r409_diagF1 v (r409_third Q) u = (if u = v then (1 : ℝ) else 0) := by
  simp [r409_diagF1, Ne.symm hwz2, Ne.symm hwz3]

private theorem r409_diagF1_f {Q : ℕ} (v u : ZMod Q)
    (hwz4 : r409_third Q ≠ r409_fourth Q) (hwz5 : r409_step Q ≠ r409_fourth Q)
    (hwz6 : r409_base Q ≠ r409_fourth Q) :
    r409_diagF1 v (r409_fourth Q) u = (if u = v then (1 : ℝ) else 0) := by
  simp [r409_diagF1, Ne.symm hwz4, Ne.symm hwz5, Ne.symm hwz6]

private theorem r409_diagF1_rest {Q : ℕ} (v : ZMod Q) (y : Fin 4 → ZMod Q)
    (u : ZMod Q) (h1 : y ≠ r409_base Q) (h2 : y ≠ r409_step Q)
    (h3 : y ≠ r409_third Q) (h4 : y ≠ r409_fourth Q) :
    r409_diagF1 v y u = 1 := by
  simp [r409_diagF1, h1, h2, h3, h4]

private def r409_diagF2 {Q : ℕ} (v : ZMod Q) (y : Fin 4 → ZMod Q) (u : ZMod Q) :
    ℝ :=
  if y = r409_fifth Q then (if u = v then (1 : ℝ) else 0)
  else if y = r409_sixth Q then (if u = v then (1 : ℝ) else 0)
  else if y = r409_seventh Q then (if u = v then (1 : ℝ) else 0)
  else if y = r409_eighth Q then (if u = v then (1 : ℝ) else 0)
  else 1

private theorem r409_diagF2_fi {Q : ℕ} (v u : ZMod Q) :
    r409_diagF2 v (r409_fifth Q) u = (if u = v then (1 : ℝ) else 0) := by
  simp [r409_diagF2]

private theorem r409_diagF2_si {Q : ℕ} (v u : ZMod Q)
    (hwz1 : r409_fifth Q ≠ r409_sixth Q) :
    r409_diagF2 v (r409_sixth Q) u = (if u = v then (1 : ℝ) else 0) := by
  simp [r409_diagF2, Ne.symm hwz1]

private theorem r409_diagF2_se {Q : ℕ} (v u : ZMod Q)
    (hwz2 : r409_sixth Q ≠ r409_seventh Q) (hwz3 : r409_fifth Q ≠ r409_seventh Q) :
    r409_diagF2 v (r409_seventh Q) u = (if u = v then (1 : ℝ) else 0) := by
  simp [r409_diagF2, Ne.symm hwz2, Ne.symm hwz3]

private theorem r409_diagF2_ei {Q : ℕ} (v u : ZMod Q)
    (hwz4 : r409_seventh Q ≠ r409_eighth Q) (hwz5 : r409_sixth Q ≠ r409_eighth Q)
    (hwz6 : r409_fifth Q ≠ r409_eighth Q) :
    r409_diagF2 v (r409_eighth Q) u = (if u = v then (1 : ℝ) else 0) := by
  simp [r409_diagF2, Ne.symm hwz4, Ne.symm hwz5, Ne.symm hwz6]

private theorem r409_diagF2_rest {Q : ℕ} (v : ZMod Q) (y : Fin 4 → ZMod Q)
    (u : ZMod Q) (h1 : y ≠ r409_fifth Q) (h2 : y ≠ r409_sixth Q)
    (h3 : y ≠ r409_seventh Q) (h4 : y ≠ r409_eighth Q) :
    r409_diagF2 v y u = 1 := by
  simp [r409_diagF2, h1, h2, h3, h4]

private def r409_diagF8 {Q : ℕ} (v₁ v₂ : ZMod Q) (y : Fin 4 → ZMod Q)
    (u : ZMod Q) : ℝ :=
  if y = r409_base Q then (if u = v₁ then (1 : ℝ) else 0)
  else if y = r409_step Q then (if u = v₁ then (1 : ℝ) else 0)
  else if y = r409_third Q then (if u = v₁ then (1 : ℝ) else 0)
  else if y = r409_fourth Q then (if u = v₁ then (1 : ℝ) else 0)
  else if y = r409_fifth Q then (if u = v₂ then (1 : ℝ) else 0)
  else if y = r409_sixth Q then (if u = v₂ then (1 : ℝ) else 0)
  else if y = r409_seventh Q then (if u = v₂ then (1 : ℝ) else 0)
  else if y = r409_eighth Q then (if u = v₂ then (1 : ℝ) else 0)
  else 1

private theorem r409_diagF8_z {Q : ℕ} (v₁ v₂ u : ZMod Q) :
    r409_diagF8 v₁ v₂ (r409_base Q) u = (if u = v₁ then (1 : ℝ) else 0) := by
  simp [r409_diagF8]

private theorem r409_diagF8_w {Q : ℕ} (v₁ v₂ u : ZMod Q)
    (h1 : r409_base Q ≠ r409_step Q) :
    r409_diagF8 v₁ v₂ (r409_step Q) u = (if u = v₁ then (1 : ℝ) else 0) := by
  simp [r409_diagF8, Ne.symm h1]

private theorem r409_diagF8_t {Q : ℕ} (v₁ v₂ u : ZMod Q)
    (h1 : r409_step Q ≠ r409_third Q) (h2 : r409_base Q ≠ r409_third Q) :
    r409_diagF8 v₁ v₂ (r409_third Q) u = (if u = v₁ then (1 : ℝ) else 0) := by
  simp [r409_diagF8, Ne.symm h1, Ne.symm h2]

private theorem r409_diagF8_f {Q : ℕ} (v₁ v₂ u : ZMod Q)
    (h1 : r409_third Q ≠ r409_fourth Q) (h2 : r409_step Q ≠ r409_fourth Q)
    (h3 : r409_base Q ≠ r409_fourth Q) :
    r409_diagF8 v₁ v₂ (r409_fourth Q) u = (if u = v₁ then (1 : ℝ) else 0) := by
  simp [r409_diagF8, Ne.symm h1, Ne.symm h2, Ne.symm h3]

private theorem r409_diagF8_fi {Q : ℕ} (v₁ v₂ u : ZMod Q)
    (h1 : r409_base Q ≠ r409_fifth Q) (h2 : r409_step Q ≠ r409_fifth Q)
    (h3 : r409_third Q ≠ r409_fifth Q) (h4 : r409_fourth Q ≠ r409_fifth Q) :
    r409_diagF8 v₁ v₂ (r409_fifth Q) u = (if u = v₂ then (1 : ℝ) else 0) := by
  simp [r409_diagF8, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4]

private theorem r409_diagF8_si {Q : ℕ} (v₁ v₂ u : ZMod Q)
    (h1 : r409_base Q ≠ r409_sixth Q) (h2 : r409_step Q ≠ r409_sixth Q)
    (h3 : r409_third Q ≠ r409_sixth Q) (h4 : r409_fourth Q ≠ r409_sixth Q)
    (h5 : r409_fifth Q ≠ r409_sixth Q) :
    r409_diagF8 v₁ v₂ (r409_sixth Q) u = (if u = v₂ then (1 : ℝ) else 0) := by
  simp [r409_diagF8, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, Ne.symm h5]

private theorem r409_diagF8_se {Q : ℕ} (v₁ v₂ u : ZMod Q)
    (h1 : r409_base Q ≠ r409_seventh Q) (h2 : r409_step Q ≠ r409_seventh Q)
    (h3 : r409_third Q ≠ r409_seventh Q) (h4 : r409_fourth Q ≠ r409_seventh Q)
    (h5 : r409_fifth Q ≠ r409_seventh Q) (h6 : r409_sixth Q ≠ r409_seventh Q) :
    r409_diagF8 v₁ v₂ (r409_seventh Q) u = (if u = v₂ then (1 : ℝ) else 0) := by
  simp [r409_diagF8, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4,
    Ne.symm h5, Ne.symm h6]

private theorem r409_diagF8_ei {Q : ℕ} (v₁ v₂ u : ZMod Q)
    (h1 : r409_base Q ≠ r409_eighth Q) (h2 : r409_step Q ≠ r409_eighth Q)
    (h3 : r409_third Q ≠ r409_eighth Q) (h4 : r409_fourth Q ≠ r409_eighth Q)
    (h5 : r409_fifth Q ≠ r409_eighth Q) (h6 : r409_sixth Q ≠ r409_eighth Q)
    (h7 : r409_seventh Q ≠ r409_eighth Q) :
    r409_diagF8 v₁ v₂ (r409_eighth Q) u = (if u = v₂ then (1 : ℝ) else 0) := by
  simp [r409_diagF8, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4,
    Ne.symm h5, Ne.symm h6, Ne.symm h7]

private theorem r409_diagF8_rest {Q : ℕ} [NeZero Q] (v₁ v₂ : ZMod Q)
    (y : Fin 4 → ZMod Q) (u : ZMod Q) (hy : y ∈ r409_E8 (Q := Q)) :
    r409_diagF8 v₁ v₂ y u = 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := r409_E8_ne y hy
  simp [r409_diagF8, h1, h2, h3, h4, h5, h6, h7, h8]

private theorem r409_z_mem {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P)) (v : ZMod Q) :
    v ∈ r409_pointSet (Q := Q) m (r409_base Q) ↔ ZMod.cast v = m (r409_base P) := by
  have hx : ∃ x : Fin 4 → ZMod P, zmodE (L := P) (L' := Q) x = r409_base Q :=
    ⟨r409_base P, r409_baseE⟩
  have hch : Classical.choose hx = r409_base P :=
    r334_zmod_e_injective ((Classical.choose_spec hx).trans r409_baseE.symm)
  simp only [r409_pointSet, hx, dite_true, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hch]

private theorem r409_z_mem_fifth {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P)) (h2P : 2 ≤ P) (v : ZMod Q) :
    v ∈ r409_pointSet (Q := Q) m (r409_fifth Q) ↔ ZMod.cast v = m (r409_fifth P) := by
  have hw5 : ∃ x : Fin 4 → ZMod P, zmodE (L := P) (L' := Q) x = r409_fifth Q :=
    ⟨r409_fifth P, r409_fifthE h2P⟩
  have hch : Classical.choose hw5 = r409_fifth P :=
    r334_zmod_e_injective ((Classical.choose_spec hw5).trans (r409_fifthE h2P).symm)
  simp only [r409_pointSet, hw5, dite_true, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hch]

private theorem r409_vt_mem_step {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P))
    (hAg : m (r409_base P) = m (r409_step P))
    (hwz1 : r409_base Q ≠ r409_step Q) (v : ZMod Q)
    (hv : v ∈ r409_pointSet (Q := Q) m (r409_base Q)) :
    v ∈ r409_pointSet (Q := Q) m (r409_step Q) := by
  by_cases hw : ∃ x : Fin 4 → ZMod P, zmodE (L := P) (L' := Q) x = r409_step Q
  · have h2P : 2 ≤ P := r409_w_img_pos_step hwz1 hw
    have hch : Classical.choose hw = r409_step P :=
      r334_zmod_e_injective
        ((Classical.choose_spec hw).trans (r409_stepE h2P).symm)
    simp only [r409_pointSet, hw, dite_true, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hch, (r409_z_mem m v).mp hv, hAg]
  · simp only [r409_pointSet, hw, dite_false]
    exact Finset.mem_univ v

private theorem r409_vt_mem_third {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P))
    (hAg : m (r409_base P) = m (r409_third P))
    (hwz3 : r409_base Q ≠ r409_third Q) (v : ZMod Q)
    (hv : v ∈ r409_pointSet (Q := Q) m (r409_base Q)) :
    v ∈ r409_pointSet (Q := Q) m (r409_third Q) := by
  by_cases hw : ∃ x : Fin 4 → ZMod P, zmodE (L := P) (L' := Q) x = r409_third Q
  · have h2P : 2 ≤ P := r409_w_img_pos_third hwz3 hw
    have hch : Classical.choose hw = r409_third P :=
      r334_zmod_e_injective
        ((Classical.choose_spec hw).trans (r409_thirdE h2P).symm)
    simp only [r409_pointSet, hw, dite_true, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hch, (r409_z_mem m v).mp hv, hAg]
  · simp only [r409_pointSet, hw, dite_false]
    exact Finset.mem_univ v

private theorem r409_vt_mem_fourth {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P))
    (hAg : m (r409_base P) = m (r409_fourth P))
    (hwz6 : r409_base Q ≠ r409_fourth Q) (v : ZMod Q)
    (hv : v ∈ r409_pointSet (Q := Q) m (r409_base Q)) :
    v ∈ r409_pointSet (Q := Q) m (r409_fourth Q) := by
  by_cases hw : ∃ x : Fin 4 → ZMod P, zmodE (L := P) (L' := Q) x = r409_fourth Q
  · have h2P : 2 ≤ P := r409_w_img_pos_fourth hwz6 hw
    have hch : Classical.choose hw = r409_fourth P :=
      r334_zmod_e_injective
        ((Classical.choose_spec hw).trans (r409_fourthE h2P).symm)
    simp only [r409_pointSet, hw, dite_true, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hch, (r409_z_mem m v).mp hv, hAg]
  · simp only [r409_pointSet, hw, dite_false]
    exact Finset.mem_univ v

private theorem r409_vt_mem_sixth {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P))
    (hAg : m (r409_fifth P) = m (r409_sixth P))
    (hne5 : r409_base Q ≠ r409_fifth Q) (hne6 : r409_base Q ≠ r409_sixth Q)
    (v : ZMod Q) (hv : v ∈ r409_pointSet (Q := Q) m (r409_fifth Q)) :
    v ∈ r409_pointSet (Q := Q) m (r409_sixth Q) := by
  by_cases hw5 : ∃ x : Fin 4 → ZMod P, zmodE (L := P) (L' := Q) x = r409_fifth Q
  · have h2P : 2 ≤ P := r409_w_img_pos_fifth hne5 hw5
    have hc5 : ZMod.cast v = m (r409_fifth P) := (r409_z_mem_fifth m h2P v).mp hv
    by_cases hw6 : ∃ x : Fin 4 → ZMod P, zmodE (L := P) (L' := Q) x = r409_sixth Q
    · have h2P6 : 2 ≤ P := r409_w_img_pos_sixth hne6 hw6
      have hch : Classical.choose hw6 = r409_sixth P :=
        r334_zmod_e_injective
          ((Classical.choose_spec hw6).trans (r409_sixthE h2P6).symm)
      simp only [r409_pointSet, hw6, dite_true, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hch, hc5, hAg]
    · simp only [r409_pointSet, hw6, dite_false]
      exact Finset.mem_univ v
  · have hP1 : P = 1 := by
      by_contra hc
      have h2 : 2 ≤ P := by have h0 : P ≠ 0 := NeZero.ne P; omega
      exact hw5 ⟨r409_fifth P, r409_fifthE h2⟩
    have hw6 : ¬ ∃ x : Fin 4 → ZMod P, zmodE (L := P) (L' := Q) x = r409_sixth Q := by
      intro h6
      have h2 : 2 ≤ P := r409_w_img_pos_sixth hne6 h6
      omega
    simp only [r409_pointSet, hw6, dite_false]
    exact Finset.mem_univ v

private theorem r409_vt_mem_seventh {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P))
    (hAg : m (r409_fifth P) = m (r409_seventh P))
    (hne5 : r409_base Q ≠ r409_fifth Q) (hne7 : r409_base Q ≠ r409_seventh Q)
    (v : ZMod Q) (hv : v ∈ r409_pointSet (Q := Q) m (r409_fifth Q)) :
    v ∈ r409_pointSet (Q := Q) m (r409_seventh Q) := by
  by_cases hw5 : ∃ x : Fin 4 → ZMod P, zmodE (L := P) (L' := Q) x = r409_fifth Q
  · have h2P : 2 ≤ P := r409_w_img_pos_fifth hne5 hw5
    have hc5 : ZMod.cast v = m (r409_fifth P) := (r409_z_mem_fifth m h2P v).mp hv
    by_cases hw7 : ∃ x : Fin 4 → ZMod P, zmodE (L := P) (L' := Q) x = r409_seventh Q
    · have h2P7 : 2 ≤ P := r409_w_img_pos_seventh hne7 hw7
      have hch : Classical.choose hw7 = r409_seventh P :=
        r334_zmod_e_injective
          ((Classical.choose_spec hw7).trans (r409_seventhE h2P7).symm)
      simp only [r409_pointSet, hw7, dite_true, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hch, hc5, hAg]
    · simp only [r409_pointSet, hw7, dite_false]
      exact Finset.mem_univ v
  · have hP1 : P = 1 := by
      by_contra hc
      have h2 : 2 ≤ P := by have h0 : P ≠ 0 := NeZero.ne P; omega
      exact hw5 ⟨r409_fifth P, r409_fifthE h2⟩
    have hw7 : ¬ ∃ x : Fin 4 → ZMod P, zmodE (L := P) (L' := Q) x = r409_seventh Q := by
      intro h7
      have h2 : 2 ≤ P := r409_w_img_pos_seventh hne7 h7
      omega
    simp only [r409_pointSet, hw7, dite_false]
    exact Finset.mem_univ v

private theorem r409_vt_mem_eighth {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P))
    (hAg : m (r409_fifth P) = m (r409_eighth P))
    (hne5 : r409_base Q ≠ r409_fifth Q) (hne8 : r409_base Q ≠ r409_eighth Q)
    (v : ZMod Q) (hv : v ∈ r409_pointSet (Q := Q) m (r409_fifth Q)) :
    v ∈ r409_pointSet (Q := Q) m (r409_eighth Q) := by
  by_cases hw5 : ∃ x : Fin 4 → ZMod P, zmodE (L := P) (L' := Q) x = r409_fifth Q
  · have h2P : 2 ≤ P := r409_w_img_pos_fifth hne5 hw5
    have hc5 : ZMod.cast v = m (r409_fifth P) := (r409_z_mem_fifth m h2P v).mp hv
    by_cases hw8 : ∃ x : Fin 4 → ZMod P, zmodE (L := P) (L' := Q) x = r409_eighth Q
    · have h2P8 : 2 ≤ P := r409_w_img_pos_eighth hne8 hw8
      have hch : Classical.choose hw8 = r409_eighth P :=
        r334_zmod_e_injective
          ((Classical.choose_spec hw8).trans (r409_eighthE h2P8).symm)
      simp only [r409_pointSet, hw8, dite_true, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hch, hc5, hAg]
    · simp only [r409_pointSet, hw8, dite_false]
      exact Finset.mem_univ v
  · have hP1 : P = 1 := by
      by_contra hc
      have h2 : 2 ≤ P := by have h0 : P ≠ 0 := NeZero.ne P; omega
      exact hw5 ⟨r409_fifth P, r409_fifthE h2⟩
    have hw8 : ¬ ∃ x : Fin 4 → ZMod P, zmodE (L := P) (L' := Q) x = r409_eighth Q := by
      intro h8
      have h2 : 2 ≤ P := r409_w_img_pos_eighth hne8 h8
      omega
    simp only [r409_pointSet, hw8, dite_false]
    exact Finset.mem_univ v

private theorem r409_vt_empty {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P))
    (hAg : ¬(m (r409_base P) = m (r409_step P)
      ∧ m (r409_step P) = m (r409_third P)
      ∧ m (r409_third P) = m (r409_fourth P)))
    (v : ZMod Q)
    (h1 : v ∈ r409_pointSet (Q := Q) m (r409_base Q))
    (h2 : v ∈ r409_pointSet (Q := Q) m (r409_step Q))
    (h3 : v ∈ r409_pointSet (Q := Q) m (r409_third Q))
    (h4 : v ∈ r409_pointSet (Q := Q) m (r409_fourth Q)) : False := by
  by_cases hb : m (r409_base P) = m (r409_step P)
  · by_cases hst : m (r409_step P) = m (r409_third P)
    · by_cases htf : m (r409_third P) = m (r409_fourth P)
      · exact hAg ⟨hb, hst, htf⟩
      · have hne : (m (r409_third P)).val ≠ (m (r409_fourth P)).val :=
          fun h => htf (ZMod.val_injective P h)
        have h2P : 2 ≤ P := by
          have h1' := ZMod.val_lt (m (r409_third P))
          have h2' := ZMod.val_lt (m (r409_fourth P))
          omega
        have hw_third : ∃ x : Fin 4 → ZMod P,
            zmodE (L := P) (L' := Q) x = r409_third Q :=
          ⟨r409_third P, r409_thirdE h2P⟩
        have hw_fourth : ∃ x : Fin 4 → ZMod P,
            zmodE (L := P) (L' := Q) x = r409_fourth Q :=
          ⟨r409_fourth P, r409_fourthE h2P⟩
        have hch_third : Classical.choose hw_third = r409_third P :=
          r334_zmod_e_injective
            ((Classical.choose_spec hw_third).trans (r409_thirdE h2P).symm)
        have hch_fourth : Classical.choose hw_fourth = r409_fourth P :=
          r334_zmod_e_injective
            ((Classical.choose_spec hw_fourth).trans (r409_fourthE h2P).symm)
        have hc3 : ZMod.cast v = m (r409_third P) := by
          simp only [r409_pointSet, hw_third, dite_true,
            Finset.mem_filter, Finset.mem_univ, true_and] at h3
          rw [hch_third] at h3; exact h3
        have hc4 : ZMod.cast v = m (r409_fourth P) := by
          simp only [r409_pointSet, hw_fourth, dite_true,
            Finset.mem_filter, Finset.mem_univ, true_and] at h4
          rw [hch_fourth] at h4; exact h4
        exact htf (hc3.symm.trans hc4)
    · have hne : (m (r409_step P)).val ≠ (m (r409_third P)).val :=
        fun h => hst (ZMod.val_injective P h)
      have h2P : 2 ≤ P := by
        have h1' := ZMod.val_lt (m (r409_step P))
        have h2' := ZMod.val_lt (m (r409_third P))
        omega
      have hw_step : ∃ x : Fin 4 → ZMod P,
          zmodE (L := P) (L' := Q) x = r409_step Q :=
        ⟨r409_step P, r409_stepE h2P⟩
      have hw_third : ∃ x : Fin 4 → ZMod P,
          zmodE (L := P) (L' := Q) x = r409_third Q :=
        ⟨r409_third P, r409_thirdE h2P⟩
      have hch_step : Classical.choose hw_step = r409_step P :=
        r334_zmod_e_injective
          ((Classical.choose_spec hw_step).trans (r409_stepE h2P).symm)
      have hch_third : Classical.choose hw_third = r409_third P :=
        r334_zmod_e_injective
          ((Classical.choose_spec hw_third).trans (r409_thirdE h2P).symm)
      have hc2 : ZMod.cast v = m (r409_step P) := by
        simp only [r409_pointSet, hw_step, dite_true,
          Finset.mem_filter, Finset.mem_univ, true_and] at h2
        rw [hch_step] at h2; exact h2
      have hc3 : ZMod.cast v = m (r409_third P) := by
        simp only [r409_pointSet, hw_third, dite_true,
          Finset.mem_filter, Finset.mem_univ, true_and] at h3
        rw [hch_third] at h3; exact h3
      exact hst (hc2.symm.trans hc3)
  · have hne : (m (r409_base P)).val ≠ (m (r409_step P)).val :=
      fun h => hb (ZMod.val_injective P h)
    have h2P : 2 ≤ P := by
      have h1' := ZMod.val_lt (m (r409_base P))
      have h2' := ZMod.val_lt (m (r409_step P))
      omega
    have hw : ∃ x : Fin 4 → ZMod P, zmodE (L := P) (L' := Q) x = r409_step Q :=
      ⟨r409_step P, r409_stepE h2P⟩
    have hch : Classical.choose hw = r409_step P :=
      r334_zmod_e_injective
        ((Classical.choose_spec hw).trans (r409_stepE h2P).symm)
    have hc1 : ZMod.cast v = m (r409_base P) := (r409_z_mem m v).mp h1
    have hc2 : ZMod.cast v = m (r409_step P) := by
      simp only [r409_pointSet, hw, dite_true,
        Finset.mem_filter, Finset.mem_univ, true_and] at h2
      rw [hch] at h2; exact h2
    exact hb (hc1.symm.trans hc2)

private theorem r409_vt_empty2 {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P))
    (hAg : ¬(m (r409_fifth P) = m (r409_sixth P)
      ∧ m (r409_sixth P) = m (r409_seventh P)
      ∧ m (r409_seventh P) = m (r409_eighth P)))
    (v : ZMod Q)
    (h5 : v ∈ r409_pointSet (Q := Q) m (r409_fifth Q))
    (h6 : v ∈ r409_pointSet (Q := Q) m (r409_sixth Q))
    (h7 : v ∈ r409_pointSet (Q := Q) m (r409_seventh Q))
    (h8 : v ∈ r409_pointSet (Q := Q) m (r409_eighth Q)) : False := by
  by_cases hb : m (r409_fifth P) = m (r409_sixth P)
  · by_cases hst : m (r409_sixth P) = m (r409_seventh P)
    · by_cases htf : m (r409_seventh P) = m (r409_eighth P)
      · exact hAg ⟨hb, hst, htf⟩
      · have hne : (m (r409_seventh P)).val ≠ (m (r409_eighth P)).val :=
          fun h => htf (ZMod.val_injective P h)
        have h2P : 2 ≤ P := by
          have h1' := ZMod.val_lt (m (r409_seventh P))
          have h2' := ZMod.val_lt (m (r409_eighth P))
          omega
        have hw_seventh : ∃ x : Fin 4 → ZMod P,
            zmodE (L := P) (L' := Q) x = r409_seventh Q :=
          ⟨r409_seventh P, r409_seventhE h2P⟩
        have hw_eighth : ∃ x : Fin 4 → ZMod P,
            zmodE (L := P) (L' := Q) x = r409_eighth Q :=
          ⟨r409_eighth P, r409_eighthE h2P⟩
        have hch_seventh : Classical.choose hw_seventh = r409_seventh P :=
          r334_zmod_e_injective
            ((Classical.choose_spec hw_seventh).trans (r409_seventhE h2P).symm)
        have hch_eighth : Classical.choose hw_eighth = r409_eighth P :=
          r334_zmod_e_injective
            ((Classical.choose_spec hw_eighth).trans (r409_eighthE h2P).symm)
        have hc7 : ZMod.cast v = m (r409_seventh P) := by
          simp only [r409_pointSet, hw_seventh, dite_true,
            Finset.mem_filter, Finset.mem_univ, true_and] at h7
          rw [hch_seventh] at h7; exact h7
        have hc8 : ZMod.cast v = m (r409_eighth P) := by
          simp only [r409_pointSet, hw_eighth, dite_true,
            Finset.mem_filter, Finset.mem_univ, true_and] at h8
          rw [hch_eighth] at h8; exact h8
        exact htf (hc7.symm.trans hc8)
    · have hne : (m (r409_sixth P)).val ≠ (m (r409_seventh P)).val :=
        fun h => hst (ZMod.val_injective P h)
      have h2P : 2 ≤ P := by
        have h1' := ZMod.val_lt (m (r409_sixth P))
        have h2' := ZMod.val_lt (m (r409_seventh P))
        omega
      have hw_sixth : ∃ x : Fin 4 → ZMod P,
          zmodE (L := P) (L' := Q) x = r409_sixth Q :=
        ⟨r409_sixth P, r409_sixthE h2P⟩
      have hw_seventh : ∃ x : Fin 4 → ZMod P,
          zmodE (L := P) (L' := Q) x = r409_seventh Q :=
        ⟨r409_seventh P, r409_seventhE h2P⟩
      have hch_sixth : Classical.choose hw_sixth = r409_sixth P :=
        r334_zmod_e_injective
          ((Classical.choose_spec hw_sixth).trans (r409_sixthE h2P).symm)
      have hch_seventh : Classical.choose hw_seventh = r409_seventh P :=
        r334_zmod_e_injective
          ((Classical.choose_spec hw_seventh).trans (r409_seventhE h2P).symm)
      have hc6 : ZMod.cast v = m (r409_sixth P) := by
        simp only [r409_pointSet, hw_sixth, dite_true,
          Finset.mem_filter, Finset.mem_univ, true_and] at h6
        rw [hch_sixth] at h6; exact h6
      have hc7 : ZMod.cast v = m (r409_seventh P) := by
        simp only [r409_pointSet, hw_seventh, dite_true,
          Finset.mem_filter, Finset.mem_univ, true_and] at h7
        rw [hch_seventh] at h7; exact h7
      exact hst (hc6.symm.trans hc7)
  · have hne : (m (r409_fifth P)).val ≠ (m (r409_sixth P)).val :=
      fun h => hb (ZMod.val_injective P h)
    have h2P : 2 ≤ P := by
      have h1' := ZMod.val_lt (m (r409_fifth P))
      have h2' := ZMod.val_lt (m (r409_sixth P))
      omega
    have hc5 : ZMod.cast v = m (r409_fifth P) := (r409_z_mem_fifth m h2P v).mp h5
    have hw_sixth : ∃ x : Fin 4 → ZMod P,
        zmodE (L := P) (L' := Q) x = r409_sixth Q :=
      ⟨r409_sixth P, r409_sixthE h2P⟩
    have hch_sixth : Classical.choose hw_sixth = r409_sixth P :=
      r334_zmod_e_injective
        ((Classical.choose_spec hw_sixth).trans (r409_sixthE h2P).symm)
    have hc6 : ZMod.cast v = m (r409_sixth P) := by
      simp only [r409_pointSet, hw_sixth, dite_true,
        Finset.mem_filter, Finset.mem_univ, true_and] at h6
      rw [hch_sixth] at h6; exact h6
    exact hb (hc5.symm.trans hc6)

/-! ### 6. The membership counts -/

private theorem r409_hmem1 {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P))
    (hA1 : m (r409_base P) = m (r409_step P)
      ∧ m (r409_step P) = m (r409_third P)
      ∧ m (r409_third P) = m (r409_fourth P))
    (hwz1 : r409_base Q ≠ r409_step Q) (hwz3 : r409_base Q ≠ r409_third Q)
    (hwz6 : r409_base Q ≠ r409_fourth Q) (v : ZMod Q) :
    (if v ∈ r409_pointSet (Q := Q) m (r409_base Q) then (1 : ℝ) else 0)
      * (if v ∈ r409_pointSet (Q := Q) m (r409_step Q) then (1 : ℝ) else 0)
      * (if v ∈ r409_pointSet (Q := Q) m (r409_third Q) then (1 : ℝ) else 0)
      * (if v ∈ r409_pointSet (Q := Q) m (r409_fourth Q) then (1 : ℝ) else 0)
    = (if v ∈ r409_pointSet (Q := Q) m (r409_base Q) then (1 : ℝ) else 0) := by
  have hvt_step := r409_vt_mem_step m hA1.1 hwz1
  have hvt_third := r409_vt_mem_third m (hA1.1.trans hA1.2.1) hwz3
  have hvt_fourth := r409_vt_mem_fourth m
    ((hA1.1.trans hA1.2.1).trans hA1.2.2) hwz6
  by_cases hv : v ∈ r409_pointSet (Q := Q) m (r409_base Q)
  · simp [hv, hvt_step v hv, hvt_third v hv, hvt_fourth v hv]
  · simp [hv]

private theorem r409_hzero1 {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P))
    (hA1 : ¬(m (r409_base P) = m (r409_step P)
      ∧ m (r409_step P) = m (r409_third P)
      ∧ m (r409_third P) = m (r409_fourth P))) (v : ZMod Q) :
    (if v ∈ r409_pointSet (Q := Q) m (r409_base Q) then (1 : ℝ) else 0)
      * (if v ∈ r409_pointSet (Q := Q) m (r409_step Q) then (1 : ℝ) else 0)
      * (if v ∈ r409_pointSet (Q := Q) m (r409_third Q) then (1 : ℝ) else 0)
      * (if v ∈ r409_pointSet (Q := Q) m (r409_fourth Q) then (1 : ℝ) else 0)
    = 0 := by
  by_cases h1 : v ∈ r409_pointSet (Q := Q) m (r409_base Q)
  · by_cases h2 : v ∈ r409_pointSet (Q := Q) m (r409_step Q)
    · by_cases h3 : v ∈ r409_pointSet (Q := Q) m (r409_third Q)
      · by_cases h4 : v ∈ r409_pointSet (Q := Q) m (r409_fourth Q)
        · exact (r409_vt_empty m hA1 v h1 h2 h3 h4).elim
        · simp [h1, h2, h3, h4]
      · simp [h1, h2, h3]
    · simp [h1, h2]
  · simp [h1]

private theorem r409_hX1 {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P))
    (hA1 : m (r409_base P) = m (r409_step P)
      ∧ m (r409_step P) = m (r409_third P)
      ∧ m (r409_third P) = m (r409_fourth P))
    (hwz1 : r409_base Q ≠ r409_step Q) (hwz3 : r409_base Q ≠ r409_third Q)
    (hwz6 : r409_base Q ≠ r409_fourth Q) :
    ∑ v : ZMod Q,
      (if v ∈ r409_pointSet (Q := Q) m (r409_base Q) then (1 : ℝ) else 0)
      * (if v ∈ r409_pointSet (Q := Q) m (r409_step Q) then (1 : ℝ) else 0)
      * (if v ∈ r409_pointSet (Q := Q) m (r409_third Q) then (1 : ℝ) else 0)
      * (if v ∈ r409_pointSet (Q := Q) m (r409_fourth Q) then (1 : ℝ) else 0)
    = ((Q / P : ℕ) : ℝ) := by
  rw [Finset.sum_congr rfl (fun v _ => r409_hmem1 m hA1 hwz1 hwz3 hwz6 v),
    ← Finset.sum_filter]
  have hfil : (Finset.univ.filter
      (fun v : ZMod Q => v ∈ r409_pointSet (Q := Q) m (r409_base Q)))
      = r409_pointSet (Q := Q) m (r409_base Q) := by
    ext v; simp
  rw [hfil, Finset.sum_const, nsmul_eq_mul, mul_one,
    r409_site_card_img m (r409_base Q) ⟨r409_base P, r409_baseE⟩]

private theorem r409_hX10 {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P))
    (hA1 : ¬(m (r409_base P) = m (r409_step P)
      ∧ m (r409_step P) = m (r409_third P)
      ∧ m (r409_third P) = m (r409_fourth P))) :
    ∑ v : ZMod Q,
      (if v ∈ r409_pointSet (Q := Q) m (r409_base Q) then (1 : ℝ) else 0)
      * (if v ∈ r409_pointSet (Q := Q) m (r409_step Q) then (1 : ℝ) else 0)
      * (if v ∈ r409_pointSet (Q := Q) m (r409_third Q) then (1 : ℝ) else 0)
      * (if v ∈ r409_pointSet (Q := Q) m (r409_fourth Q) then (1 : ℝ) else 0)
    = 0 := by
  apply Finset.sum_eq_zero
  intro v _
  exact r409_hzero1 m hA1 v

private theorem r409_hmem2 {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P))
    (hA2 : m (r409_fifth P) = m (r409_sixth P)
      ∧ m (r409_sixth P) = m (r409_seventh P)
      ∧ m (r409_seventh P) = m (r409_eighth P))
    (hne5 : r409_base Q ≠ r409_fifth Q) (hne6 : r409_base Q ≠ r409_sixth Q)
    (hne7 : r409_base Q ≠ r409_seventh Q) (hne8 : r409_base Q ≠ r409_eighth Q)
    (v : ZMod Q) :
    (if v ∈ r409_pointSet (Q := Q) m (r409_fifth Q) then (1 : ℝ) else 0)
      * (if v ∈ r409_pointSet (Q := Q) m (r409_sixth Q) then (1 : ℝ) else 0)
      * (if v ∈ r409_pointSet (Q := Q) m (r409_seventh Q) then (1 : ℝ) else 0)
      * (if v ∈ r409_pointSet (Q := Q) m (r409_eighth Q) then (1 : ℝ) else 0)
    = (if v ∈ r409_pointSet (Q := Q) m (r409_fifth Q) then (1 : ℝ) else 0) := by
  have hvt6 := r409_vt_mem_sixth m hA2.1 hne5 hne6
  have hvt7 := r409_vt_mem_seventh m (hA2.1.trans hA2.2.1) hne5 hne7
  have hvt8 := r409_vt_mem_eighth m ((hA2.1.trans hA2.2.1).trans hA2.2.2)
    hne5 hne8
  by_cases hv : v ∈ r409_pointSet (Q := Q) m (r409_fifth Q)
  · simp [hv, hvt6 v hv, hvt7 v hv, hvt8 v hv]
  · simp [hv]

private theorem r409_hzero2 {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P))
    (hA2 : ¬(m (r409_fifth P) = m (r409_sixth P)
      ∧ m (r409_sixth P) = m (r409_seventh P)
      ∧ m (r409_seventh P) = m (r409_eighth P))) (v : ZMod Q) :
    (if v ∈ r409_pointSet (Q := Q) m (r409_fifth Q) then (1 : ℝ) else 0)
      * (if v ∈ r409_pointSet (Q := Q) m (r409_sixth Q) then (1 : ℝ) else 0)
      * (if v ∈ r409_pointSet (Q := Q) m (r409_seventh Q) then (1 : ℝ) else 0)
      * (if v ∈ r409_pointSet (Q := Q) m (r409_eighth Q) then (1 : ℝ) else 0)
    = 0 := by
  by_cases h5 : v ∈ r409_pointSet (Q := Q) m (r409_fifth Q)
  · by_cases h6 : v ∈ r409_pointSet (Q := Q) m (r409_sixth Q)
    · by_cases h7 : v ∈ r409_pointSet (Q := Q) m (r409_seventh Q)
      · by_cases h8 : v ∈ r409_pointSet (Q := Q) m (r409_eighth Q)
        · exact (r409_vt_empty2 m hA2 v h5 h6 h7 h8).elim
        · simp [h5, h6, h7, h8]
      · simp [h5, h6, h7]
    · simp [h5, h6]
  · simp [h5]

private theorem r409_hX2 {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P))
    (hA2 : m (r409_fifth P) = m (r409_sixth P)
      ∧ m (r409_sixth P) = m (r409_seventh P)
      ∧ m (r409_seventh P) = m (r409_eighth P))
    (hne5 : r409_base Q ≠ r409_fifth Q) (hne6 : r409_base Q ≠ r409_sixth Q)
    (hne7 : r409_base Q ≠ r409_seventh Q) (hne8 : r409_base Q ≠ r409_eighth Q) :
    ∑ v : ZMod Q,
      (if v ∈ r409_pointSet (Q := Q) m (r409_fifth Q) then (1 : ℝ) else 0)
      * (if v ∈ r409_pointSet (Q := Q) m (r409_sixth Q) then (1 : ℝ) else 0)
      * (if v ∈ r409_pointSet (Q := Q) m (r409_seventh Q) then (1 : ℝ) else 0)
      * (if v ∈ r409_pointSet (Q := Q) m (r409_eighth Q) then (1 : ℝ) else 0)
    = ((Q / P : ℕ) : ℝ) := by
  rw [Finset.sum_congr rfl (fun v _ => r409_hmem2 m hA2 hne5 hne6 hne7 hne8 v),
    ← Finset.sum_filter]
  have hfil2 : (Finset.univ.filter
      (fun v : ZMod Q => v ∈ r409_pointSet (Q := Q) m (r409_fifth Q)))
      = r409_pointSet (Q := Q) m (r409_fifth Q) := by
    ext v; simp
  rw [hfil2, Finset.sum_const, nsmul_eq_mul, mul_one, r409_card_div_fifth m]

private theorem r409_hX20 {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P))
    (hA2 : ¬(m (r409_fifth P) = m (r409_sixth P)
      ∧ m (r409_sixth P) = m (r409_seventh P)
      ∧ m (r409_seventh P) = m (r409_eighth P))) :
    ∑ v : ZMod Q,
      (if v ∈ r409_pointSet (Q := Q) m (r409_fifth Q) then (1 : ℝ) else 0)
      * (if v ∈ r409_pointSet (Q := Q) m (r409_sixth Q) then (1 : ℝ) else 0)
      * (if v ∈ r409_pointSet (Q := Q) m (r409_seventh Q) then (1 : ℝ) else 0)
      * (if v ∈ r409_pointSet (Q := Q) m (r409_eighth Q) then (1 : ℝ) else 0)
    = 0 := by
  apply Finset.sum_eq_zero
  intro v _
  exact r409_hzero2 m hA2 v

private theorem r409_sum_factor2 {α β : Type*} {M : Type*} [Semiring M]
    {s : Finset α} {t : Finset β} (R : M) (F : α → M) (G : β → M) :
    ∑ x ∈ s, ∑ y ∈ t, R * F x * G y
      = R * (∑ x ∈ s, F x) * (∑ y ∈ t, G y) := by
  rw [Finset.sum_congr rfl (fun x _ => (Finset.mul_sum t G (R * F x)).symm),
    ← Finset.sum_mul, ← Finset.mul_sum]

/-! ### 7. The diagonal counts -/

private theorem r409_diag_sum1 {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P))
    (hwz1 : r409_base Q ≠ r409_step Q) (hwz2 : r409_step Q ≠ r409_third Q)
    (hwz3 : r409_base Q ≠ r409_third Q)
    (hwz4 : r409_third Q ≠ r409_fourth Q) (hwz5 : r409_step Q ≠ r409_fourth Q)
    (hwz6 : r409_base Q ≠ r409_fourth Q) :
    ∑ j ∈ Fintype.piFinset (r409_pointSet (Q := Q) m), r409_agree1 j
      = if m (r409_base P) = m (r409_step P) ∧ m (r409_step P) = m (r409_third P)
          ∧ m (r409_third P) = m (r409_fourth P) then
          ((Q / P : ℕ) : ℝ) * r409_R''1 (Q := Q) m
        else 0 := by
  rw [Finset.sum_congr rfl (fun j _ => r409_vt1 j), Finset.sum_comm]
  have hB : ∀ v : ZMod Q,
      ∑ j ∈ Fintype.piFinset (r409_pointSet (Q := Q) m),
        (if j (r409_base Q) = v then (1 : ℝ) else 0)
          * (if j (r409_step Q) = v then (1 : ℝ) else 0)
          * (if j (r409_third Q) = v then (1 : ℝ) else 0)
          * (if j (r409_fourth Q) = v then (1 : ℝ) else 0)
      = r409_R''1 (Q := Q) m
        * ((if v ∈ r409_pointSet (Q := Q) m (r409_base Q) then (1 : ℝ) else 0)
          * (if v ∈ r409_pointSet (Q := Q) m (r409_step Q) then (1 : ℝ) else 0)
          * (if v ∈ r409_pointSet (Q := Q) m (r409_third Q) then (1 : ℝ) else 0)
          * (if v ∈ r409_pointSet (Q := Q) m (r409_fourth Q) then (1 : ℝ) else 0)) := by
    intro v
    have hA2 : ∀ j : ((Fin 4 → ZMod Q) → ZMod Q),
        (if j (r409_base Q) = v then (1 : ℝ) else 0)
          * (if j (r409_step Q) = v then (1 : ℝ) else 0)
          * (if j (r409_third Q) = v then (1 : ℝ) else 0)
          * (if j (r409_fourth Q) = v then (1 : ℝ) else 0)
        = ∏ y ∈ (Finset.univ : Finset (Fin 4 → ZMod Q)), r409_diagF1 v y (j y) := by
      intro j
      rw [r409_prod_split4 (r409_base Q) (r409_step Q) (r409_third Q)
          (r409_fourth Q) hwz1 hwz2 hwz3 hwz4 hwz5 hwz6
          (fun y => r409_diagF1 v y (j y)),
        r409_diagF1_z v (j (r409_base Q)),
        r409_diagF1_w v (j (r409_step Q)) hwz1,
        r409_diagF1_t v (j (r409_third Q)) hwz2 hwz3,
        r409_diagF1_f v (j (r409_fourth Q)) hwz4 hwz5 hwz6,
        Finset.prod_congr rfl (fun y hy => by
          rw [r409_diagF1_rest v y (j y)
            ((Finset.mem_erase.mp (Finset.mem_erase.mp
              (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2).2).1)
            ((Finset.mem_erase.mp (Finset.mem_erase.mp
              (Finset.mem_erase.mp hy).2).2).1)
            ((Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1)
            ((Finset.mem_erase.mp hy).1)]),
        Finset.prod_const, one_pow, mul_one]
    rw [Finset.sum_congr rfl (fun j _ => hA2 j),
      ← Finset.prod_univ_sum (f := r409_diagF1 v),
      r409_prod_split4 (r409_base Q) (r409_step Q) (r409_third Q)
        (r409_fourth Q) hwz1 hwz2 hwz3 hwz4 hwz5 hwz6
        (fun y => ∑ u ∈ r409_pointSet (Q := Q) m y, r409_diagF1 v y u)]
    have hz : ∑ u ∈ r409_pointSet (Q := Q) m (r409_base Q),
        r409_diagF1 v (r409_base Q) u
        = (if v ∈ r409_pointSet (Q := Q) m (r409_base Q) then (1 : ℝ) else 0) := by
      rw [Finset.sum_congr rfl (fun u _ => r409_diagF1_z v u), Finset.sum_ite_eq']
    have hw : ∑ u ∈ r409_pointSet (Q := Q) m (r409_step Q),
        r409_diagF1 v (r409_step Q) u
        = (if v ∈ r409_pointSet (Q := Q) m (r409_step Q) then (1 : ℝ) else 0) := by
      rw [Finset.sum_congr rfl (fun u _ => r409_diagF1_w v u hwz1), Finset.sum_ite_eq']
    have ht : ∑ u ∈ r409_pointSet (Q := Q) m (r409_third Q),
        r409_diagF1 v (r409_third Q) u
        = (if v ∈ r409_pointSet (Q := Q) m (r409_third Q) then (1 : ℝ) else 0) := by
      rw [Finset.sum_congr rfl (fun u _ => r409_diagF1_t v u hwz2 hwz3), Finset.sum_ite_eq']
    have hf : ∑ u ∈ r409_pointSet (Q := Q) m (r409_fourth Q),
        r409_diagF1 v (r409_fourth Q) u
        = (if v ∈ r409_pointSet (Q := Q) m (r409_fourth Q) then (1 : ℝ) else 0) := by
      rw [Finset.sum_congr rfl (fun u _ => r409_diagF1_f v u hwz4 hwz5 hwz6), Finset.sum_ite_eq']
    have hr : ∏ y ∈ (((Finset.univ.erase (r409_base Q)).erase
          (r409_step Q)).erase (r409_third Q)).erase (r409_fourth Q),
        ∑ u ∈ r409_pointSet (Q := Q) m y, r409_diagF1 v y u
        = r409_R''1 (Q := Q) m := by
      simp only [r409_R''1]
      rw [Finset.prod_congr rfl (fun y hy => by
        rw [Finset.sum_congr rfl (fun u _ =>
          r409_diagF1_rest v y u
            ((Finset.mem_erase.mp (Finset.mem_erase.mp
              (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2).2).1)
            ((Finset.mem_erase.mp (Finset.mem_erase.mp
              (Finset.mem_erase.mp hy).2).2).1)
            ((Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1)
            ((Finset.mem_erase.mp hy).1)),
          Finset.sum_const, nsmul_eq_mul, mul_one])]
    rw [hz, hw, ht, hf, hr]
    ring
  rw [Finset.sum_congr rfl (fun v _ => hB v), ← Finset.mul_sum]
  by_cases hA1 : m (r409_base P) = m (r409_step P)
    ∧ m (r409_step P) = m (r409_third P)
    ∧ m (r409_third P) = m (r409_fourth P)
  · rw [r409_hX1 m hA1 hwz1 hwz3 hwz6]
    simp [hA1, mul_comm]
  · rw [r409_hX10 m hA1]
    simp [hA1]

private theorem r409_diag_sum2 {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P))
    (h56 : r409_fifth Q ≠ r409_sixth Q) (h67 : r409_sixth Q ≠ r409_seventh Q)
    (h57 : r409_fifth Q ≠ r409_seventh Q)
    (h78 : r409_seventh Q ≠ r409_eighth Q) (h68 : r409_sixth Q ≠ r409_eighth Q)
    (h58 : r409_fifth Q ≠ r409_eighth Q)
    (hne5 : r409_base Q ≠ r409_fifth Q) (hne6 : r409_base Q ≠ r409_sixth Q)
    (hne7 : r409_base Q ≠ r409_seventh Q) (hne8 : r409_base Q ≠ r409_eighth Q) :
    ∑ j ∈ Fintype.piFinset (r409_pointSet (Q := Q) m), r409_agree2 j
      = if m (r409_fifth P) = m (r409_sixth P)
          ∧ m (r409_sixth P) = m (r409_seventh P)
          ∧ m (r409_seventh P) = m (r409_eighth P) then
          ((Q / P : ℕ) : ℝ) * r409_R''2 (Q := Q) m
        else 0 := by
  rw [Finset.sum_congr rfl (fun j _ => r409_vt2 j), Finset.sum_comm]
  have hB : ∀ v : ZMod Q,
      ∑ j ∈ Fintype.piFinset (r409_pointSet (Q := Q) m),
        (if j (r409_fifth Q) = v then (1 : ℝ) else 0)
          * (if j (r409_sixth Q) = v then (1 : ℝ) else 0)
          * (if j (r409_seventh Q) = v then (1 : ℝ) else 0)
          * (if j (r409_eighth Q) = v then (1 : ℝ) else 0)
      = r409_R''2 (Q := Q) m
        * ((if v ∈ r409_pointSet (Q := Q) m (r409_fifth Q) then (1 : ℝ) else 0)
          * (if v ∈ r409_pointSet (Q := Q) m (r409_sixth Q) then (1 : ℝ) else 0)
          * (if v ∈ r409_pointSet (Q := Q) m (r409_seventh Q) then (1 : ℝ) else 0)
          * (if v ∈ r409_pointSet (Q := Q) m (r409_eighth Q) then (1 : ℝ) else 0)) := by
    intro v
    have hA2 : ∀ j : ((Fin 4 → ZMod Q) → ZMod Q),
        (if j (r409_fifth Q) = v then (1 : ℝ) else 0)
          * (if j (r409_sixth Q) = v then (1 : ℝ) else 0)
          * (if j (r409_seventh Q) = v then (1 : ℝ) else 0)
          * (if j (r409_eighth Q) = v then (1 : ℝ) else 0)
        = ∏ y ∈ (Finset.univ : Finset (Fin 4 → ZMod Q)), r409_diagF2 v y (j y) := by
      intro j
      rw [r409_prod_split4 (r409_fifth Q) (r409_sixth Q) (r409_seventh Q)
          (r409_eighth Q) h56 h67 h57 h78 h68 h58
          (fun y => r409_diagF2 v y (j y)),
        r409_diagF2_fi v (j (r409_fifth Q)),
        r409_diagF2_si v (j (r409_sixth Q)) h56,
        r409_diagF2_se v (j (r409_seventh Q)) h67 h57,
        r409_diagF2_ei v (j (r409_eighth Q)) h78 h68 h58,
        Finset.prod_congr rfl (fun y hy => by
          rw [r409_diagF2_rest v y (j y)
            ((Finset.mem_erase.mp (Finset.mem_erase.mp
              (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2).2).1)
            ((Finset.mem_erase.mp (Finset.mem_erase.mp
              (Finset.mem_erase.mp hy).2).2).1)
            ((Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1)
            ((Finset.mem_erase.mp hy).1)]),
        Finset.prod_const, one_pow, mul_one]
    rw [Finset.sum_congr rfl (fun j _ => hA2 j),
      ← Finset.prod_univ_sum (f := r409_diagF2 v),
      r409_prod_split4 (r409_fifth Q) (r409_sixth Q) (r409_seventh Q)
        (r409_eighth Q) h56 h67 h57 h78 h68 h58
        (fun y => ∑ u ∈ r409_pointSet (Q := Q) m y, r409_diagF2 v y u)]
    have hf5 : ∑ u ∈ r409_pointSet (Q := Q) m (r409_fifth Q),
        r409_diagF2 v (r409_fifth Q) u
        = (if v ∈ r409_pointSet (Q := Q) m (r409_fifth Q) then (1 : ℝ) else 0) := by
      rw [Finset.sum_congr rfl (fun u _ => r409_diagF2_fi v u), Finset.sum_ite_eq']
    have hs6 : ∑ u ∈ r409_pointSet (Q := Q) m (r409_sixth Q),
        r409_diagF2 v (r409_sixth Q) u
        = (if v ∈ r409_pointSet (Q := Q) m (r409_sixth Q) then (1 : ℝ) else 0) := by
      rw [Finset.sum_congr rfl (fun u _ => r409_diagF2_si v u h56), Finset.sum_ite_eq']
    have hs7 : ∑ u ∈ r409_pointSet (Q := Q) m (r409_seventh Q),
        r409_diagF2 v (r409_seventh Q) u
        = (if v ∈ r409_pointSet (Q := Q) m (r409_seventh Q) then (1 : ℝ) else 0) := by
      rw [Finset.sum_congr rfl (fun u _ => r409_diagF2_se v u h67 h57), Finset.sum_ite_eq']
    have he8 : ∑ u ∈ r409_pointSet (Q := Q) m (r409_eighth Q),
        r409_diagF2 v (r409_eighth Q) u
        = (if v ∈ r409_pointSet (Q := Q) m (r409_eighth Q) then (1 : ℝ) else 0) := by
      rw [Finset.sum_congr rfl (fun u _ => r409_diagF2_ei v u h78 h68 h58), Finset.sum_ite_eq']
    have hr : ∏ y ∈ (((Finset.univ.erase (r409_fifth Q)).erase
          (r409_sixth Q)).erase (r409_seventh Q)).erase (r409_eighth Q),
        ∑ u ∈ r409_pointSet (Q := Q) m y, r409_diagF2 v y u
        = r409_R''2 (Q := Q) m := by
      simp only [r409_R''2]
      rw [Finset.prod_congr rfl (fun y hy => by
        rw [Finset.sum_congr rfl (fun u _ =>
          r409_diagF2_rest v y u
            ((Finset.mem_erase.mp (Finset.mem_erase.mp
              (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2).2).1)
            ((Finset.mem_erase.mp (Finset.mem_erase.mp
              (Finset.mem_erase.mp hy).2).2).1)
            ((Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1)
            ((Finset.mem_erase.mp hy).1)),
          Finset.sum_const, nsmul_eq_mul, mul_one])]
    rw [hf5, hs6, hs7, he8, hr]
    ring
  rw [Finset.sum_congr rfl (fun v _ => hB v), ← Finset.mul_sum]
  by_cases hA2 : m (r409_fifth P) = m (r409_sixth P)
    ∧ m (r409_sixth P) = m (r409_seventh P)
    ∧ m (r409_seventh P) = m (r409_eighth P)
  · rw [r409_hX2 m hA2 hne5 hne6 hne7 hne8]
    simp [hA2, mul_comm]
  · rw [r409_hX20 m hA2]
    simp [hA2]

private theorem r409_diag_sum12 {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P))
    (h01 : r409_base Q ≠ r409_step Q) (h02 : r409_base Q ≠ r409_third Q)
    (h03 : r409_base Q ≠ r409_fourth Q) (h04 : r409_base Q ≠ r409_fifth Q)
    (h05 : r409_base Q ≠ r409_sixth Q) (h06 : r409_base Q ≠ r409_seventh Q)
    (h07 : r409_base Q ≠ r409_eighth Q)
    (h12 : r409_step Q ≠ r409_third Q) (h13 : r409_step Q ≠ r409_fourth Q)
    (h14 : r409_step Q ≠ r409_fifth Q) (h15 : r409_step Q ≠ r409_sixth Q)
    (h16 : r409_step Q ≠ r409_seventh Q) (h17 : r409_step Q ≠ r409_eighth Q)
    (h23 : r409_third Q ≠ r409_fourth Q) (h24 : r409_third Q ≠ r409_fifth Q)
    (h25 : r409_third Q ≠ r409_sixth Q) (h26 : r409_third Q ≠ r409_seventh Q)
    (h27 : r409_third Q ≠ r409_eighth Q)
    (h34 : r409_fourth Q ≠ r409_fifth Q) (h35 : r409_fourth Q ≠ r409_sixth Q)
    (h36 : r409_fourth Q ≠ r409_seventh Q) (h37 : r409_fourth Q ≠ r409_eighth Q)
    (h45 : r409_fifth Q ≠ r409_sixth Q) (h46 : r409_fifth Q ≠ r409_seventh Q)
    (h47 : r409_fifth Q ≠ r409_eighth Q)
    (h56 : r409_sixth Q ≠ r409_seventh Q) (h57 : r409_sixth Q ≠ r409_eighth Q)
    (h67 : r409_seventh Q ≠ r409_eighth Q) :
    ∑ j ∈ Fintype.piFinset (r409_pointSet (Q := Q) m), r409_agree1 j * r409_agree2 j
      = if (m (r409_base P) = m (r409_step P)
          ∧ m (r409_step P) = m (r409_third P)
          ∧ m (r409_third P) = m (r409_fourth P))
          ∧ (m (r409_fifth P) = m (r409_sixth P)
          ∧ m (r409_sixth P) = m (r409_seventh P)
          ∧ m (r409_seventh P) = m (r409_eighth P)) then
          ((Q / P : ℕ) : ℝ) * ((Q / P : ℕ) : ℝ) * r409_R''8 (Q := Q) m
        else 0 := by
  rw [Finset.sum_congr rfl (fun j _ => r409_vt12 j), r409_sum_comm2]
  have hB8 : ∀ (v₁ v₂ : ZMod Q),
      ∑ j ∈ Fintype.piFinset (r409_pointSet (Q := Q) m),
        (if j (r409_base Q) = v₁ then (1 : ℝ) else 0)
          * (if j (r409_step Q) = v₁ then (1 : ℝ) else 0)
          * (if j (r409_third Q) = v₁ then (1 : ℝ) else 0)
          * (if j (r409_fourth Q) = v₁ then (1 : ℝ) else 0)
          * (if j (r409_fifth Q) = v₂ then (1 : ℝ) else 0)
          * (if j (r409_sixth Q) = v₂ then (1 : ℝ) else 0)
          * (if j (r409_seventh Q) = v₂ then (1 : ℝ) else 0)
          * (if j (r409_eighth Q) = v₂ then (1 : ℝ) else 0)
      = r409_R''8 (Q := Q) m
        * ((if v₁ ∈ r409_pointSet (Q := Q) m (r409_base Q) then (1 : ℝ) else 0)
          * (if v₁ ∈ r409_pointSet (Q := Q) m (r409_step Q) then (1 : ℝ) else 0)
          * (if v₁ ∈ r409_pointSet (Q := Q) m (r409_third Q) then (1 : ℝ) else 0)
          * (if v₁ ∈ r409_pointSet (Q := Q) m (r409_fourth Q) then (1 : ℝ) else 0))
        * ((if v₂ ∈ r409_pointSet (Q := Q) m (r409_fifth Q) then (1 : ℝ) else 0)
          * (if v₂ ∈ r409_pointSet (Q := Q) m (r409_sixth Q) then (1 : ℝ) else 0)
          * (if v₂ ∈ r409_pointSet (Q := Q) m (r409_seventh Q) then (1 : ℝ) else 0)
          * (if v₂ ∈ r409_pointSet (Q := Q) m (r409_eighth Q) then (1 : ℝ) else 0)) := by
    intro v₁ v₂
    have hA2 : ∀ j : ((Fin 4 → ZMod Q) → ZMod Q),
        (if j (r409_base Q) = v₁ then (1 : ℝ) else 0)
          * (if j (r409_step Q) = v₁ then (1 : ℝ) else 0)
          * (if j (r409_third Q) = v₁ then (1 : ℝ) else 0)
          * (if j (r409_fourth Q) = v₁ then (1 : ℝ) else 0)
          * (if j (r409_fifth Q) = v₂ then (1 : ℝ) else 0)
          * (if j (r409_sixth Q) = v₂ then (1 : ℝ) else 0)
          * (if j (r409_seventh Q) = v₂ then (1 : ℝ) else 0)
          * (if j (r409_eighth Q) = v₂ then (1 : ℝ) else 0)
        = ∏ y ∈ (Finset.univ : Finset (Fin 4 → ZMod Q)),
            r409_diagF8 v₁ v₂ y (j y) := by
      intro j
      rw [r409_prod_split8 h01 h02 h03 h04 h05 h06 h07
          h12 h13 h14 h15 h16 h17
          h23 h24 h25 h26 h27
          h34 h35 h36 h37
          h45 h46 h47
          h56 h57 h67
          (fun y => r409_diagF8 v₁ v₂ y (j y)),
        r409_diagF8_z v₁ v₂ (j (r409_base Q)),
        r409_diagF8_w v₁ v₂ (j (r409_step Q)) h01,
        r409_diagF8_t v₁ v₂ (j (r409_third Q)) h12 h02,
        r409_diagF8_f v₁ v₂ (j (r409_fourth Q)) h23 h13 h03,
        r409_diagF8_fi v₁ v₂ (j (r409_fifth Q)) h04 h14 h24 h34,
        r409_diagF8_si v₁ v₂ (j (r409_sixth Q)) h05 h15 h25 h35 h45,
        r409_diagF8_se v₁ v₂ (j (r409_seventh Q)) h06 h16 h26 h36 h46 h56,
        r409_diagF8_ei v₁ v₂ (j (r409_eighth Q)) h07 h17 h27 h37 h47 h57 h67,
        Finset.prod_congr rfl (fun y hy => by
          rw [r409_diagF8_rest v₁ v₂ y (j y) hy]),
        Finset.prod_const, one_pow, mul_one]
    rw [Finset.sum_congr rfl (fun j _ => hA2 j),
      ← Finset.prod_univ_sum (f := r409_diagF8 v₁ v₂),
      r409_prod_split8 h01 h02 h03 h04 h05 h06 h07
        h12 h13 h14 h15 h16 h17
        h23 h24 h25 h26 h27
        h34 h35 h36 h37
        h45 h46 h47
        h56 h57 h67
        (fun y => ∑ u ∈ r409_pointSet (Q := Q) m y, r409_diagF8 v₁ v₂ y u)]
    have hz : ∑ u ∈ r409_pointSet (Q := Q) m (r409_base Q),
        r409_diagF8 v₁ v₂ (r409_base Q) u
        = (if v₁ ∈ r409_pointSet (Q := Q) m (r409_base Q) then (1 : ℝ) else 0) := by
      rw [Finset.sum_congr rfl (fun u _ => r409_diagF8_z v₁ v₂ u), Finset.sum_ite_eq']
    have hw : ∑ u ∈ r409_pointSet (Q := Q) m (r409_step Q),
        r409_diagF8 v₁ v₂ (r409_step Q) u
        = (if v₁ ∈ r409_pointSet (Q := Q) m (r409_step Q) then (1 : ℝ) else 0) := by
      rw [Finset.sum_congr rfl (fun u _ => r409_diagF8_w v₁ v₂ u h01), Finset.sum_ite_eq']
    have ht : ∑ u ∈ r409_pointSet (Q := Q) m (r409_third Q),
        r409_diagF8 v₁ v₂ (r409_third Q) u
        = (if v₁ ∈ r409_pointSet (Q := Q) m (r409_third Q) then (1 : ℝ) else 0) := by
      rw [Finset.sum_congr rfl (fun u _ => r409_diagF8_t v₁ v₂ u h12 h02), Finset.sum_ite_eq']
    have hf : ∑ u ∈ r409_pointSet (Q := Q) m (r409_fourth Q),
        r409_diagF8 v₁ v₂ (r409_fourth Q) u
        = (if v₁ ∈ r409_pointSet (Q := Q) m (r409_fourth Q) then (1 : ℝ) else 0) := by
      rw [Finset.sum_congr rfl (fun u _ => r409_diagF8_f v₁ v₂ u h23 h13 h03), Finset.sum_ite_eq']
    have hf5 : ∑ u ∈ r409_pointSet (Q := Q) m (r409_fifth Q),
        r409_diagF8 v₁ v₂ (r409_fifth Q) u
        = (if v₂ ∈ r409_pointSet (Q := Q) m (r409_fifth Q) then (1 : ℝ) else 0) := by
      rw [Finset.sum_congr rfl (fun u _ => r409_diagF8_fi v₁ v₂ u h04 h14 h24 h34), Finset.sum_ite_eq']
    have hs6 : ∑ u ∈ r409_pointSet (Q := Q) m (r409_sixth Q),
        r409_diagF8 v₁ v₂ (r409_sixth Q) u
        = (if v₂ ∈ r409_pointSet (Q := Q) m (r409_sixth Q) then (1 : ℝ) else 0) := by
      rw [Finset.sum_congr rfl (fun u _ => r409_diagF8_si v₁ v₂ u h05 h15 h25 h35 h45), Finset.sum_ite_eq']
    have hs7 : ∑ u ∈ r409_pointSet (Q := Q) m (r409_seventh Q),
        r409_diagF8 v₁ v₂ (r409_seventh Q) u
        = (if v₂ ∈ r409_pointSet (Q := Q) m (r409_seventh Q) then (1 : ℝ) else 0) := by
      rw [Finset.sum_congr rfl (fun u _ => r409_diagF8_se v₁ v₂ u h06 h16 h26 h36 h46 h56), Finset.sum_ite_eq']
    have he8 : ∑ u ∈ r409_pointSet (Q := Q) m (r409_eighth Q),
        r409_diagF8 v₁ v₂ (r409_eighth Q) u
        = (if v₂ ∈ r409_pointSet (Q := Q) m (r409_eighth Q) then (1 : ℝ) else 0) := by
      rw [Finset.sum_congr rfl (fun u _ => r409_diagF8_ei v₁ v₂ u h07 h17 h27 h37 h47 h57 h67), Finset.sum_ite_eq']
    have hr8 : ∏ y ∈ r409_E8 (Q := Q),
        ∑ u ∈ r409_pointSet (Q := Q) m y, r409_diagF8 v₁ v₂ y u
        = r409_R''8 (Q := Q) m := by
      simp only [r409_R''8]
      rw [Finset.prod_congr rfl (fun y hy => by
        rw [Finset.sum_congr rfl (fun u _ => r409_diagF8_rest v₁ v₂ y u hy),
          Finset.sum_const, nsmul_eq_mul, mul_one])]
    rw [hz, hw, ht, hf, hf5, hs6, hs7, he8, hr8]
    ring
  have hC1 : ∀ v₁ : ZMod Q,
      ∑ v₂ : ZMod Q,
        ∑ j ∈ Fintype.piFinset (r409_pointSet (Q := Q) m),
        (if j (r409_base Q) = v₁ then (1 : ℝ) else 0)
          * (if j (r409_step Q) = v₁ then (1 : ℝ) else 0)
          * (if j (r409_third Q) = v₁ then (1 : ℝ) else 0)
          * (if j (r409_fourth Q) = v₁ then (1 : ℝ) else 0)
          * (if j (r409_fifth Q) = v₂ then (1 : ℝ) else 0)
          * (if j (r409_sixth Q) = v₂ then (1 : ℝ) else 0)
          * (if j (r409_seventh Q) = v₂ then (1 : ℝ) else 0)
          * (if j (r409_eighth Q) = v₂ then (1 : ℝ) else 0)
      = ∑ v₂ : ZMod Q,
        r409_R''8 (Q := Q) m
          * ((if v₁ ∈ r409_pointSet (Q := Q) m (r409_base Q) then (1 : ℝ) else 0)
            * (if v₁ ∈ r409_pointSet (Q := Q) m (r409_step Q) then (1 : ℝ) else 0)
            * (if v₁ ∈ r409_pointSet (Q := Q) m (r409_third Q) then (1 : ℝ) else 0)
            * (if v₁ ∈ r409_pointSet (Q := Q) m (r409_fourth Q) then (1 : ℝ) else 0))
          * ((if v₂ ∈ r409_pointSet (Q := Q) m (r409_fifth Q) then (1 : ℝ) else 0)
            * (if v₂ ∈ r409_pointSet (Q := Q) m (r409_sixth Q) then (1 : ℝ) else 0)
            * (if v₂ ∈ r409_pointSet (Q := Q) m (r409_seventh Q) then (1 : ℝ) else 0)
            * (if v₂ ∈ r409_pointSet (Q := Q) m (r409_eighth Q) then (1 : ℝ) else 0)) :=
    fun v₁ => Finset.sum_congr rfl (fun v₂ _ => hB8 v₁ v₂)
  rw [Finset.sum_congr rfl (fun v₁ _ => hC1 v₁), r409_sum_factor2]
  by_cases hA1 : m (r409_base P) = m (r409_step P)
    ∧ m (r409_step P) = m (r409_third P)
    ∧ m (r409_third P) = m (r409_fourth P)
  · by_cases hA2 : m (r409_fifth P) = m (r409_sixth P)
      ∧ m (r409_sixth P) = m (r409_seventh P)
      ∧ m (r409_seventh P) = m (r409_eighth P)
    · rw [r409_hX1 m hA1 h01 h02 h03, r409_hX2 m hA2 h04 h05 h06 h07]
      simp only [hA1, hA2, and_self, ite_true]
      ring
    · rw [r409_hX1 m hA1 h01 h02 h03, r409_hX20 m hA2]
      simp [hA2]
  · rw [r409_hX10 m hA1]
    simp [hA1]

/-! ### 8. The fibre sum: the stone's public face -/

theorem r409_fiber_sum (β k : ℝ) (hβ : β ≠ 0) (hk : 0 ≤ k)
    {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P)) :
    ∑ j ∈ Finset.univ.filter
        (fun j => r394_cfgProj (L := P) (L' := Q) j = m),
      Real.exp (-(β * r409_sumV β k Q j))
    = r408_fiberConst P Q * Real.exp (-(β * r409_sumV β k P m)) := by
  rw [Finset.sum_congr rfl (fun j _ => r409_boltzmann β k hβ hk j),
    r409_fiber_eq_pi m, r409_boltzmann β k hβ hk m]
  have hexp : ∀ j : ((Fin 4 → ZMod Q) → ZMod Q),
      (1 + k * ((Q : ℕ) : ℝ) ^ 3 * r409_agree1 j)
        * (1 + k * ((Q : ℕ) : ℝ) ^ 3 * r409_agree2 j)
      = 1 + ((k * ((Q : ℕ) : ℝ) ^ 3) * r409_agree1 j
          + (k * ((Q : ℕ) : ℝ) ^ 3) * r409_agree2 j
          + (k * k * ((Q : ℕ) : ℝ) ^ 6) * (r409_agree1 j * r409_agree2 j)) := by
    intro j; ring
  rw [Finset.sum_congr rfl (fun j _ => hexp j),
    Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  by_cases hQ1 : Q = 1
  · subst hQ1
    have hP1 : P = 1 := by
      have hd : P ∣ 1 := Fact.out
      have hle := Nat.le_of_dvd (by norm_num : (0 : ℕ) < 1) hd
      have h0 : P ≠ 0 := NeZero.ne P
      omega
    subst hP1
    have hAgree1 : ∀ j : ((Fin 4 → ZMod 1) → ZMod 1), r409_agree1 j = 1 := by
      intro j; simp [r409_agree1, r409_base_step_one, r409_step_third_one, r409_third_fourth_one]
    have hAgree2 : ∀ j : ((Fin 4 → ZMod 1) → ZMod 1), r409_agree2 j = 1 := by
      intro j; simp [r409_agree2, r409_fifth_sixth_one, r409_sixth_seventh_one, r409_seventh_eighth_one]
    simp only [hAgree1, hAgree2, mul_one]
    rw [Finset.sum_const, r409_pi_prod m,
      Finset.prod_eq_one (fun y _ => by
        by_cases hy : ∃ x : Fin 4 → ZMod 1, zmodE (L := 1) (L' := 1) x = y
        · rw [r409_site_card_img m y hy]; rfl
        · rw [r409_site_card_free m y hy]),
      one_nsmul]
    rw [r408_fiberConst]
    norm_num
    ring
  · have h2Q : 2 ≤ Q := by have h0 : Q ≠ 0 := NeZero.ne Q; omega
    have hstep0 : (r409_step Q) (0 : Fin 4) = 1 := by simp [r409_step]
    have hstep1 : (r409_step Q) (1 : Fin 4) = 0 := by simp [r409_step]
    have hstep2 : (r409_step Q) (2 : Fin 4) = 0 := by simp [r409_step]
    have hthird0 : (r409_third Q) (0 : Fin 4) = 0 := by simp [r409_third]
    have hthird1 : (r409_third Q) (1 : Fin 4) = 1 := by simp [r409_third]
    have hthird2 : (r409_third Q) (2 : Fin 4) = 0 := by simp [r409_third]
    have hfourth0 : (r409_fourth Q) (0 : Fin 4) = 1 := by simp [r409_fourth]
    have hfourth1 : (r409_fourth Q) (1 : Fin 4) = 1 := by simp [r409_fourth]
    have hfourth2 : (r409_fourth Q) (2 : Fin 4) = 0 := by simp [r409_fourth]
    have hfifth0 : (r409_fifth Q) (0 : Fin 4) = 0 := by simp [r409_fifth]
    have hfifth1 : (r409_fifth Q) (1 : Fin 4) = 0 := by simp [r409_fifth]
    have hfifth2 : (r409_fifth Q) (2 : Fin 4) = 1 := by simp [r409_fifth]
    have hsixth0 : (r409_sixth Q) (0 : Fin 4) = 1 := by simp [r409_sixth]
    have hsixth1 : (r409_sixth Q) (1 : Fin 4) = 0 := by simp [r409_sixth]
    have hsixth2 : (r409_sixth Q) (2 : Fin 4) = 1 := by simp [r409_sixth]
    have hseventh0 : (r409_seventh Q) (0 : Fin 4) = 0 := by simp [r409_seventh]
    have hseventh1 : (r409_seventh Q) (1 : Fin 4) = 1 := by simp [r409_seventh]
    have hseventh2 : (r409_seventh Q) (2 : Fin 4) = 1 := by simp [r409_seventh]
    have heighth0 : (r409_eighth Q) (0 : Fin 4) = 1 := by simp [r409_eighth]
    have heighth1 : (r409_eighth Q) (1 : Fin 4) = 1 := by simp [r409_eighth]
    have heighth2 : (r409_eighth Q) (2 : Fin 4) = 1 := by simp [r409_eighth]
    have h01 : r409_base Q ≠ r409_step Q := r409_01ne h2Q _ _ 0 rfl hstep0
    have h02 : r409_base Q ≠ r409_third Q := r409_01ne h2Q _ _ 1 rfl hthird1
    have h03 : r409_base Q ≠ r409_fourth Q := r409_01ne h2Q _ _ 0 rfl hfourth0
    have h04 : r409_base Q ≠ r409_fifth Q := r409_01ne h2Q _ _ 2 rfl hfifth2
    have h05 : r409_base Q ≠ r409_sixth Q := r409_01ne h2Q _ _ 0 rfl hsixth0
    have h06 : r409_base Q ≠ r409_seventh Q := r409_01ne h2Q _ _ 1 rfl hseventh1
    have h07 : r409_base Q ≠ r409_eighth Q := r409_01ne h2Q _ _ 0 rfl heighth0
    have h12 : r409_step Q ≠ r409_third Q := r409_01ne h2Q _ _ 1 hstep1 hthird1
    have h13 : r409_step Q ≠ r409_fourth Q := r409_01ne h2Q _ _ 1 hstep1 hfourth1
    have h14 : r409_step Q ≠ r409_fifth Q := (r409_01ne h2Q _ _ 0 hfifth0 hstep0).symm
    have h15 : r409_step Q ≠ r409_sixth Q := r409_01ne h2Q _ _ 2 hstep2 hsixth2
    have h16 : r409_step Q ≠ r409_seventh Q := (r409_01ne h2Q _ _ 0 hseventh0 hstep0).symm
    have h17 : r409_step Q ≠ r409_eighth Q := r409_01ne h2Q _ _ 1 hstep1 heighth1
    have h23 : r409_third Q ≠ r409_fourth Q := r409_01ne h2Q _ _ 0 hthird0 hfourth0
    have h24 : r409_third Q ≠ r409_fifth Q := (r409_01ne h2Q _ _ 1 hfifth1 hthird1).symm
    have h25 : r409_third Q ≠ r409_sixth Q := (r409_01ne h2Q _ _ 1 hsixth1 hthird1).symm
    have h26 : r409_third Q ≠ r409_seventh Q := r409_01ne h2Q _ _ 2 hthird2 hseventh2
    have h27 : r409_third Q ≠ r409_eighth Q := r409_01ne h2Q _ _ 0 hthird0 heighth0
    have h34 : r409_fourth Q ≠ r409_fifth Q := (r409_01ne h2Q _ _ 0 hfifth0 hfourth0).symm
    have h35 : r409_fourth Q ≠ r409_sixth Q := (r409_01ne h2Q _ _ 1 hsixth1 hfourth1).symm
    have h36 : r409_fourth Q ≠ r409_seventh Q := (r409_01ne h2Q _ _ 0 hseventh0 hfourth0).symm
    have h37 : r409_fourth Q ≠ r409_eighth Q := r409_01ne h2Q _ _ 2 hfourth2 heighth2
    have h45 : r409_fifth Q ≠ r409_sixth Q := r409_01ne h2Q _ _ 0 hfifth0 hsixth0
    have h46 : r409_fifth Q ≠ r409_seventh Q := r409_01ne h2Q _ _ 1 hfifth1 hseventh1
    have h47 : r409_fifth Q ≠ r409_eighth Q := r409_01ne h2Q _ _ 0 hfifth0 heighth0
    have h56 : r409_sixth Q ≠ r409_seventh Q := (r409_01ne h2Q _ _ 0 hseventh0 hsixth0).symm
    have h57 : r409_sixth Q ≠ r409_eighth Q := r409_01ne h2Q _ _ 1 hsixth1 heighth1
    have h67 : r409_seventh Q ≠ r409_eighth Q := r409_01ne h2Q _ _ 0 hseventh0 heighth0
    rw [r409_diag_sum1 m h01 h12 h02 h23 h13 h03,
      r409_diag_sum2 m h45 h56 h46 h67 h57 h47 h04 h05 h06 h07,
      r409_diag_sum12 m h01 h02 h03 h04 h05 h06 h07 h12 h13 h14 h15
        h16 h17 h23 h24 h25 h26 h27 h34 h35 h36 h37 h45 h46 h47
        h56 h57 h67]
    have hsplit4_1 : ((Fintype.piFinset (r409_pointSet (Q := Q) m)).card : ℝ)
        = ((Q / P : ℕ) : ℝ)
          * (((r409_pointSet (Q := Q) m (r409_step Q)).card : ℕ) : ℝ)
          * (((r409_pointSet (Q := Q) m (r409_third Q)).card : ℕ) : ℝ)
          * (((r409_pointSet (Q := Q) m (r409_fourth Q)).card : ℕ) : ℝ)
          * r409_R''1 (Q := Q) m := by
      rw [r409_pi_prod m, Nat.cast_prod,
        r409_prod_split4 (r409_base Q) (r409_step Q) (r409_third Q)
          (r409_fourth Q) h01 h12 h02 h23 h13 h03
          (fun y => (((r409_pointSet (Q := Q) m y).card : ℕ) : ℝ)),
        r409_site_card_img m (r409_base Q) ⟨r409_base P, r409_baseE⟩]
      rfl
    have hsplit4_2 : ((Fintype.piFinset (r409_pointSet (Q := Q) m)).card : ℝ)
        = ((Q / P : ℕ) : ℝ)
          * (((r409_pointSet (Q := Q) m (r409_sixth Q)).card : ℕ) : ℝ)
          * (((r409_pointSet (Q := Q) m (r409_seventh Q)).card : ℕ) : ℝ)
          * (((r409_pointSet (Q := Q) m (r409_eighth Q)).card : ℕ) : ℝ)
          * r409_R''2 (Q := Q) m := by
      rw [r409_pi_prod m, Nat.cast_prod,
        r409_prod_split4 (r409_fifth Q) (r409_sixth Q) (r409_seventh Q)
          (r409_eighth Q) h45 h56 h46 h67 h57 h47
          (fun y => (((r409_pointSet (Q := Q) m y).card : ℕ) : ℝ)),
        r409_card_div_fifth m]
      rfl
    have hsplit8 : ((Fintype.piFinset (r409_pointSet (Q := Q) m)).card : ℝ)
        = ((Q / P : ℕ) : ℝ)
          * (((r409_pointSet (Q := Q) m (r409_step Q)).card : ℕ) : ℝ)
          * (((r409_pointSet (Q := Q) m (r409_third Q)).card : ℕ) : ℝ)
          * (((r409_pointSet (Q := Q) m (r409_fourth Q)).card : ℕ) : ℝ)
          * ((Q / P : ℕ) : ℝ)
          * (((r409_pointSet (Q := Q) m (r409_sixth Q)).card : ℕ) : ℝ)
          * (((r409_pointSet (Q := Q) m (r409_seventh Q)).card : ℕ) : ℝ)
          * (((r409_pointSet (Q := Q) m (r409_eighth Q)).card : ℕ) : ℝ)
          * r409_R''8 (Q := Q) m := by
      rw [r409_pi_prod m, Nat.cast_prod,
        r409_prod_split8 h01 h02 h03 h04 h05 h06 h07 h12 h13 h14 h15
          h16 h17 h23 h24 h25 h26 h27 h34 h35 h36 h37 h45 h46 h47
          h56 h57 h67
          (fun y => (((r409_pointSet (Q := Q) m y).card : ℕ) : ℝ)),
        r409_site_card_img m (r409_base Q) ⟨r409_base P, r409_baseE⟩,
        r409_card_div_fifth m]
      rfl
    have hI₁ : k * ((Q : ℕ) : ℝ) ^ 3
        * (((Q / P : ℕ) : ℝ) * r409_R''1 (Q := Q) m)
        = r408_fiberConst P Q * (k * ((P : ℕ) : ℝ) ^ 3) := by
      rw [← r409_pi_closedℝ m, hsplit4_1, ← r409_wlaw3_1 (Q := Q) m]
      ring
    have hI₂ : k * ((Q : ℕ) : ℝ) ^ 3
        * (((Q / P : ℕ) : ℝ) * r409_R''2 (Q := Q) m)
        = r408_fiberConst P Q * (k * ((P : ℕ) : ℝ) ^ 3) := by
      rw [← r409_pi_closedℝ m, hsplit4_2, ← r409_wlaw3_2 (Q := Q) m]
      ring
    have hI₁₂ : k * k * ((Q : ℕ) : ℝ) ^ 6
        * (((Q / P : ℕ) : ℝ) * ((Q / P : ℕ) : ℝ) * r409_R''8 (Q := Q) m)
        = r408_fiberConst P Q * (k * k * ((P : ℕ) : ℝ) ^ 6) := by
      rw [← r409_pi_closedℝ m, hsplit8, ← r409_wlaw6 (Q := Q) m]
      ring
    by_cases hA1 : m (r409_base P) = m (r409_step P)
      ∧ m (r409_step P) = m (r409_third P)
      ∧ m (r409_third P) = m (r409_fourth P)
    · by_cases hA2 : m (r409_fifth P) = m (r409_sixth P)
        ∧ m (r409_sixth P) = m (r409_seventh P)
        ∧ m (r409_seventh P) = m (r409_eighth P)
      · simp only [r409_agree1, r409_agree2, hA1, hA2, and_self, ite_true]
        rw [r409_pi_closedℝ m, hI₁, hI₂, hI₁₂]
        ring
      · simp only [r409_agree1, r409_agree2, hA1, hA2, and_self, and_false, ite_true, ite_false]
        rw [r409_pi_closedℝ m, hI₁]
        ring
    · by_cases hA2 : m (r409_fifth P) = m (r409_sixth P)
        ∧ m (r409_sixth P) = m (r409_seventh P)
        ∧ m (r409_seventh P) = m (r409_eighth P)
      · simp only [r409_agree1, r409_agree2, hA1, hA2, and_self, false_and, ite_true, ite_false]
        rw [r409_pi_closedℝ m, hI₂]
        ring
      · simp only [r409_agree1, r409_agree2, hA1, hA2, and_self, ite_false]
        rw [r409_pi_closedℝ m]
        ring

theorem r409_fiberRider_sum (β k : ℝ) (hβ : β ≠ 0) (hk : 0 ≤ k) :
    r402_FiberRider (r409_sumV β k) β := by
  intro P Q _ _ _
  exact ⟨r408_fiberConst P Q, fun m => r409_fiber_sum β k hβ hk m⟩

/-! ### 9. The engine, one line per stone (R404 read through the two-plaquette action) -/

theorem r409_sigmaRider_sum (β k : ℝ) (hβ : β ≠ 0) (hk : 0 ≤ k) :
    r402_SigmaRider (r409_sumV β k) β :=
  r404_sigmaRider_gibbs (r409_sumV β k) β (r409_fiberRider_sum β k hβ hk)

theorem r409_pmf_fiber_sum (β k : ℝ) (hβ : β ≠ 0) (hk : 0 ≤ k)
    {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P)) :
    (r393_pmf (r409_sumV β k) β P) m
      = ∑ z ∈ Finset.univ.filter
          (fun z => r394_cfgProj (L := P) (L' := Q) z = m),
        (r393_pmf (r409_sumV β k) β Q) z :=
  r404_pmf_fiber_sum (r409_sumV β k) β (r409_fiberRider_sum β k hβ hk) m

theorem r409_mu_box_eq (β k : ℝ) (hβ : β ≠ 0) (hk : 0 ≤ k) {M : ℕ} [NeZero M]
    (s : Finset ((Fin 4 → ZMod M) → ZMod M)) :
    r402_mu (r409_sumV β k) β (r401_box M s)
      = r400_cylMass (r409_sumV β k) β s :=
  r404_mu_box_eq (r409_sumV β k) β (r409_fiberRider_sum β k hβ hk) s

theorem r409_mu_cyl_eq (β k : ℝ) (hβ : β ≠ 0) (hk : 0 ≤ k) {L : ℕ} [NeZero L]
    (g : ((Fin 4 → ZMod L) → ZMod L)) :
    r402_mu (r409_sumV β k) β (r398_cyl g)
      = r398_cylMass (r409_sumV β k) β g :=
  r404_mu_cyl_eq (r409_sumV β k) β (r409_fiberRider_sum β k hβ hk) g

theorem r409_mu_univ (β k : ℝ) (hβ : β ≠ 0) (hk : 0 ≤ k) :
    r402_mu (r409_sumV β k) β (Set.univ : Set r397_Thread) = 1 :=
  r404_mu_univ (r409_sumV β k) β (r409_fiberRider_sum β k hβ hk)

theorem r409_mu_unique (β k : ℝ) (hβ : β ≠ 0) (hk : 0 ≤ k)
    (ν : @Measure r397_Thread r402_sigmaPos)
    (hν : ∀ (M : ℕ) [NeZero M]
      (s : Finset ((Fin 4 → ZMod M) → ZMod M)),
      ν (r401_box M s) = r400_cylMass (r409_sumV β k) β s) :
    ∀ A, @MeasurableSet r397_Thread r402_sigmaPos A →
      ν A = r402_mu (r409_sumV β k) β A :=
  r404_mu_unique (r409_sumV β k) β (r409_fiberRider_sum β k hβ hk) ν hν

/-! ### 10. Non-uniformity witnessed, uniformity re-derived -/

theorem r409_nonuniform (β k : ℝ) (hβ : β ≠ 0) (hk : 0 < k) :
    r409_sumV β k 2 (fun _ => (0 : ZMod 2)) ≠ r396_uniformV 2 (fun _ => 0) := by
  have hAg1 : r409_agree1 (fun _ => (0 : ZMod 2)) = 1 := by simp [r409_agree1]
  have hAg2 : r409_agree2 (fun _ => (0 : ZMod 2)) = 1 := by simp [r409_agree2]
  have h8 : (0 : ℝ) < ((2 : ℕ) : ℝ) ^ 3 := by norm_num
  have hln : 0 < Real.log (1 + k * ((2 : ℕ) : ℝ) ^ 3) :=
    Real.log_pos (by
      have hk2 : 0 < k * ((2 : ℕ) : ℝ) ^ 3 := mul_pos hk h8
      linarith)
  simp only [r396_uniformV, r409_sumV, hAg1, hAg2, mul_one]
  have hz : -(1 / β) * Real.log (1 + k * ((2 : ℕ) : ℝ) ^ 3)
      - (1 / β) * Real.log (1 + k * ((2 : ℕ) : ℝ) ^ 3)
      = -(2 / β) * Real.log (1 + k * ((2 : ℕ) : ℝ) ^ 3) := by ring
  rw [hz]
  exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero two_ne_zero hβ)) (ne_of_gt hln)

theorem r409_uniform_of_zero (β : ℝ) (M : ℕ)
    (g : ((Fin 4 → ZMod M) → ZMod M)) :
    r409_sumV β 0 M g = r396_uniformV M g := by
  simp [r409_sumV, r396_uniformV, Real.log_one]

theorem r409_fiberRider_uniform_rederived (β : ℝ) (hβ : β ≠ 0) :
    r402_FiberRider r396_uniformV β := by
  have heq : r409_sumV β 0 = r396_uniformV := by
    funext M g
    exact r409_uniform_of_zero β M g
  rw [← heq]
  exact r409_fiberRider_sum β 0 hβ (le_refl 0)

end GaugeCylinderSum
end
