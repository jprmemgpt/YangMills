/-
  R408 — THE PLAQUETTE STONE
  (THE SEVENTY-SEVENTH INFINITE-VOLUME STONE; 223RD MODULE.)

  1. THE FAMILY & WEIGHT LAW (§1): `r408_plaqV`, `r408_boltzmann`.
  2. THE LIFT MACHINERY (§2): `r408_liftSet`, `r408_lift_card`,
     `r408_baseE`, `r408_stepE`, `r408_thirdE`, `r408_fourthE`,
     `r408_w_img_pos_step`, `r408_w_img_pos_third`, `r408_w_img_pos_fourth`.
  3. THE FIBRE AS A PI-FINSET (§3): `r408_pointSet`, `r408_fiber_eq_pi`.
  4. THE FOUR-SITE MACHINERY & RIDER (§4): `r408_fiberConst`,
     `r408_wlaw3`, `r408_diag_sum`, `r408_fiber_sum`, `r408_fiberRider_plaq`.
  5. THE UNCONDITIONAL EXTENSION (§5): `r408_sigmaRider_plaq`,
     `r408_pmf_fiber_sum`, `r408_mu_box_eq`, `r408_mu_cyl_eq`,
     `r408_mu_univ`, `r408_mu_unique`.
  6. NON-UNIFORMITY & UNIFORM RE-DERIVATION (§6): `r408_nonuniform`,
     `r408_uniform_of_zero`, `r408_fiberRider_uniform_rederived`.

  Baseline: e047d75 (R407 GaugeCylinderTriangle green, 222/222, 0 warnings,
  12/12 notary clean). Target: 223/223.
-/

import YangMills.DualBook.GaugeCylinderTriangle
import Mathlib

noncomputable section
open scoped Classical ENNReal
namespace GaugeCylinderPlaquette
open MeasureTheory GaugeThread CylinderZMod CylinderFraction GaugeCylinderMeasure
  GaugeCylinderMarginal GaugeCylinderFiber GaugeCylinderPremeasure
  GaugeCylinderAlgebra GaugeCylinderOuter GaugeCylinderCaratheodory
  GaugeCylinderGibbs

/-! ### 1. The family and the exactly-solvable weight law -/

private def r408_base (M : ℕ) : Fin 4 → ZMod M := fun _ => 0

private def r408_step (M : ℕ) : Fin 4 → ZMod M := fun i => if i = 0 then 1 else 0

private def r408_third (M : ℕ) : Fin 4 → ZMod M := fun i => if i = 1 then 1 else 0

private def r408_fourth (M : ℕ) : Fin 4 → ZMod M :=
  fun i => if i = 0 then 1 else if i = 1 then 1 else 0

private def r408_agree {M : ℕ} (g : ((Fin 4 → ZMod M) → ZMod M)) : ℝ :=
  if g (r408_base M) = g (r408_step M) ∧ g (r408_step M) = g (r408_third M)
      ∧ g (r408_third M) = g (r408_fourth M) then 1 else 0

def r408_plaqV (β k : ℝ) (M : ℕ) (g : ((Fin 4 → ZMod M) → ZMod M)) : ℝ :=
  -(1 / β) * Real.log (1 + k * ((M : ℕ) : ℝ) ^ 3) * r408_agree g

theorem r408_boltzmann (β k : ℝ) (hβ : β ≠ 0) (hk : 0 ≤ k) {M : ℕ} [NeZero M]
    (g : ((Fin 4 → ZMod M) → ZMod M)) :
    Real.exp (-(β * r408_plaqV β k M g)) = 1 + k * ((M : ℕ) : ℝ) ^ 3 * r408_agree g := by
  have hw : 0 < 1 + k * ((M : ℕ) : ℝ) ^ 3 := by
    have hM3 : 0 ≤ ((M : ℕ) : ℝ) ^ 3 := by positivity
    have hkm : 0 ≤ k * ((M : ℕ) : ℝ) ^ 3 := mul_nonneg hk hM3
    linarith
  have hbb : β * (1 / β) = 1 := mul_div_cancel₀ 1 hβ
  have hex : -(β * r408_plaqV β k M g)
      = Real.log (1 + k * ((M : ℕ) : ℝ) ^ 3) * r408_agree g := by
    simp only [r408_plaqV]
    calc -(β * (-(1 / β) * Real.log (1 + k * ((M : ℕ) : ℝ) ^ 3) * r408_agree g))
        = (β * (1 / β)) * (Real.log (1 + k * ((M : ℕ) : ℝ) ^ 3) * r408_agree g) := by ring
      _ = Real.log (1 + k * ((M : ℕ) : ℝ) ^ 3) * r408_agree g := by rw [hbb, one_mul]
  rw [hex]
  by_cases hA : g (r408_base M) = g (r408_step M) ∧ g (r408_step M) = g (r408_third M)
      ∧ g (r408_third M) = g (r408_fourth M)
  · simp [r408_agree, hA, Real.exp_log hw]
  · simp [r408_agree, hA]

/-! ### 2. The lift machinery (the one-point cards, the site embeddings) -/

private def r408_liftSet {P Q : ℕ} [NeZero P] [NeZero Q] (a : ZMod P) :
    Finset (ZMod Q) :=
  Finset.univ.filter (fun v : ZMod Q => ZMod.cast v = a)

private theorem r408_lift_card {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (a : ZMod P) : (r408_liftSet (P := P) (Q := Q) a).card = Q / P := by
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

private theorem r408_baseE {P Q : ℕ} [NeZero P] [NeZero Q] :
    zmodE (L := P) (L' := Q) (r408_base P) = r408_base Q := by
  funext i
  simp only [zmodE, r408_base, ZMod.val_zero, Nat.cast_zero]

private theorem r408_base_step_one : r408_base 1 = r408_step 1 := by
  funext i
  exact Subsingleton.elim _ _

private theorem r408_base_third_one : r408_base 1 = r408_third 1 := by
  funext i
  exact Subsingleton.elim _ _

private theorem r408_base_fourth_one : r408_base 1 = r408_fourth 1 := by
  funext i
  exact Subsingleton.elim _ _

private theorem r408_step_third_one : r408_step 1 = r408_third 1 := by
  funext i
  exact Subsingleton.elim _ _

private theorem r408_third_fourth_one : r408_third 1 = r408_fourth 1 := by
  funext i
  exact Subsingleton.elim _ _

private theorem r408_stepE {P Q : ℕ} [NeZero P] [NeZero Q] (h2P : 2 ≤ P) :
    zmodE (L := P) (L' := Q) (r408_step P) = r408_step Q := by
  funext i
  by_cases h0 : i = 0
  · have : Fact (1 < P) := ⟨by omega⟩
    have h1 : ((1 : ZMod P).val : ℕ) = 1 := ZMod.val_one P
    simp [zmodE, r408_step, h0, h1]
  · simp [zmodE, r408_step, h0]

private theorem r408_thirdE {P Q : ℕ} [NeZero P] [NeZero Q] (h2P : 2 ≤ P) :
    zmodE (L := P) (L' := Q) (r408_third P) = r408_third Q := by
  funext i
  by_cases h1 : i = 1
  · have : Fact (1 < P) := ⟨by omega⟩
    have hv : ((1 : ZMod P).val : ℕ) = 1 := ZMod.val_one P
    simp [zmodE, r408_third, h1, hv]
  · simp [zmodE, r408_third, h1]

private theorem r408_fourthE {P Q : ℕ} [NeZero P] [NeZero Q] (h2P : 2 ≤ P) :
    zmodE (L := P) (L' := Q) (r408_fourth P) = r408_fourth Q := by
  funext i
  by_cases h0 : i = 0
  · have : Fact (1 < P) := ⟨by omega⟩
    have hv : ((1 : ZMod P).val : ℕ) = 1 := ZMod.val_one P
    simp [zmodE, r408_fourth, h0, hv]
  · by_cases h1 : i = 1
    · have : Fact (1 < P) := ⟨by omega⟩
      have hv : ((1 : ZMod P).val : ℕ) = 1 := ZMod.val_one P
      simp [zmodE, r408_fourth, h1, hv]
    · simp [zmodE, r408_fourth, h0, h1]

private theorem r408_w_img_pos_step {P Q : ℕ} [NeZero P] [NeZero Q]
    (hwz : r408_base Q ≠ r408_step Q)
    (h : ∃ x : Fin 4 → ZMod P, zmodE (L := P) (L' := Q) x = r408_step Q) :
    2 ≤ P := by
  by_contra hc
  have hP1 : P = 1 := by
    have h0 : P ≠ 0 := NeZero.ne P
    omega
  obtain ⟨x, hx⟩ := h
  have hc0 : ((x 0).val : ZMod Q) = (1 : ZMod Q) := by
    have h0 := congrFun hx 0
    simp only [zmodE, r408_step] at h0
    simpa using h0
  have hvx : ((x 0).val : ℕ) = 0 := by
    have hlt := ZMod.val_lt (x 0)
    omega
  rw [hvx, Nat.cast_zero] at hc0
  have hQ1 : Q = 1 := by
    by_contra hQne
    have h0 : Q ≠ 0 := NeZero.ne Q
    have : Fact (1 < Q) := ⟨by omega⟩
    have hval := congrArg (ZMod.val : ZMod Q → ℕ) hc0
    rw [ZMod.val_zero, ZMod.val_one] at hval
    omega
  apply hwz
  rw [hQ1]
  exact r408_base_step_one

private theorem r408_w_img_pos_third {P Q : ℕ} [NeZero P] [NeZero Q]
    (hwz : r408_base Q ≠ r408_third Q)
    (h : ∃ x : Fin 4 → ZMod P, zmodE (L := P) (L' := Q) x = r408_third Q) :
    2 ≤ P := by
  by_contra hc
  have hP1 : P = 1 := by
    have h0 : P ≠ 0 := NeZero.ne P
    omega
  obtain ⟨x, hx⟩ := h
  have hc0 : ((x 1).val : ZMod Q) = (1 : ZMod Q) := by
    have h0 := congrFun hx 1
    simp only [zmodE, r408_third] at h0
    simpa using h0
  have hvx : ((x 1).val : ℕ) = 0 := by
    have hlt := ZMod.val_lt (x 1)
    omega
  rw [hvx, Nat.cast_zero] at hc0
  have hQ1 : Q = 1 := by
    by_contra hQne
    have h0 : Q ≠ 0 := NeZero.ne Q
    have : Fact (1 < Q) := ⟨by omega⟩
    have hval := congrArg (ZMod.val : ZMod Q → ℕ) hc0
    rw [ZMod.val_zero, ZMod.val_one] at hval
    omega
  apply hwz
  rw [hQ1]
  exact r408_base_third_one

private theorem r408_w_img_pos_fourth {P Q : ℕ} [NeZero P] [NeZero Q]
    (hwz : r408_base Q ≠ r408_fourth Q)
    (h : ∃ x : Fin 4 → ZMod P, zmodE (L := P) (L' := Q) x = r408_fourth Q) :
    2 ≤ P := by
  by_contra hc
  have hP1 : P = 1 := by
    have h0 : P ≠ 0 := NeZero.ne P
    omega
  obtain ⟨x, hx⟩ := h
  have hc0 : ((x 0).val : ZMod Q) = (1 : ZMod Q) := by
    have h0 := congrFun hx 0
    simp only [zmodE, r408_fourth] at h0
    simpa using h0
  have hvx : ((x 0).val : ℕ) = 0 := by
    have hlt := ZMod.val_lt (x 0)
    omega
  rw [hvx, Nat.cast_zero] at hc0
  have hQ1 : Q = 1 := by
    by_contra hQne
    have h0 : Q ≠ 0 := NeZero.ne Q
    have : Fact (1 < Q) := ⟨by omega⟩
    have hval := congrArg (ZMod.val : ZMod Q → ℕ) hc0
    rw [ZMod.val_zero, ZMod.val_one] at hval
    omega
  apply hwz
  rw [hQ1]
  exact r408_base_fourth_one

/-! ### 3. The fibre as a pi-finset -/

private def r408_pointSet {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P)) (y : Fin 4 → ZMod Q) :
    Finset (ZMod Q) :=
  if h : ∃ x : Fin 4 → ZMod P, zmodE x = y then
    Finset.univ.filter (fun v : ZMod Q => ZMod.cast v = m (Classical.choose h))
  else Finset.univ

private theorem r408_fiber_eq_pi {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P)) :
    (Finset.univ.filter
        (fun k : ((Fin 4 → ZMod Q) → ZMod Q) =>
          r394_cfgProj (L := P) (L' := Q) k = m))
      = Fintype.piFinset (r408_pointSet (Q := Q) m) := by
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
      simp only [r408_pointSet, hx, dite_true]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcast⟩
    · simp only [r408_pointSet, hx, dite_false]
      exact Finset.mem_univ _
  · intro hk
    funext x
    have hx : ∃ x' : Fin 4 → ZMod P,
        zmodE (L := P) (L' := Q) x' = zmodE (L := P) (L' := Q) x := ⟨x, rfl⟩
    have hmem := hk (zmodE x)
    simp only [r408_pointSet, hx, dite_true] at hmem
    have hcast : ZMod.cast (k (zmodE x)) = m (Classical.choose hx) :=
      (Finset.mem_filter.mp hmem).2
    have hxe : Classical.choose hx = x :=
      r334_zmod_e_injective (Classical.choose_spec hx)
    rw [hxe] at hcast
    exact hcast

/-! ### 4. The four-site machinery: cards, the diagonal count, the rider -/

private theorem r408_site_card_img {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P)) (y : Fin 4 → ZMod Q)
    (hy : ∃ x : Fin 4 → ZMod P, zmodE (L := P) (L' := Q) x = y) :
    (r408_pointSet m y).card = Q / P := by
  simp only [r408_pointSet, hy, dite_true]
  exact r408_lift_card (P := P) (Q := Q) (m (Classical.choose hy))

private theorem r408_site_card_free {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P)) (y : Fin 4 → ZMod Q)
    (hy : ¬∃ x : Fin 4 → ZMod P, zmodE (L := P) (L' := Q) x = y) :
    (r408_pointSet m y).card = Q := by
  simp only [r408_pointSet, hy, dite_false]
  rw [Finset.card_univ, ZMod.card]

private theorem r408_pi_prod {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P)) :
    (Fintype.piFinset (r408_pointSet (Q := Q) m)).card
      = ∏ y : Fin 4 → ZMod Q, (r408_pointSet m y).card := by
  have h := Finset.prod_univ_sum (t := r408_pointSet (Q := Q) m)
    (f := fun (_y : Fin 4 → ZMod Q) (_u : ZMod Q) => (1 : ℕ))
  rw [Finset.prod_congr rfl (fun y _ => by
    rw [Finset.sum_const, Nat.nsmul_eq_mul, mul_one])] at h
  rw [Finset.sum_congr rfl (fun _ _ => by
    rw [Finset.prod_const, one_pow])] at h
  rw [Finset.sum_const, Nat.nsmul_eq_mul, mul_one] at h
  exact h.symm

def r408_fiberConst (P Q : ℕ) : ℝ :=
  ((Q / P : ℕ) : ℝ) ^ (P ^ 4) * ((Q : ℕ) : ℝ) ^ (Q ^ 4 - P ^ 4)

private theorem r408_castDiv {P Q : ℕ} [NeZero P] [Fact (P ∣ Q)] :
    ((Q / P : ℕ) : ℝ) = ((Q : ℕ) : ℝ) / ((P : ℕ) : ℝ) := by
  rw [eq_div_iff (Nat.cast_ne_zero.mpr (NeZero.ne P))]
  have h : (Q / P) * P = Q := by
    rw [Nat.mul_comm]
    exact Nat.mul_div_cancel' Fact.out
  exact_mod_cast h

private theorem r408_pi_closedℝ {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P)) :
    ((Fintype.piFinset (r408_pointSet (Q := Q) m)).card : ℝ)
      = r408_fiberConst P Q := by
  rw [r408_pi_prod m, Nat.cast_prod]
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
  have h1 : ∏ y ∈ img, ((r408_pointSet m y).card : ℝ)
      = ((Q / P : ℕ) : ℝ) ^ (P ^ 4) := by
    rw [himg, Finset.prod_image (fun x _ y _ hxy => r334_zmod_e_injective hxy)]
    rw [Finset.prod_congr rfl (fun x _ => by
      rw [r408_site_card_img m (zmodE (L := P) (L' := Q) x) ⟨x, rfl⟩])]
    rw [Finset.prod_const, Finset.card_univ, r335_torus_card]
  have h2 : ∏ y ∈ Finset.univ \ img, ((r408_pointSet m y).card : ℝ)
      = ((Q : ℕ) : ℝ) ^ (Q ^ 4 - P ^ 4) := by
    rw [Finset.prod_congr rfl (fun y hy => by
      have hy' : y ∉ img := (Finset.mem_sdiff.mp hy).2
      have hnex : ¬∃ x : Fin 4 → ZMod P, zmodE (L := P) (L' := Q) x = y := by
        rintro ⟨x, hx⟩
        exact hy' (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, hx⟩)
      rw [r408_site_card_free m y hnex])]
    rw [Finset.prod_const, hsdcard]
  rw [← hun, Finset.prod_union hdisj, h1, h2, r408_fiberConst]

private theorem r408_prod_split4 {Q : ℕ} [NeZero Q]
    (h1 : r408_base Q ≠ r408_step Q) (h2 : r408_step Q ≠ r408_third Q)
    (h3 : r408_base Q ≠ r408_third Q)
    (h4 : r408_third Q ≠ r408_fourth Q) (h5 : r408_step Q ≠ r408_fourth Q)
    (h6 : r408_base Q ≠ r408_fourth Q)
    (f : (Fin 4 → ZMod Q) → ℝ) :
    (Finset.univ : Finset (Fin 4 → ZMod Q)).prod f
      = f (r408_base Q) * f (r408_step Q) * f (r408_third Q) * f (r408_fourth Q)
        * ∏ y ∈ (((Finset.univ.erase (r408_base Q)).erase (r408_step Q)).erase
            (r408_third Q)).erase (r408_fourth Q), f y := by
  have hU : (Finset.univ : Finset (Fin 4 → ZMod Q))
      = insert (r408_base Q)
          (insert (r408_step Q)
            (insert (r408_third Q)
              (insert (r408_fourth Q)
                ((((Finset.univ.erase (r408_base Q)).erase (r408_step Q)).erase
                  (r408_third Q)).erase (r408_fourth Q))))) := by
    ext y
    by_cases hb : y = r408_base Q
    · simp [hb]
    · by_cases hs : y = r408_step Q
      · simp [hs]
      · by_cases ht : y = r408_third Q
        · simp [ht]
        · by_cases hf : y = r408_fourth Q
          · simp [hf]
          · simp [hb, hs, ht, hf]
  have hz1 : r408_base Q ∉ insert (r408_step Q)
      (insert (r408_third Q)
        (insert (r408_fourth Q)
          ((((Finset.univ.erase (r408_base Q)).erase (r408_step Q)).erase
            (r408_third Q)).erase (r408_fourth Q)))) := by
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
  have hz2 : r408_step Q ∉ insert (r408_third Q)
      (insert (r408_fourth Q)
        ((((Finset.univ.erase (r408_base Q)).erase (r408_step Q)).erase
          (r408_third Q)).erase (r408_fourth Q))) := by
    intro hc
    rcases Finset.mem_insert.mp hc with hc' | hc'
    · exact h2 hc'
    · rcases Finset.mem_insert.mp hc' with hc'' | hc''
      · exact h5 hc''
      · exact absurd rfl (Finset.mem_erase.mp
          (Finset.mem_erase.mp (Finset.mem_erase.mp hc'').2).2).1
  have hz3 : r408_third Q ∉ insert (r408_fourth Q)
      ((((Finset.univ.erase (r408_base Q)).erase (r408_step Q)).erase
        (r408_third Q)).erase (r408_fourth Q)) := by
    intro hc
    rcases Finset.mem_insert.mp hc with hc' | hc'
    · exact h4 hc'
    · exact absurd rfl (Finset.mem_erase.mp (Finset.mem_erase.mp hc').2).1
  have hz4 : r408_fourth Q ∉ (((Finset.univ.erase (r408_base Q)).erase
      (r408_step Q)).erase (r408_third Q)).erase (r408_fourth Q) :=
    fun hc => absurd rfl (Finset.mem_erase.mp hc).1
  nth_rw 1 [hU]
  rw [Finset.prod_insert hz1, Finset.prod_insert hz2, Finset.prod_insert hz3,
    Finset.prod_insert hz4]
  ring

private def r408_R'' {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P)) : ℝ :=
  ∏ y ∈ (((Finset.univ.erase (r408_base Q)).erase (r408_step Q)).erase
      (r408_third Q)).erase (r408_fourth Q),
    (((r408_pointSet m y).card : ℕ) : ℝ)

private theorem r408_wlaw_step {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P)) :
    (((r408_pointSet (Q := Q) m (r408_step Q)).card : ℕ) : ℝ) * ((P : ℕ) : ℝ)
      = ((Q : ℕ) : ℝ) := by
  by_cases hw : ∃ x : Fin 4 → ZMod P, zmodE (L := P) (L' := Q) x = r408_step Q
  · rw [r408_site_card_img m (r408_step Q) hw, r408_castDiv,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne P))]
  · rw [r408_site_card_free m (r408_step Q) hw]
    have hP1 : P = 1 := by
      by_contra hc
      exact hw ⟨r408_step P, r408_stepE (by
        have h0 : P ≠ 0 := NeZero.ne P
        omega)⟩
    rw [hP1, Nat.cast_one, mul_one]

private theorem r408_wlaw_third {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P)) :
    (((r408_pointSet (Q := Q) m (r408_third Q)).card : ℕ) : ℝ) * ((P : ℕ) : ℝ)
      = ((Q : ℕ) : ℝ) := by
  by_cases hw : ∃ x : Fin 4 → ZMod P, zmodE (L := P) (L' := Q) x = r408_third Q
  · rw [r408_site_card_img m (r408_third Q) hw, r408_castDiv,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne P))]
  · rw [r408_site_card_free m (r408_third Q) hw]
    have hP1 : P = 1 := by
      by_contra hc
      exact hw ⟨r408_third P, r408_thirdE (by
        have h0 : P ≠ 0 := NeZero.ne P
        omega)⟩
    rw [hP1, Nat.cast_one, mul_one]

private theorem r408_wlaw_fourth {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P)) :
    (((r408_pointSet (Q := Q) m (r408_fourth Q)).card : ℕ) : ℝ) * ((P : ℕ) : ℝ)
      = ((Q : ℕ) : ℝ) := by
  by_cases hw : ∃ x : Fin 4 → ZMod P, zmodE (L := P) (L' := Q) x = r408_fourth Q
  · rw [r408_site_card_img m (r408_fourth Q) hw, r408_castDiv,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne P))]
  · rw [r408_site_card_free m (r408_fourth Q) hw]
    have hP1 : P = 1 := by
      by_contra hc
      exact hw ⟨r408_fourth P, r408_fourthE (by
        have h0 : P ≠ 0 := NeZero.ne P
        omega)⟩
    rw [hP1, Nat.cast_one, mul_one]

private theorem r408_wlaw3 {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P)) :
    (((r408_pointSet (Q := Q) m (r408_step Q)).card : ℕ) : ℝ)
      * (((r408_pointSet (Q := Q) m (r408_third Q)).card : ℕ) : ℝ)
      * (((r408_pointSet (Q := Q) m (r408_fourth Q)).card : ℕ) : ℝ)
      * ((P : ℕ) : ℝ) ^ 3
      = ((Q : ℕ) : ℝ) ^ 3 := by
  have h1 := r408_wlaw_step (Q := Q) m
  have h2 := r408_wlaw_third (Q := Q) m
  have h3 := r408_wlaw_fourth (Q := Q) m
  calc (((r408_pointSet (Q := Q) m (r408_step Q)).card : ℕ) : ℝ)
        * (((r408_pointSet (Q := Q) m (r408_third Q)).card : ℕ) : ℝ)
        * (((r408_pointSet (Q := Q) m (r408_fourth Q)).card : ℕ) : ℝ)
        * ((P : ℕ) : ℝ) ^ 3
      = (((r408_pointSet (Q := Q) m (r408_step Q)).card : ℕ) : ℝ)
          * ((P : ℕ) : ℝ)
          * ((((r408_pointSet (Q := Q) m (r408_third Q)).card : ℕ) : ℝ)
          * ((P : ℕ) : ℝ))
          * ((((r408_pointSet (Q := Q) m (r408_fourth Q)).card : ℕ) : ℝ)
          * ((P : ℕ) : ℝ)) := by ring
    _ = ((Q : ℕ) : ℝ) * ((Q : ℕ) : ℝ) * ((Q : ℕ) : ℝ) := by rw [h1, h2, h3]
    _ = ((Q : ℕ) : ℝ) ^ 3 := by ring

/-! ### 5. The diagonal site function and the v-restructure -/

private theorem r408_vt {Q : ℕ} [NeZero Q]
    (j : ((Fin 4 → ZMod Q) → ZMod Q)) :
    r408_agree j
      = ∑ v : ZMod Q,
          (if j (r408_base Q) = v then (1 : ℝ) else 0)
          * (if j (r408_step Q) = v then (1 : ℝ) else 0)
          * (if j (r408_third Q) = v then (1 : ℝ) else 0)
          * (if j (r408_fourth Q) = v then (1 : ℝ) else 0) := by
  by_cases h : j (r408_base Q) = j (r408_step Q)
        ∧ j (r408_step Q) = j (r408_third Q)
        ∧ j (r408_third Q) = j (r408_fourth Q)
  · simp only [r408_agree, h, and_self, ite_true]
    rw [Finset.sum_eq_single (j (r408_fourth Q))]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · simp only [r408_agree, h, ite_false]
    symm
    apply Finset.sum_eq_zero
    intro v _
    by_cases h1 : j (r408_base Q) = v
    · by_cases h2 : j (r408_step Q) = v
      · by_cases h3 : j (r408_third Q) = v
        · by_cases h4 : j (r408_fourth Q) = v
          · exact absurd ⟨h1.trans h2.symm, h2.trans h3.symm, h3.trans h4.symm⟩ h
          · simp [h1, h2, h3, h4]
        · simp [h1, h2, h3]
      · simp [h1, h2]
    · simp [h1]

private def r408_diagF {Q : ℕ} (v : ZMod Q) (y : Fin 4 → ZMod Q) (u : ZMod Q) :
    ℝ :=
  if y = r408_base Q then (if u = v then (1 : ℝ) else 0)
  else if y = r408_step Q then (if u = v then (1 : ℝ) else 0)
  else if y = r408_third Q then (if u = v then (1 : ℝ) else 0)
  else if y = r408_fourth Q then (if u = v then (1 : ℝ) else 0)
  else 1

private theorem r408_diagF_z {Q : ℕ} (v u : ZMod Q) :
    r408_diagF v (r408_base Q) u = (if u = v then (1 : ℝ) else 0) := by
  simp [r408_diagF]

private theorem r408_diagF_w {Q : ℕ} (v u : ZMod Q)
    (hwz1 : r408_base Q ≠ r408_step Q) :
    r408_diagF v (r408_step Q) u = (if u = v then (1 : ℝ) else 0) := by
  simp [r408_diagF, Ne.symm hwz1]

private theorem r408_diagF_t {Q : ℕ} (v u : ZMod Q)
    (hwz2 : r408_step Q ≠ r408_third Q) (hwz3 : r408_base Q ≠ r408_third Q) :
    r408_diagF v (r408_third Q) u = (if u = v then (1 : ℝ) else 0) := by
  simp [r408_diagF, Ne.symm hwz2, Ne.symm hwz3]

private theorem r408_diagF_f {Q : ℕ} (v u : ZMod Q)
    (hwz4 : r408_third Q ≠ r408_fourth Q) (hwz5 : r408_step Q ≠ r408_fourth Q)
    (hwz6 : r408_base Q ≠ r408_fourth Q) :
    r408_diagF v (r408_fourth Q) u = (if u = v then (1 : ℝ) else 0) := by
  simp [r408_diagF, Ne.symm hwz4, Ne.symm hwz5, Ne.symm hwz6]

private theorem r408_diagF_rest {Q : ℕ} (v : ZMod Q) (y : Fin 4 → ZMod Q)
    (u : ZMod Q) (h1 : y ≠ r408_base Q) (h2 : y ≠ r408_step Q)
    (h3 : y ≠ r408_third Q) (h4 : y ≠ r408_fourth Q) :
    r408_diagF v y u = 1 := by
  simp [r408_diagF, h1, h2, h3, h4]

private theorem r408_z_mem {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P)) (v : ZMod Q) :
    v ∈ r408_pointSet (Q := Q) m (r408_base Q) ↔ ZMod.cast v = m (r408_base P) := by
  have hx : ∃ x : Fin 4 → ZMod P, zmodE (L := P) (L' := Q) x = r408_base Q :=
    ⟨r408_base P, r408_baseE⟩
  have hch : Classical.choose hx = r408_base P :=
    r334_zmod_e_injective ((Classical.choose_spec hx).trans r408_baseE.symm)
  simp only [r408_pointSet, hx, dite_true, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hch]

private theorem r408_vt_mem_step {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P))
    (hAg : m (r408_base P) = m (r408_step P))
    (hwz1 : r408_base Q ≠ r408_step Q) (v : ZMod Q)
    (hv : v ∈ r408_pointSet (Q := Q) m (r408_base Q)) :
    v ∈ r408_pointSet (Q := Q) m (r408_step Q) := by
  by_cases hw : ∃ x : Fin 4 → ZMod P, zmodE (L := P) (L' := Q) x = r408_step Q
  · have h2P : 2 ≤ P := r408_w_img_pos_step hwz1 hw
    have hch : Classical.choose hw = r408_step P :=
      r334_zmod_e_injective
        ((Classical.choose_spec hw).trans (r408_stepE h2P).symm)
    simp only [r408_pointSet, hw, dite_true, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hch, (r408_z_mem m v).mp hv, hAg]
  · simp only [r408_pointSet, hw, dite_false]
    exact Finset.mem_univ v

private theorem r408_vt_mem_third {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P))
    (hAg : m (r408_base P) = m (r408_third P))
    (hwz3 : r408_base Q ≠ r408_third Q) (v : ZMod Q)
    (hv : v ∈ r408_pointSet (Q := Q) m (r408_base Q)) :
    v ∈ r408_pointSet (Q := Q) m (r408_third Q) := by
  by_cases hw : ∃ x : Fin 4 → ZMod P, zmodE (L := P) (L' := Q) x = r408_third Q
  · have h2P : 2 ≤ P := r408_w_img_pos_third hwz3 hw
    have hch : Classical.choose hw = r408_third P :=
      r334_zmod_e_injective
        ((Classical.choose_spec hw).trans (r408_thirdE h2P).symm)
    simp only [r408_pointSet, hw, dite_true, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hch, (r408_z_mem m v).mp hv, hAg]
  · simp only [r408_pointSet, hw, dite_false]
    exact Finset.mem_univ v

private theorem r408_vt_mem_fourth {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P))
    (hAg : m (r408_base P) = m (r408_fourth P))
    (hwz6 : r408_base Q ≠ r408_fourth Q) (v : ZMod Q)
    (hv : v ∈ r408_pointSet (Q := Q) m (r408_base Q)) :
    v ∈ r408_pointSet (Q := Q) m (r408_fourth Q) := by
  by_cases hw : ∃ x : Fin 4 → ZMod P, zmodE (L := P) (L' := Q) x = r408_fourth Q
  · have h2P : 2 ≤ P := r408_w_img_pos_fourth hwz6 hw
    have hch : Classical.choose hw = r408_fourth P :=
      r334_zmod_e_injective
        ((Classical.choose_spec hw).trans (r408_fourthE h2P).symm)
    simp only [r408_pointSet, hw, dite_true, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hch, (r408_z_mem m v).mp hv, hAg]
  · simp only [r408_pointSet, hw, dite_false]
    exact Finset.mem_univ v

private theorem r408_vt_empty {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P))
    (hAg : ¬(m (r408_base P) = m (r408_step P)
      ∧ m (r408_step P) = m (r408_third P)
      ∧ m (r408_third P) = m (r408_fourth P)))
    (v : ZMod Q)
    (h1 : v ∈ r408_pointSet (Q := Q) m (r408_base Q))
    (h2 : v ∈ r408_pointSet (Q := Q) m (r408_step Q))
    (h3 : v ∈ r408_pointSet (Q := Q) m (r408_third Q))
    (h4 : v ∈ r408_pointSet (Q := Q) m (r408_fourth Q)) : False := by
  by_cases hb : m (r408_base P) = m (r408_step P)
  · by_cases hst : m (r408_step P) = m (r408_third P)
    · by_cases htf : m (r408_third P) = m (r408_fourth P)
      · exact hAg ⟨hb, hst, htf⟩
      · have hne : (m (r408_third P)).val ≠ (m (r408_fourth P)).val :=
          fun h => htf (ZMod.val_injective P h)
        have h2P : 2 ≤ P := by
          have h1' := ZMod.val_lt (m (r408_third P))
          have h2' := ZMod.val_lt (m (r408_fourth P))
          omega
        have hw_third : ∃ x : Fin 4 → ZMod P,
            zmodE (L := P) (L' := Q) x = r408_third Q :=
          ⟨r408_third P, r408_thirdE h2P⟩
        have hw_fourth : ∃ x : Fin 4 → ZMod P,
            zmodE (L := P) (L' := Q) x = r408_fourth Q :=
          ⟨r408_fourth P, r408_fourthE h2P⟩
        have hch_third : Classical.choose hw_third = r408_third P :=
          r334_zmod_e_injective
            ((Classical.choose_spec hw_third).trans (r408_thirdE h2P).symm)
        have hch_fourth : Classical.choose hw_fourth = r408_fourth P :=
          r334_zmod_e_injective
            ((Classical.choose_spec hw_fourth).trans (r408_fourthE h2P).symm)
        have hc3 : ZMod.cast v = m (r408_third P) := by
          simp only [r408_pointSet, hw_third, dite_true,
            Finset.mem_filter, Finset.mem_univ, true_and] at h3
          rw [hch_third] at h3
          exact h3
        have hc4 : ZMod.cast v = m (r408_fourth P) := by
          simp only [r408_pointSet, hw_fourth, dite_true,
            Finset.mem_filter, Finset.mem_univ, true_and] at h4
          rw [hch_fourth] at h4
          exact h4
        exact htf (hc3.symm.trans hc4)
    · have hne : (m (r408_step P)).val ≠ (m (r408_third P)).val :=
        fun h => hst (ZMod.val_injective P h)
      have h2P : 2 ≤ P := by
        have h1' := ZMod.val_lt (m (r408_step P))
        have h2' := ZMod.val_lt (m (r408_third P))
        omega
      have hw_step : ∃ x : Fin 4 → ZMod P,
          zmodE (L := P) (L' := Q) x = r408_step Q :=
        ⟨r408_step P, r408_stepE h2P⟩
      have hw_third : ∃ x : Fin 4 → ZMod P,
          zmodE (L := P) (L' := Q) x = r408_third Q :=
        ⟨r408_third P, r408_thirdE h2P⟩
      have hch_step : Classical.choose hw_step = r408_step P :=
        r334_zmod_e_injective
          ((Classical.choose_spec hw_step).trans (r408_stepE h2P).symm)
      have hch_third : Classical.choose hw_third = r408_third P :=
        r334_zmod_e_injective
          ((Classical.choose_spec hw_third).trans (r408_thirdE h2P).symm)
      have hc2 : ZMod.cast v = m (r408_step P) := by
        simp only [r408_pointSet, hw_step, dite_true,
          Finset.mem_filter, Finset.mem_univ, true_and] at h2
        rw [hch_step] at h2
        exact h2
      have hc3 : ZMod.cast v = m (r408_third P) := by
        simp only [r408_pointSet, hw_third, dite_true,
          Finset.mem_filter, Finset.mem_univ, true_and] at h3
        rw [hch_third] at h3
        exact h3
      exact hst (hc2.symm.trans hc3)
  · have hne : (m (r408_base P)).val ≠ (m (r408_step P)).val :=
      fun h => hb (ZMod.val_injective P h)
    have h2P : 2 ≤ P := by
      have h1' := ZMod.val_lt (m (r408_base P))
      have h2' := ZMod.val_lt (m (r408_step P))
      omega
    have hw : ∃ x : Fin 4 → ZMod P, zmodE (L := P) (L' := Q) x = r408_step Q :=
      ⟨r408_step P, r408_stepE h2P⟩
    have hch : Classical.choose hw = r408_step P :=
      r334_zmod_e_injective
        ((Classical.choose_spec hw).trans (r408_stepE h2P).symm)
    have hc1 : ZMod.cast v = m (r408_base P) := (r408_z_mem m v).mp h1
    have hc2 : ZMod.cast v = m (r408_step P) := by
      simp only [r408_pointSet, hw, dite_true,
        Finset.mem_filter, Finset.mem_univ, true_and] at h2
      rw [hch] at h2
      exact h2
    exact hb (hc1.symm.trans hc2)

private theorem r408_diag_sum {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P))
    (hwz1 : r408_base Q ≠ r408_step Q) (hwz2 : r408_step Q ≠ r408_third Q)
    (hwz3 : r408_base Q ≠ r408_third Q)
    (hwz4 : r408_third Q ≠ r408_fourth Q) (hwz5 : r408_step Q ≠ r408_fourth Q)
    (hwz6 : r408_base Q ≠ r408_fourth Q) :
    ∑ j ∈ Fintype.piFinset (r408_pointSet (Q := Q) m), r408_agree j
      = if m (r408_base P) = m (r408_step P) ∧ m (r408_step P) = m (r408_third P)
          ∧ m (r408_third P) = m (r408_fourth P) then
          ((Q / P : ℕ) : ℝ) * r408_R'' (Q := Q) m
        else 0 := by
  rw [Finset.sum_congr rfl (fun j _ => r408_vt j), Finset.sum_comm]
  have hB : ∀ v : ZMod Q,
      ∑ j ∈ Fintype.piFinset (r408_pointSet (Q := Q) m),
        (if j (r408_base Q) = v then (1 : ℝ) else 0)
          * (if j (r408_step Q) = v then (1 : ℝ) else 0)
          * (if j (r408_third Q) = v then (1 : ℝ) else 0)
          * (if j (r408_fourth Q) = v then (1 : ℝ) else 0)
      = r408_R'' (Q := Q) m
        * ((if v ∈ r408_pointSet (Q := Q) m (r408_base Q) then (1 : ℝ) else 0)
          * (if v ∈ r408_pointSet (Q := Q) m (r408_step Q) then (1 : ℝ) else 0)
          * (if v ∈ r408_pointSet (Q := Q) m (r408_third Q) then (1 : ℝ) else 0)
          * (if v ∈ r408_pointSet (Q := Q) m (r408_fourth Q) then (1 : ℝ) else 0)) := by
    intro v
    have hA2 : ∀ j : ((Fin 4 → ZMod Q) → ZMod Q),
        (if j (r408_base Q) = v then (1 : ℝ) else 0)
          * (if j (r408_step Q) = v then (1 : ℝ) else 0)
          * (if j (r408_third Q) = v then (1 : ℝ) else 0)
          * (if j (r408_fourth Q) = v then (1 : ℝ) else 0)
        = ∏ y ∈ (Finset.univ : Finset (Fin 4 → ZMod Q)), r408_diagF v y (j y) := by
      intro j
      rw [r408_prod_split4 hwz1 hwz2 hwz3 hwz4 hwz5 hwz6
          (fun y => r408_diagF v y (j y)),
        r408_diagF_z v (j (r408_base Q)),
        r408_diagF_w v (j (r408_step Q)) hwz1,
        r408_diagF_t v (j (r408_third Q)) hwz2 hwz3,
        r408_diagF_f v (j (r408_fourth Q)) hwz4 hwz5 hwz6,
        Finset.prod_congr rfl (fun y hy => by
          rw [r408_diagF_rest v y (j y)
            ((Finset.mem_erase.mp (Finset.mem_erase.mp
              (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2).2).1)
            ((Finset.mem_erase.mp (Finset.mem_erase.mp
              (Finset.mem_erase.mp hy).2).2).1)
            ((Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1)
            ((Finset.mem_erase.mp hy).1)]),
        Finset.prod_const, one_pow, mul_one]
    rw [Finset.sum_congr rfl (fun j _ => hA2 j),
      ← Finset.prod_univ_sum (f := r408_diagF v),
      r408_prod_split4 hwz1 hwz2 hwz3 hwz4 hwz5 hwz6
        (fun y => ∑ u ∈ r408_pointSet (Q := Q) m y, r408_diagF v y u)]
    have hz : ∑ u ∈ r408_pointSet (Q := Q) m (r408_base Q),
        r408_diagF v (r408_base Q) u
        = (if v ∈ r408_pointSet (Q := Q) m (r408_base Q) then (1 : ℝ) else 0) := by
      rw [Finset.sum_congr rfl (fun u _ => r408_diagF_z v u),
        Finset.sum_ite_eq']
    have hw : ∑ u ∈ r408_pointSet (Q := Q) m (r408_step Q),
        r408_diagF v (r408_step Q) u
        = (if v ∈ r408_pointSet (Q := Q) m (r408_step Q) then (1 : ℝ) else 0) := by
      rw [Finset.sum_congr rfl (fun u _ => r408_diagF_w v u hwz1),
        Finset.sum_ite_eq']
    have ht : ∑ u ∈ r408_pointSet (Q := Q) m (r408_third Q),
        r408_diagF v (r408_third Q) u
        = (if v ∈ r408_pointSet (Q := Q) m (r408_third Q) then (1 : ℝ) else 0) := by
      rw [Finset.sum_congr rfl (fun u _ => r408_diagF_t v u hwz2 hwz3),
        Finset.sum_ite_eq']
    have hf : ∑ u ∈ r408_pointSet (Q := Q) m (r408_fourth Q),
        r408_diagF v (r408_fourth Q) u
        = (if v ∈ r408_pointSet (Q := Q) m (r408_fourth Q) then (1 : ℝ) else 0) := by
      rw [Finset.sum_congr rfl (fun u _ => r408_diagF_f v u hwz4 hwz5 hwz6),
        Finset.sum_ite_eq']
    have hr : ∏ y ∈ (((Finset.univ.erase (r408_base Q)).erase
          (r408_step Q)).erase (r408_third Q)).erase (r408_fourth Q),
        ∑ u ∈ r408_pointSet (Q := Q) m y, r408_diagF v y u
        = r408_R'' (Q := Q) m := by
      simp only [r408_R'']
      rw [Finset.prod_congr rfl (fun y hy => by
        rw [Finset.sum_congr rfl (fun u _ =>
          r408_diagF_rest v y u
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
  by_cases hA : m (r408_base P) = m (r408_step P)
    ∧ m (r408_step P) = m (r408_third P)
    ∧ m (r408_third P) = m (r408_fourth P)
  · have hvt_step := r408_vt_mem_step m hA.1 hwz1
    have hvt_third := r408_vt_mem_third m (hA.1.trans hA.2.1) hwz3
    have hvt_fourth := r408_vt_mem_fourth m
      ((hA.1.trans hA.2.1).trans hA.2.2) hwz6
    have hmem : ∀ v : ZMod Q,
        (if v ∈ r408_pointSet (Q := Q) m (r408_base Q) then (1 : ℝ) else 0)
          * (if v ∈ r408_pointSet (Q := Q) m (r408_step Q) then (1 : ℝ) else 0)
          * (if v ∈ r408_pointSet (Q := Q) m (r408_third Q) then (1 : ℝ) else 0)
          * (if v ∈ r408_pointSet (Q := Q) m (r408_fourth Q) then (1 : ℝ) else 0)
        = (if v ∈ r408_pointSet (Q := Q) m (r408_base Q) then (1 : ℝ) else 0) := by
      intro v
      by_cases hv : v ∈ r408_pointSet (Q := Q) m (r408_base Q)
      · simp [hv, hvt_step v hv, hvt_third v hv, hvt_fourth v hv]
      · simp [hv]
    have hX : ∑ v : ZMod Q,
        ((if v ∈ r408_pointSet (Q := Q) m (r408_base Q) then (1 : ℝ) else 0)
          * (if v ∈ r408_pointSet (Q := Q) m (r408_step Q) then (1 : ℝ) else 0)
          * (if v ∈ r408_pointSet (Q := Q) m (r408_third Q) then (1 : ℝ) else 0)
          * (if v ∈ r408_pointSet (Q := Q) m (r408_fourth Q) then (1 : ℝ) else 0))
        = ((Q / P : ℕ) : ℝ) := by
      rw [Finset.sum_congr rfl (fun v _ => hmem v), ← Finset.sum_filter]
      have hfil : (Finset.univ.filter
          (fun v : ZMod Q => v ∈ r408_pointSet (Q := Q) m (r408_base Q)))
          = r408_pointSet (Q := Q) m (r408_base Q) := by
        ext v
        simp
      rw [hfil, Finset.sum_const, nsmul_eq_mul, mul_one,
        r408_site_card_img m (r408_base Q) ⟨r408_base P, r408_baseE⟩]
    rw [hX]
    simp [hA, mul_comm]
  · have hX0 : ∑ v : ZMod Q,
        ((if v ∈ r408_pointSet (Q := Q) m (r408_base Q) then (1 : ℝ) else 0)
          * (if v ∈ r408_pointSet (Q := Q) m (r408_step Q) then (1 : ℝ) else 0)
          * (if v ∈ r408_pointSet (Q := Q) m (r408_third Q) then (1 : ℝ) else 0)
          * (if v ∈ r408_pointSet (Q := Q) m (r408_fourth Q) then (1 : ℝ) else 0))
        = 0 := by
      apply Finset.sum_eq_zero
      intro v _
      by_cases h1 : v ∈ r408_pointSet (Q := Q) m (r408_base Q)
      · by_cases h2 : v ∈ r408_pointSet (Q := Q) m (r408_step Q)
        · by_cases h3 : v ∈ r408_pointSet (Q := Q) m (r408_third Q)
          · by_cases h4 : v ∈ r408_pointSet (Q := Q) m (r408_fourth Q)
            · exact (r408_vt_empty m hA v h1 h2 h3 h4).elim
            · simp [h1, h2, h3, h4]
          · simp [h1, h2, h3]
        · simp [h1, h2]
      · simp [h1]
    rw [hX0]
    simp [hA]

theorem r408_fiber_sum (β k : ℝ) (hβ : β ≠ 0) (hk : 0 ≤ k)
    {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P)) :
    ∑ j ∈ Finset.univ.filter
        (fun j => r394_cfgProj (L := P) (L' := Q) j = m),
      Real.exp (-(β * r408_plaqV β k Q j))
    = r408_fiberConst P Q * Real.exp (-(β * r408_plaqV β k P m)) := by
  rw [Finset.sum_congr rfl (fun j _ => r408_boltzmann β k hβ hk j),
    r408_fiber_eq_pi m, r408_boltzmann β k hβ hk m]
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← Finset.mul_sum]
  by_cases hQ1 : Q = 1
  · subst hQ1
    have hP1 : P = 1 := by
      have hd : P ∣ 1 := Fact.out
      have hle := Nat.le_of_dvd (by norm_num : (0 : ℕ) < 1) hd
      have h0 : P ≠ 0 := NeZero.ne P
      omega
    subst hP1
    have hAgree : ∀ j : ((Fin 4 → ZMod 1) → ZMod 1), r408_agree j = 1 := by
      intro j
      simp [r408_agree, r408_base_step_one, r408_step_third_one, r408_third_fourth_one]
    simp only [hAgree]
    rw [Finset.sum_const, r408_pi_prod m,
      Finset.prod_eq_one (fun y _ => by
        by_cases hy : ∃ x : Fin 4 → ZMod 1, zmodE (L := 1) (L' := 1) x = y
        · rw [r408_site_card_img m y hy]; rfl
        · rw [r408_site_card_free m y hy]),
      one_nsmul]
    simp [r408_fiberConst]
  · have hQ2 : 2 ≤ Q := by
      have h0 : Q ≠ 0 := NeZero.ne Q
      omega
    have : Fact (1 < Q) := ⟨by omega⟩
    have hwz1 : r408_base Q ≠ r408_step Q := by
      intro hc
      have hstep : (r408_step Q) (0 : Fin 4) = (1 : ZMod Q) := by
        simp [r408_step]
      have hcf : (0 : ZMod Q) = (1 : ZMod Q) := by
        have h := congrFun hc (0 : Fin 4)
        rw [hstep] at h
        exact h
      have hval := congrArg (ZMod.val : ZMod Q → ℕ) hcf
      rw [ZMod.val_zero, ZMod.val_one] at hval
      omega
    have hwz2 : r408_step Q ≠ r408_third Q := by
      intro hc
      have hs0 : (r408_step Q) (0 : Fin 4) = (1 : ZMod Q) := by
        simp [r408_step]
      have ht0 : (r408_third Q) (0 : Fin 4) = (0 : ZMod Q) := by
        simp [r408_third]
      have hcf : (1 : ZMod Q) = (0 : ZMod Q) := by
        have h := congrFun hc (0 : Fin 4)
        rw [hs0, ht0] at h
        exact h
      have hval := congrArg (ZMod.val : ZMod Q → ℕ) hcf
      rw [ZMod.val_one, ZMod.val_zero] at hval
      omega
    have hwz3 : r408_base Q ≠ r408_third Q := by
      intro hc
      have ht1 : (r408_third Q) (1 : Fin 4) = (1 : ZMod Q) := by
        simp [r408_third]
      have hb1 : (r408_base Q) (1 : Fin 4) = (0 : ZMod Q) := rfl
      have hcf : (0 : ZMod Q) = (1 : ZMod Q) := by
        have h := congrFun hc (1 : Fin 4)
        rw [hb1, ht1] at h
        exact h
      have hval := congrArg (ZMod.val : ZMod Q → ℕ) hcf
      rw [ZMod.val_zero, ZMod.val_one] at hval
      omega
    have hwz4 : r408_third Q ≠ r408_fourth Q := by
      intro hc
      have ht0 : (r408_third Q) (0 : Fin 4) = (0 : ZMod Q) := by
        simp [r408_third]
      have hf0 : (r408_fourth Q) (0 : Fin 4) = (1 : ZMod Q) := by
        simp [r408_fourth]
      have hcf : (0 : ZMod Q) = (1 : ZMod Q) := by
        have h := congrFun hc (0 : Fin 4)
        rw [ht0, hf0] at h
        exact h
      have hval := congrArg (ZMod.val : ZMod Q → ℕ) hcf
      rw [ZMod.val_zero, ZMod.val_one] at hval
      omega
    have hwz5 : r408_step Q ≠ r408_fourth Q := by
      intro hc
      have hs1 : (r408_step Q) (1 : Fin 4) = (0 : ZMod Q) := by
        simp [r408_step]
      have hf1 : (r408_fourth Q) (1 : Fin 4) = (1 : ZMod Q) := by
        simp [r408_fourth]
      have hcf : (0 : ZMod Q) = (1 : ZMod Q) := by
        have h := congrFun hc (1 : Fin 4)
        rw [hs1, hf1] at h
        exact h
      have hval := congrArg (ZMod.val : ZMod Q → ℕ) hcf
      rw [ZMod.val_zero, ZMod.val_one] at hval
      omega
    have hwz6 : r408_base Q ≠ r408_fourth Q := by
      intro hc
      have hf0 : (r408_fourth Q) (0 : Fin 4) = (1 : ZMod Q) := by
        simp [r408_fourth]
      have hb0 : (r408_base Q) (0 : Fin 4) = (0 : ZMod Q) := rfl
      have hcf : (0 : ZMod Q) = (1 : ZMod Q) := by
        have h := congrFun hc (0 : Fin 4)
        rw [hb0, hf0] at h
        exact h
      have hval := congrArg (ZMod.val : ZMod Q → ℕ) hcf
      rw [ZMod.val_zero, ZMod.val_one] at hval
      omega
    rw [r408_diag_sum m hwz1 hwz2 hwz3 hwz4 hwz5 hwz6]
    by_cases hA : m (r408_base P) = m (r408_step P)
      ∧ m (r408_step P) = m (r408_third P)
      ∧ m (r408_third P) = m (r408_fourth P)
    · simp only [r408_agree, hA, and_self, ite_true]
      have hsplit4 : ((Fintype.piFinset (r408_pointSet (Q := Q) m)).card : ℝ)
          = ((Q / P : ℕ) : ℝ)
            * (((r408_pointSet (Q := Q) m (r408_step Q)).card : ℕ) : ℝ)
            * (((r408_pointSet (Q := Q) m (r408_third Q)).card : ℕ) : ℝ)
            * (((r408_pointSet (Q := Q) m (r408_fourth Q)).card : ℕ) : ℝ)
            * r408_R'' (Q := Q) m := by
        rw [r408_pi_prod m, Nat.cast_prod,
          r408_prod_split4 hwz1 hwz2 hwz3 hwz4 hwz5 hwz6
            (fun y => (((r408_pointSet (Q := Q) m y).card : ℕ) : ℝ)),
          r408_site_card_img m (r408_base Q) ⟨r408_base P, r408_baseE⟩]
        rfl
      rw [← r408_pi_closedℝ m, hsplit4, ← r408_wlaw3 (Q := Q) m]
      ring
    · simp only [r408_agree, hA, ite_false, mul_zero, add_zero, mul_one]
      exact r408_pi_closedℝ m

theorem r408_fiberRider_plaq (β k : ℝ) (hβ : β ≠ 0) (hk : 0 ≤ k) :
    r402_FiberRider (r408_plaqV β k) β := by
  intro P Q _ _ _
  exact ⟨r408_fiberConst P Q, fun m => r408_fiber_sum β k hβ hk m⟩

/-! ### 6. The engine, one line per stone (R404 read through the plaquette) -/

theorem r408_sigmaRider_plaq (β k : ℝ) (hβ : β ≠ 0) (hk : 0 ≤ k) :
    r402_SigmaRider (r408_plaqV β k) β :=
  r404_sigmaRider_gibbs (r408_plaqV β k) β (r408_fiberRider_plaq β k hβ hk)

theorem r408_pmf_fiber_sum (β k : ℝ) (hβ : β ≠ 0) (hk : 0 ≤ k)
    {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P)) :
    (r393_pmf (r408_plaqV β k) β P) m
      = ∑ z ∈ Finset.univ.filter
          (fun z => r394_cfgProj (L := P) (L' := Q) z = m),
        (r393_pmf (r408_plaqV β k) β Q) z :=
  r404_pmf_fiber_sum (r408_plaqV β k) β (r408_fiberRider_plaq β k hβ hk) m

theorem r408_mu_box_eq (β k : ℝ) (hβ : β ≠ 0) (hk : 0 ≤ k) {M : ℕ} [NeZero M]
    (s : Finset ((Fin 4 → ZMod M) → ZMod M)) :
    r402_mu (r408_plaqV β k) β (r401_box M s)
      = r400_cylMass (r408_plaqV β k) β s :=
  r404_mu_box_eq (r408_plaqV β k) β (r408_fiberRider_plaq β k hβ hk) s

theorem r408_mu_cyl_eq (β k : ℝ) (hβ : β ≠ 0) (hk : 0 ≤ k) {L : ℕ} [NeZero L]
    (g : ((Fin 4 → ZMod L) → ZMod L)) :
    r402_mu (r408_plaqV β k) β (r398_cyl g)
      = r398_cylMass (r408_plaqV β k) β g :=
  r404_mu_cyl_eq (r408_plaqV β k) β (r408_fiberRider_plaq β k hβ hk) g

theorem r408_mu_univ (β k : ℝ) (hβ : β ≠ 0) (hk : 0 ≤ k) :
    r402_mu (r408_plaqV β k) β (Set.univ : Set r397_Thread) = 1 :=
  r404_mu_univ (r408_plaqV β k) β (r408_fiberRider_plaq β k hβ hk)

theorem r408_mu_unique (β k : ℝ) (hβ : β ≠ 0) (hk : 0 ≤ k)
    (ν : @Measure r397_Thread r402_sigmaPos)
    (hν : ∀ (M : ℕ) [NeZero M]
      (s : Finset ((Fin 4 → ZMod M) → ZMod M)),
      ν (r401_box M s) = r400_cylMass (r408_plaqV β k) β s) :
    ∀ A, @MeasurableSet r397_Thread r402_sigmaPos A →
      ν A = r402_mu (r408_plaqV β k) β A :=
  r404_mu_unique (r408_plaqV β k) β (r408_fiberRider_plaq β k hβ hk) ν hν

/-! ### 7. Non-uniformity witnessed, uniformity re-derived -/

theorem r408_nonuniform (β k : ℝ) (hβ : β ≠ 0) (hk : 0 < k) :
    r408_plaqV β k 2 (fun _ => 0) ≠ r396_uniformV 2 (fun _ => 0) := by
  have hAg : r408_agree (fun _ => (0 : ZMod 2)) = 1 := by
    simp [r408_agree]
  have h8 : (0 : ℝ) < ((2 : ℕ) : ℝ) ^ 3 := by norm_num
  have hln : 0 < Real.log (1 + k * ((2 : ℕ) : ℝ) ^ 3) :=
    Real.log_pos (by
      have hk2 : 0 < k * ((2 : ℕ) : ℝ) ^ 3 := mul_pos hk h8
      linarith)
  simp only [r396_uniformV, r408_plaqV, hAg, mul_one]
  exact mul_ne_zero (neg_ne_zero.mpr (one_div_ne_zero hβ)) (ne_of_gt hln)

theorem r408_uniform_of_zero (β : ℝ) (M : ℕ)
    (g : ((Fin 4 → ZMod M) → ZMod M)) :
    r408_plaqV β 0 M g = r396_uniformV M g := by
  simp [r408_plaqV, r396_uniformV, Real.log_one]

theorem r408_fiberRider_uniform_rederived (β : ℝ) (hβ : β ≠ 0) :
    r402_FiberRider r396_uniformV β := by
  have heq : r408_plaqV β 0 = r396_uniformV := by
    funext M g
    exact r408_uniform_of_zero β M g
  rw [← heq]
  exact r408_fiberRider_plaq β 0 hβ (le_refl 0)

end GaugeCylinderPlaquette
end
