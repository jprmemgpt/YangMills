/-
  R406 — THE EDGE STONE
  (THE SEVENTY-FIFTH INFINITE-VOLUME STONE; 221ST MODULE.)

  1. THE FAMILY & WEIGHT LAW (§1): `r406_edgeV`, `r406_boltzmann`.
  2. THE LIFT MACHINERY (§2): `r406_liftSet`, `r406_lift_card`,
     `r406_baseE`, `r406_stepE`, `r406_w_img_pos`.
  3. THE FIBRE AS A PI-FINSET (§3): `r406_pointSet`, `r406_fiber_eq_pi`.
  4. THE TWO-SITE MACHINERY & RIDER (§4): `r406_fiberConst`,
     `r406_diag_sum`, `r406_fiber_sum`, `r406_fiberRider_edge`.
  5. THE UNCONDITIONAL EXTENSION (§5): `r406_sigmaRider_edge`,
     `r406_pmf_fiber_sum`, `r406_mu_box_eq`, `r406_mu_cyl_eq`,
     `r406_mu_univ`, `r406_mu_unique`.
  6. NON-UNIFORMITY & UNIFORM RE-DERIVATION (§6): `r406_nonuniform`,
     `r406_uniform_of_zero`, `r406_fiberRider_uniform_rederived`.

  Baseline: 20d9e2d (R405 GaugeCylinderTilt green, 220/220, 0 warnings,
  13/13 notary clean). Target: 221/221.
-/

import YangMills.DualBook.GaugeCylinderTilt
import Mathlib

noncomputable section
open scoped Classical ENNReal
namespace GaugeCylinderEdge
open MeasureTheory GaugeThread CylinderZMod CylinderFraction GaugeCylinderMeasure
  GaugeCylinderMarginal GaugeCylinderFiber GaugeCylinderPremeasure
  GaugeCylinderAlgebra GaugeCylinderOuter GaugeCylinderCaratheodory
  GaugeCylinderGibbs

/-! ### 1. The family and the exactly-solvable weight law -/

private def r406_base (M : ℕ) : Fin 4 → ZMod M := fun _ => 0

private def r406_step (M : ℕ) : Fin 4 → ZMod M := fun i => if i = 0 then 1 else 0

private def r406_agree {M : ℕ} (g : ((Fin 4 → ZMod M) → ZMod M)) : ℝ :=
  if g (r406_base M) = g (r406_step M) then 1 else 0

def r406_edgeV (β k : ℝ) (M : ℕ) (g : ((Fin 4 → ZMod M) → ZMod M)) : ℝ :=
  -(1 / β) * Real.log (1 + k * (M : ℝ)) * r406_agree g

theorem r406_boltzmann (β k : ℝ) (hβ : β ≠ 0) (hk : 0 ≤ k) {M : ℕ} [NeZero M]
    (g : ((Fin 4 → ZMod M) → ZMod M)) :
    Real.exp (-(β * r406_edgeV β k M g)) = 1 + k * (M : ℝ) * r406_agree g := by
  have hw : 0 < 1 + k * (M : ℝ) := by
    have hkm : 0 ≤ k * (M : ℝ) := mul_nonneg hk (Nat.cast_nonneg M)
    linarith
  have hbb : β * (1 / β) = 1 := mul_div_cancel₀ 1 hβ
  have hex : -(β * r406_edgeV β k M g)
      = Real.log (1 + k * (M : ℝ)) * r406_agree g := by
    simp only [r406_edgeV]
    calc -(β * (-(1 / β) * Real.log (1 + k * (M : ℝ)) * r406_agree g))
        = (β * (1 / β)) * (Real.log (1 + k * (M : ℝ)) * r406_agree g) := by ring
      _ = Real.log (1 + k * (M : ℝ)) * r406_agree g := by rw [hbb, one_mul]
  rw [hex]
  by_cases hA : g (r406_base M) = g (r406_step M)
  · simp [r406_agree, hA, Real.exp_log hw]
  · simp [r406_agree, hA]

/-! ### 2. The lift machinery (the one-point and two-point cards) -/

private def r406_liftSet {P Q : ℕ} [NeZero P] [NeZero Q] (a : ZMod P) :
    Finset (ZMod Q) :=
  Finset.univ.filter (fun v : ZMod Q => ZMod.cast v = a)

private theorem r406_lift_card {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (a : ZMod P) : (r406_liftSet (P := P) (Q := Q) a).card = Q / P := by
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

private theorem r406_baseE {P Q : ℕ} [NeZero P] [NeZero Q] :
    zmodE (L := P) (L' := Q) (r406_base P) = r406_base Q := by
  funext i
  simp only [zmodE, r406_base, ZMod.val_zero, Nat.cast_zero]

private theorem r406_zmod1 : (0 : ZMod 1) = 1 :=
  Subsingleton.elim 0 1

private theorem r406_base_step_one : r406_base 1 = r406_step 1 := by
  funext i
  exact Subsingleton.elim _ _

private theorem r406_stepE {P Q : ℕ} [NeZero P] [NeZero Q] (h2P : 2 ≤ P) :
    zmodE (L := P) (L' := Q) (r406_step P) = r406_step Q := by
  funext i
  by_cases h0 : i = 0
  · have : Fact (1 < P) := ⟨by omega⟩
    have h1 : ((1 : ZMod P).val : ℕ) = 1 := ZMod.val_one P
    simp [zmodE, r406_step, h0, h1]
  · simp [zmodE, r406_step, h0]

private theorem r406_w_img_pos {P Q : ℕ} [NeZero P] [NeZero Q]
    (hwz : r406_base Q ≠ r406_step Q)
    (h : ∃ x : Fin 4 → ZMod P, zmodE (L := P) (L' := Q) x = r406_step Q) :
    2 ≤ P := by
  by_contra hc
  have hP1 : P = 1 := by
    have h0 : P ≠ 0 := NeZero.ne P
    omega
  obtain ⟨x, hx⟩ := h
  have hc0 : ((x 0).val : ZMod Q) = (1 : ZMod Q) := by
    have h0 := congrFun hx 0
    simp only [zmodE, r406_step] at h0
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
  exact r406_base_step_one

/-! ### 3. The fibre as a pi-finset -/

private def r406_pointSet {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P)) (y : Fin 4 → ZMod Q) :
    Finset (ZMod Q) :=
  if h : ∃ x : Fin 4 → ZMod P, zmodE x = y then
    Finset.univ.filter (fun v : ZMod Q => ZMod.cast v = m (Classical.choose h))
  else Finset.univ

private theorem r406_fiber_eq_pi {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P)) :
    (Finset.univ.filter
        (fun k : ((Fin 4 → ZMod Q) → ZMod Q) =>
          r394_cfgProj (L := P) (L' := Q) k = m))
      = Fintype.piFinset (r406_pointSet (Q := Q) m) := by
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
      simp only [r406_pointSet, hx, dite_true]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcast⟩
    · simp only [r406_pointSet, hx, dite_false]
      exact Finset.mem_univ _
  · intro hk
    funext x
    have hx : ∃ x' : Fin 4 → ZMod P,
        zmodE (L := P) (L' := Q) x' = zmodE (L := P) (L' := Q) x := ⟨x, rfl⟩
    have hmem := hk (zmodE x)
    simp only [r406_pointSet, hx, dite_true] at hmem
    have hcast : ZMod.cast (k (zmodE x)) = m (Classical.choose hx) :=
      (Finset.mem_filter.mp hmem).2
    have hxe : Classical.choose hx = x :=
      r334_zmod_e_injective (Classical.choose_spec hx)
    rw [hxe] at hcast
    exact hcast

/-! ### 4. The two-site machinery: cards, the diagonal count, the rider -/

private theorem r406_site_card_img {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P)) (y : Fin 4 → ZMod Q)
    (hy : ∃ x : Fin 4 → ZMod P, zmodE (L := P) (L' := Q) x = y) :
    (r406_pointSet m y).card = Q / P := by
  simp only [r406_pointSet, hy, dite_true]
  exact r406_lift_card (P := P) (Q := Q) (m (Classical.choose hy))

private theorem r406_site_card_free {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P)) (y : Fin 4 → ZMod Q)
    (hy : ¬∃ x : Fin 4 → ZMod P, zmodE (L := P) (L' := Q) x = y) :
    (r406_pointSet m y).card = Q := by
  simp only [r406_pointSet, hy, dite_false]
  rw [Finset.card_univ, ZMod.card]

private theorem r406_pi_prod {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P)) :
    (Fintype.piFinset (r406_pointSet (Q := Q) m)).card
      = ∏ y : Fin 4 → ZMod Q, (r406_pointSet m y).card := by
  have h := Finset.prod_univ_sum (t := r406_pointSet (Q := Q) m)
    (f := fun (_y : Fin 4 → ZMod Q) (_u : ZMod Q) => (1 : ℕ))
  rw [Finset.prod_congr rfl (fun y _ => by
    rw [Finset.sum_const, Nat.nsmul_eq_mul, mul_one])] at h
  rw [Finset.sum_congr rfl (fun _ _ => by
    rw [Finset.prod_const, one_pow])] at h
  rw [Finset.sum_const, Nat.nsmul_eq_mul, mul_one] at h
  exact h.symm

def r406_fiberConst (P Q : ℕ) : ℝ :=
  ((Q / P : ℕ) : ℝ) ^ (P ^ 4) * ((Q : ℕ) : ℝ) ^ (Q ^ 4 - P ^ 4)

private theorem r406_castDiv {P Q : ℕ} [NeZero P] [Fact (P ∣ Q)] :
    ((Q / P : ℕ) : ℝ) = ((Q : ℕ) : ℝ) / ((P : ℕ) : ℝ) := by
  rw [eq_div_iff (Nat.cast_ne_zero.mpr (NeZero.ne P))]
  have h : (Q / P) * P = Q := by
    rw [Nat.mul_comm]
    exact Nat.mul_div_cancel' Fact.out
  exact_mod_cast h

private theorem r406_pi_closedℝ {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P)) :
    ((Fintype.piFinset (r406_pointSet (Q := Q) m)).card : ℝ)
      = r406_fiberConst P Q := by
  rw [r406_pi_prod m, Nat.cast_prod]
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
  have h1 : ∏ y ∈ img, ((r406_pointSet m y).card : ℝ)
      = ((Q / P : ℕ) : ℝ) ^ (P ^ 4) := by
    rw [himg, Finset.prod_image (fun x _ y _ hxy => r334_zmod_e_injective hxy)]
    rw [Finset.prod_congr rfl (fun x _ => by
      rw [r406_site_card_img m (zmodE (L := P) (L' := Q) x) ⟨x, rfl⟩])]
    rw [Finset.prod_const, Finset.card_univ, r335_torus_card]
  have h2 : ∏ y ∈ Finset.univ \ img, ((r406_pointSet m y).card : ℝ)
      = ((Q : ℕ) : ℝ) ^ (Q ^ 4 - P ^ 4) := by
    rw [Finset.prod_congr rfl (fun y hy => by
      have hy' : y ∉ img := (Finset.mem_sdiff.mp hy).2
      have hnex : ¬∃ x : Fin 4 → ZMod P, zmodE (L := P) (L' := Q) x = y := by
        rintro ⟨x, hx⟩
        exact hy' (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, hx⟩)
      rw [r406_site_card_free m y hnex])]
    rw [Finset.prod_const, hsdcard]
  rw [← hun, Finset.prod_union hdisj, h1, h2, r406_fiberConst]

private theorem r406_prod_split {Q : ℕ} [NeZero Q] (hwz : r406_base Q ≠ r406_step Q)
    (f : (Fin 4 → ZMod Q) → ℝ) :
    (Finset.univ : Finset (Fin 4 → ZMod Q)).prod f
      = f (r406_base Q) * f (r406_step Q)
        * ∏ y ∈ (Finset.univ.erase (r406_base Q)).erase (r406_step Q), f y := by
  have hU : (Finset.univ : Finset (Fin 4 → ZMod Q))
      = insert (r406_base Q)
          (insert (r406_step Q)
            ((Finset.univ.erase (r406_base Q)).erase (r406_step Q))) := by
    ext y
    by_cases h1 : y = r406_base Q
    · simp [h1]
    · by_cases h2 : y = r406_step Q
      · simp [h2]
      · simp [h1, h2]
  have hz : r406_base Q ∉ insert (r406_step Q)
      ((Finset.univ.erase (r406_base Q)).erase (r406_step Q)) := by
    intro hc
    rcases Finset.mem_insert.mp hc with hc' | hc'
    · exact hwz hc'
    · exact absurd rfl (Finset.mem_erase.mp (Finset.mem_erase.mp hc').2).1
  have hw' : r406_step Q ∉ (Finset.univ.erase (r406_base Q)).erase (r406_step Q) :=
    fun hc => absurd rfl (Finset.mem_erase.mp hc).1
  nth_rw 1 [hU]
  rw [Finset.prod_insert hz, Finset.prod_insert hw', mul_assoc]

private def r406_R' {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P)) : ℝ :=
  ∏ y ∈ (Finset.univ.erase (r406_base Q)).erase (r406_step Q),
    (((r406_pointSet m y).card : ℕ) : ℝ)

private theorem r406_wlaw {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P)) (_hwz : r406_base Q ≠ r406_step Q) :
    (((r406_pointSet m (r406_step Q)).card : ℕ) : ℝ) * ((P : ℕ) : ℝ)
      = ((Q : ℕ) : ℝ) := by
  by_cases hw : ∃ x : Fin 4 → ZMod P, zmodE (L := P) (L' := Q) x = r406_step Q
  · rw [r406_site_card_img m (r406_step Q) hw, r406_castDiv,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne P))]
  · rw [r406_site_card_free m (r406_step Q) hw]
    have hP1 : P = 1 := by
      by_contra hc
      exact hw ⟨r406_step P, r406_stepE (by
        have h0 : P ≠ 0 := NeZero.ne P
        omega)⟩
    rw [hP1, Nat.cast_one, mul_one]

private theorem r406_vt {Q : ℕ} [NeZero Q]
    (j : ((Fin 4 → ZMod Q) → ZMod Q)) :
    r406_agree j
      = ∑ v : ZMod Q,
          (if j (r406_base Q) = v then (1 : ℝ) else 0)
          * (if j (r406_step Q) = v then (1 : ℝ) else 0) := by
  by_cases h : j (r406_base Q) = j (r406_step Q)
  · simp only [r406_agree, h, ite_true]
    rw [Finset.sum_eq_single (j (r406_base Q))]
    · simp [h]
    · intro b _ hb
      have hne : j (r406_step Q) ≠ b := fun hc => hb (h.trans hc).symm
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · simp only [r406_agree, h, ite_false]
    symm
    apply Finset.sum_eq_zero
    intro v _
    by_cases hv : j (r406_base Q) = v
    · have hne : j (r406_step Q) ≠ v := fun hc => h (hv.trans hc.symm)
      simp [hv, hne]
    · simp [hv]

private def r406_diagF {Q : ℕ} (v : ZMod Q) (y : Fin 4 → ZMod Q) (u : ZMod Q) :
    ℝ :=
  if y = r406_base Q then (if u = v then (1 : ℝ) else 0)
  else if y = r406_step Q then (if u = v then (1 : ℝ) else 0)
  else 1

private theorem r406_diagF_z {Q : ℕ} (v u : ZMod Q) :
    r406_diagF v (r406_base Q) u = (if u = v then (1 : ℝ) else 0) := by
  simp [r406_diagF]

private theorem r406_diagF_w {Q : ℕ} (v u : ZMod Q)
    (hwz : r406_base Q ≠ r406_step Q) :
    r406_diagF v (r406_step Q) u = (if u = v then (1 : ℝ) else 0) := by
  simp [r406_diagF, Ne.symm hwz]

private theorem r406_diagF_rest {Q : ℕ} (v : ZMod Q) (y : Fin 4 → ZMod Q)
    (u : ZMod Q) (h1 : y ≠ r406_base Q) (h2 : y ≠ r406_step Q) :
    r406_diagF v y u = 1 := by
  simp [r406_diagF, h1, h2]

private theorem r406_z_mem {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P)) (v : ZMod Q) :
    v ∈ r406_pointSet m (r406_base Q) ↔ ZMod.cast v = m (r406_base P) := by
  have hx : ∃ x : Fin 4 → ZMod P, zmodE (L := P) (L' := Q) x = r406_base Q :=
    ⟨r406_base P, r406_baseE⟩
  have hch : Classical.choose hx = r406_base P :=
    r334_zmod_e_injective ((Classical.choose_spec hx).trans r406_baseE.symm)
  simp only [r406_pointSet, hx, dite_true, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hch]

private theorem r406_vt_mem {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P))
    (hAg : m (r406_base P) = m (r406_step P))
    (hwz : r406_base Q ≠ r406_step Q) (v : ZMod Q)
    (hv : v ∈ r406_pointSet m (r406_base Q)) :
    v ∈ r406_pointSet m (r406_step Q) := by
  by_cases hw : ∃ x : Fin 4 → ZMod P, zmodE (L := P) (L' := Q) x = r406_step Q
  · have h2P : 2 ≤ P := r406_w_img_pos hwz hw
    have hch : Classical.choose hw = r406_step P :=
      r334_zmod_e_injective
        ((Classical.choose_spec hw).trans (r406_stepE h2P).symm)
    simp only [r406_pointSet, hw, dite_true, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hch, (r406_z_mem m v).mp hv, hAg]
  · simp only [r406_pointSet, hw, dite_false]
    exact Finset.mem_univ v

private theorem r406_vt_empty {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P))
    (hAg : m (r406_base P) ≠ m (r406_step P))
    (_hwz : r406_base Q ≠ r406_step Q) (v : ZMod Q)
    (h1 : v ∈ r406_pointSet m (r406_base Q))
    (h2 : v ∈ r406_pointSet m (r406_step Q)) : False := by
  have hne : (m (r406_base P)).val ≠ (m (r406_step P)).val :=
    fun h => hAg (ZMod.val_injective P h)
  have h2P : 2 ≤ P := by
    have h1' := ZMod.val_lt (m (r406_base P))
    have h2' := ZMod.val_lt (m (r406_step P))
    omega
  have hw : ∃ x : Fin 4 → ZMod P, zmodE (L := P) (L' := Q) x = r406_step Q :=
    ⟨r406_step P, r406_stepE h2P⟩
  have hch : Classical.choose hw = r406_step P :=
    r334_zmod_e_injective
      ((Classical.choose_spec hw).trans (r406_stepE h2P).symm)
  have hc1 : ZMod.cast v = m (r406_base P) := (r406_z_mem m v).mp h1
  have hc2 : ZMod.cast v = m (r406_step P) := by
    simp only [r406_pointSet, hw, dite_true, Finset.mem_filter, Finset.mem_univ, true_and] at h2
    rw [hch] at h2
    exact h2
  exact hAg (hc1.symm.trans hc2)

private theorem r406_diag_sum {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P)) (hwz : r406_base Q ≠ r406_step Q) :
    ∑ j ∈ Fintype.piFinset (r406_pointSet (Q := Q) m), r406_agree j
      = if m (r406_base P) = m (r406_step P) then
          ((Q / P : ℕ) : ℝ) * r406_R' (Q := Q) m
        else 0 := by
  rw [Finset.sum_congr rfl (fun j _ => r406_vt j), Finset.sum_comm]
  have hB : ∀ v : ZMod Q,
      ∑ j ∈ Fintype.piFinset (r406_pointSet (Q := Q) m),
        (if j (r406_base Q) = v then (1 : ℝ) else 0)
          * (if j (r406_step Q) = v then (1 : ℝ) else 0)
      = r406_R' (Q := Q) m
        * ((if v ∈ r406_pointSet m (r406_base Q) then (1 : ℝ) else 0)
          * (if v ∈ r406_pointSet m (r406_step Q) then (1 : ℝ) else 0)) := by
    intro v
    have hA2 : ∀ j : ((Fin 4 → ZMod Q) → ZMod Q),
        (if j (r406_base Q) = v then (1 : ℝ) else 0)
          * (if j (r406_step Q) = v then (1 : ℝ) else 0)
        = ∏ y ∈ (Finset.univ : Finset (Fin 4 → ZMod Q)),
            r406_diagF v y (j y) := by
      intro j
      rw [r406_prod_split hwz (fun y => r406_diagF v y (j y)),
        r406_diagF_z v (j (r406_base Q)),
        r406_diagF_w v (j (r406_step Q)) hwz,
        Finset.prod_congr rfl (fun y hy => by
          rw [r406_diagF_rest v y (j y)
            ((Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1)
            ((Finset.mem_erase.mp hy).1)]),
        Finset.prod_const, one_pow, mul_one]
    rw [Finset.sum_congr rfl (fun j _ => hA2 j),
      ← Finset.prod_univ_sum (f := r406_diagF v),
      r406_prod_split hwz
        (fun y => ∑ u ∈ r406_pointSet m y, r406_diagF v y u)]
    have hz : ∑ u ∈ r406_pointSet m (r406_base Q),
        r406_diagF v (r406_base Q) u
        = (if v ∈ r406_pointSet m (r406_base Q) then (1 : ℝ) else 0) := by
      rw [Finset.sum_congr rfl (fun u _ => r406_diagF_z v u),
        Finset.sum_ite_eq']
    have hw : ∑ u ∈ r406_pointSet m (r406_step Q),
        r406_diagF v (r406_step Q) u
        = (if v ∈ r406_pointSet m (r406_step Q) then (1 : ℝ) else 0) := by
      rw [Finset.sum_congr rfl (fun u _ => r406_diagF_w v u hwz),
        Finset.sum_ite_eq']
    have hr : ∏ y ∈ (Finset.univ.erase (r406_base Q)).erase (r406_step Q),
        ∑ u ∈ r406_pointSet m y, r406_diagF v y u = r406_R' (Q := Q) m := by
      simp only [r406_R']
      rw [Finset.prod_congr rfl (fun y hy => by
        rw [Finset.sum_congr rfl (fun u _ =>
          r406_diagF_rest v y u
            ((Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1)
            ((Finset.mem_erase.mp hy).1)),
          Finset.sum_const, nsmul_eq_mul, mul_one])]
    rw [hz, hw, hr]
    ring
  rw [Finset.sum_congr rfl (fun v _ => hB v), ← Finset.mul_sum]
  by_cases hA : m (r406_base P) = m (r406_step P)
  · have hvtw := r406_vt_mem m hA hwz
    have hX : ∑ v : ZMod Q,
        ((if v ∈ r406_pointSet m (r406_base Q) then (1 : ℝ) else 0)
          * (if v ∈ r406_pointSet m (r406_step Q) then (1 : ℝ) else 0))
        = ((Q / P : ℕ) : ℝ) := by
      have hterm : ∀ v : ZMod Q,
          ((if v ∈ r406_pointSet m (r406_base Q) then (1 : ℝ) else 0)
            * (if v ∈ r406_pointSet m (r406_step Q) then (1 : ℝ) else 0))
          = (if v ∈ r406_pointSet m (r406_base Q) then (1 : ℝ) else 0) := by
        intro v
        by_cases hv : v ∈ r406_pointSet m (r406_base Q)
        · simp [hv, hvtw v hv]
        · simp [hv]
      rw [Finset.sum_congr rfl (fun v _ => hterm v)]
      rw [← Finset.sum_filter]
      have hfil : (Finset.univ.filter
          (fun v : ZMod Q => v ∈ r406_pointSet m (r406_base Q)))
          = r406_pointSet m (r406_base Q) := by
        ext v
        simp
      rw [hfil, Finset.sum_const, nsmul_eq_mul, mul_one,
        r406_site_card_img m (r406_base Q) ⟨r406_base P, r406_baseE⟩]
    rw [hX]
    simp [hA, mul_comm]
  · have hX : ∑ v : ZMod Q,
        ((if v ∈ r406_pointSet m (r406_base Q) then (1 : ℝ) else 0)
          * (if v ∈ r406_pointSet m (r406_step Q) then (1 : ℝ) else 0))
        = 0 := by
      apply Finset.sum_eq_zero
      intro v _
      by_cases h1 : v ∈ r406_pointSet m (r406_base Q)
      · by_cases h2 : v ∈ r406_pointSet m (r406_step Q)
        · exfalso
          exact r406_vt_empty m hA hwz v h1 h2
        · simp [h1, h2]
      · simp [h1]
    rw [hX]
    simp [hA]

theorem r406_fiber_sum (β k : ℝ) (hβ : β ≠ 0) (hk : 0 ≤ k)
    {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P)) :
    ∑ j ∈ Finset.univ.filter
        (fun j => r394_cfgProj (L := P) (L' := Q) j = m),
      Real.exp (-(β * r406_edgeV β k Q j))
    = r406_fiberConst P Q * Real.exp (-(β * r406_edgeV β k P m)) := by
  rw [Finset.sum_congr rfl (fun j _ => r406_boltzmann β k hβ hk j),
    r406_fiber_eq_pi m, r406_boltzmann β k hβ hk m]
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
    have hAgree : ∀ j : ((Fin 4 → ZMod 1) → ZMod 1), r406_agree j = 1 := by
      intro j
      simp [r406_agree, r406_base_step_one]
    simp only [hAgree]
    rw [Finset.sum_const, r406_pi_prod m,
      Finset.prod_eq_one (fun y _ => by
        by_cases hy : ∃ x : Fin 4 → ZMod 1, zmodE (L := 1) (L' := 1) x = y
        · rw [r406_site_card_img m y hy]; rfl
        · rw [r406_site_card_free m y hy]),
      one_nsmul]
    simp [r406_fiberConst]
  · have hQ2 : 2 ≤ Q := by
      have h0 : Q ≠ 0 := NeZero.ne Q
      omega
    have hwz : r406_base Q ≠ r406_step Q := by
      intro hc
      have hstep : (r406_step Q) (0 : Fin 4) = (1 : ZMod Q) := by
        simp [r406_step]
      have hcf : (0 : ZMod Q) = (1 : ZMod Q) := by
        have h := congrFun hc (0 : Fin 4)
        rw [hstep] at h
        exact h
      have : Fact (1 < Q) := ⟨by omega⟩
      have hval := congrArg (ZMod.val : ZMod Q → ℕ) hcf
      rw [ZMod.val_zero, ZMod.val_one] at hval
      omega
    rw [r406_diag_sum m hwz]
    by_cases hA : m (r406_base P) = m (r406_step P)
    · simp only [r406_agree, hA, ite_true]
      have hsplit : ((Fintype.piFinset (r406_pointSet (Q := Q) m)).card : ℝ)
          = ((Q / P : ℕ) : ℝ)
            * (((r406_pointSet m (r406_step Q)).card : ℕ) : ℝ)
            * r406_R' (Q := Q) m := by
        rw [r406_pi_prod m, Nat.cast_prod,
          r406_prod_split hwz
            (fun y => (((r406_pointSet m y).card : ℕ) : ℝ)),
          r406_site_card_img m (r406_base Q) ⟨r406_base P, r406_baseE⟩]
        rfl
      rw [← r406_pi_closedℝ m, hsplit, ← r406_wlaw m hwz]
      ring
    · simp only [r406_agree, hA, ite_false, mul_zero, add_zero, mul_one]
      exact r406_pi_closedℝ m

theorem r406_fiberRider_edge (β k : ℝ) (hβ : β ≠ 0) (hk : 0 ≤ k) :
    r402_FiberRider (r406_edgeV β k) β := by
  intro P Q _ _ _
  exact ⟨r406_fiberConst P Q, fun m => r406_fiber_sum β k hβ hk m⟩

/-! ### 5. The engine, one line per stone (R404 read through the edge) -/

theorem r406_sigmaRider_edge (β k : ℝ) (hβ : β ≠ 0) (hk : 0 ≤ k) :
    r402_SigmaRider (r406_edgeV β k) β :=
  r404_sigmaRider_gibbs (r406_edgeV β k) β (r406_fiberRider_edge β k hβ hk)

theorem r406_pmf_fiber_sum (β k : ℝ) (hβ : β ≠ 0) (hk : 0 ≤ k)
    {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P)) :
    (r393_pmf (r406_edgeV β k) β P) m
      = ∑ z ∈ Finset.univ.filter
          (fun z => r394_cfgProj (L := P) (L' := Q) z = m),
        (r393_pmf (r406_edgeV β k) β Q) z :=
  r404_pmf_fiber_sum (r406_edgeV β k) β (r406_fiberRider_edge β k hβ hk) m

theorem r406_mu_box_eq (β k : ℝ) (hβ : β ≠ 0) (hk : 0 ≤ k) {M : ℕ} [NeZero M]
    (s : Finset ((Fin 4 → ZMod M) → ZMod M)) :
    r402_mu (r406_edgeV β k) β (r401_box M s)
      = r400_cylMass (r406_edgeV β k) β s :=
  r404_mu_box_eq (r406_edgeV β k) β (r406_fiberRider_edge β k hβ hk) s

theorem r406_mu_cyl_eq (β k : ℝ) (hβ : β ≠ 0) (hk : 0 ≤ k) {L : ℕ} [NeZero L]
    (g : ((Fin 4 → ZMod L) → ZMod L)) :
    r402_mu (r406_edgeV β k) β (r398_cyl g) = r398_cylMass (r406_edgeV β k) β g :=
  r404_mu_cyl_eq (r406_edgeV β k) β (r406_fiberRider_edge β k hβ hk) g

theorem r406_mu_univ (β k : ℝ) (hβ : β ≠ 0) (hk : 0 ≤ k) :
    r402_mu (r406_edgeV β k) β (Set.univ : Set r397_Thread) = 1 :=
  r404_mu_univ (r406_edgeV β k) β (r406_fiberRider_edge β k hβ hk)

theorem r406_mu_unique (β k : ℝ) (hβ : β ≠ 0) (hk : 0 ≤ k)
    (ν : @Measure r397_Thread r402_sigmaPos)
    (hν : ∀ (M : ℕ) [NeZero M]
      (s : Finset ((Fin 4 → ZMod M) → ZMod M)),
      ν (r401_box M s) = r400_cylMass (r406_edgeV β k) β s) :
    ∀ A, @MeasurableSet r397_Thread r402_sigmaPos A →
      ν A = r402_mu (r406_edgeV β k) β A :=
  r404_mu_unique (r406_edgeV β k) β (r406_fiberRider_edge β k hβ hk) ν hν

/-! ### 6. Non-uniformity witnessed, uniformity re-derived -/

theorem r406_nonuniform (β k : ℝ) (hβ : β ≠ 0) (hk : 0 < k) :
    r406_edgeV β k 2 (fun _ => 0) ≠ r396_uniformV 2 (fun _ => 0) := by
  have hAg : r406_agree (fun _ => (0 : ZMod 2)) = 1 := by
    simp [r406_agree]
  have h2 : (0 : ℝ) < ((2 : ℕ) : ℝ) := by norm_num
  have hln : 0 < Real.log (1 + k * ((2 : ℕ) : ℝ)) :=
    Real.log_pos (by
      have hk2 : 0 < k * ((2 : ℕ) : ℝ) := mul_pos hk h2
      linarith)
  simp only [r396_uniformV, r406_edgeV, hAg, mul_one]
  exact mul_ne_zero (neg_ne_zero.mpr (one_div_ne_zero hβ)) (ne_of_gt hln)

theorem r406_uniform_of_zero (β : ℝ) (M : ℕ)
    (g : ((Fin 4 → ZMod M) → ZMod M)) :
    r406_edgeV β 0 M g = r396_uniformV M g := by
  simp [r406_edgeV, r396_uniformV, Real.log_one]

theorem r406_fiberRider_uniform_rederived (β : ℝ) (hβ : β ≠ 0) :
    r402_FiberRider r396_uniformV β := by
  have heq : r406_edgeV β 0 = r396_uniformV := by
    funext M g
    exact r406_uniform_of_zero β M g
  rw [← heq]
  exact r406_fiberRider_edge β 0 hβ (le_refl 0)

end GaugeCylinderEdge
end
