/-
  R410 — THE STACK STONE
  (THE SEVENTY-NINTH INFINITE-VOLUME STONE; 225TH MODULE.)

  1. THE STACK & WEIGHT LAW (§1): `r410_sumV`, `r410_boltzmann`.
  2. SITE GEOMETRY & INJECTIVITY (§2): `r410_site_inj`, `r410_agree_one`.
  3. LIFT MACHINERY & PI-FIBRE (§3–§4): `r410_lift_card`, `r410_siteE`,
     `r410_stack_card`, `r410_pi_closedℝ`.
  4. OPTION-INDEXED FUBINI & DOOR SUMS (§5–§10): `r410_vt`, `r410_W_sum`,
     `r410_door_eq`, `r410_sigma_sum`, `r410_hX`, `r410_g_sum`,
     `r410_doorSums`, `r410_rest_close`, `r410_sigma_close`.
  5. HEAD THEOREM, STACK RIDER & WITNESSES (§11–§12): `r410_fiber_sum`,
     `r410_StackRider`, `r410_stackRider_sum`, `r410_uniform_of_zero`,
     `r410_nonuniform`.

  Baseline: 1e4bfa6 (R409 GaugeCylinderSum green, 224/224, 0 warnings,
  12/12 notary clean). Target: 225/225.
-/

import YangMills.DualBook.GaugeCylinderSum
import Mathlib

noncomputable section
open scoped Classical ENNReal
namespace GaugeCylinderStack
open MeasureTheory GaugeThread CylinderZMod CylinderFraction GaugeCylinderMeasure
  GaugeCylinderMarginal GaugeCylinderFiber GaugeCylinderPremeasure
  GaugeCylinderAlgebra GaugeCylinderOuter GaugeCylinderCaratheodory
  GaugeCylinderGibbs GaugeCylinderPlaquette GaugeCylinderSum

/-! ### 1. The stack: sites, agreements, the action, the weight law -/

private def r410_site (M i kk : ℕ) : Fin 4 → ZMod M :=
  fun c => if c = 0 ∧ (kk = 1 ∨ kk = 3) then 1
    else if c = 1 ∧ 2 ≤ kk then 1
    else if c = 2 then ((i : ℕ) : ZMod M) else 0

private def r410_agree {M : ℕ} (i : ℕ) (g : ((Fin 4 → ZMod M) → ZMod M)) : ℝ :=
  if g (r410_site M i 0) = g (r410_site M i 1)
      ∧ g (r410_site M i 1) = g (r410_site M i 2)
      ∧ g (r410_site M i 2) = g (r410_site M i 3) then 1 else 0

def r410_sumV (β k : ℝ) (n M : ℕ) (g : ((Fin 4 → ZMod M) → ZMod M)) : ℝ :=
  -(1 / β) * Real.log (1 + k * ((M : ℕ) : ℝ) ^ 3)
    * ∑ i ∈ Finset.range n, r410_agree i g

private theorem r410_factor (k : ℝ) (hk : 0 ≤ k) {M : ℕ} [NeZero M]
    (i : ℕ) (g : ((Fin 4 → ZMod M) → ZMod M)) :
    Real.exp (Real.log (1 + k * ((M : ℕ) : ℝ) ^ 3) * r410_agree i g)
      = 1 + k * ((M : ℕ) : ℝ) ^ 3 * r410_agree i g := by
  have hM3 : 0 ≤ ((M : ℕ) : ℝ) ^ 3 := by positivity
  have hkm : 0 ≤ k * ((M : ℕ) : ℝ) ^ 3 := mul_nonneg hk hM3
  have hw : 0 < 1 + k * ((M : ℕ) : ℝ) ^ 3 := by linarith
  by_cases hA : g (r410_site M i 0) = g (r410_site M i 1)
      ∧ g (r410_site M i 1) = g (r410_site M i 2)
      ∧ g (r410_site M i 2) = g (r410_site M i 3)
  · simp [r410_agree, hA, Real.exp_log hw]
  · simp [r410_agree, hA]

theorem r410_boltzmann (β k : ℝ) (hβ : β ≠ 0) (hk : 0 ≤ k) (n : ℕ)
    {M : ℕ} [NeZero M] (g : ((Fin 4 → ZMod M) → ZMod M)) :
    Real.exp (-(β * r410_sumV β k n M g))
      = ∏ i ∈ Finset.range n, (1 + k * ((M : ℕ) : ℝ) ^ 3 * r410_agree i g) := by
  have hbb : β * (1 / β) = 1 := mul_div_cancel₀ 1 hβ
  have hV : -(β * r410_sumV β k n M g)
      = ∑ i ∈ Finset.range n,
          Real.log (1 + k * ((M : ℕ) : ℝ) ^ 3) * r410_agree i g := by
    simp only [r410_sumV]
    have hstep : -(β * (-(1 / β) * Real.log (1 + k * ((M : ℕ) : ℝ) ^ 3)
          * ∑ i ∈ Finset.range n, r410_agree i g))
        = (β * (1 / β))
          * (Real.log (1 + k * ((M : ℕ) : ℝ) ^ 3)
            * ∑ i ∈ Finset.range n, r410_agree i g) := by
      ring
    rw [hstep, hbb, one_mul, Finset.mul_sum]
  rw [hV, Real.exp_sum]
  exact Finset.prod_congr rfl (fun i _ => r410_factor k hk i g)

/-! ### 2. The coordinate reads, the collapsed level, the site injectivity -/

private theorem r410_site_zero (M i kk : ℕ) :
    (r410_site M i kk) (0 : Fin 4)
      = if kk = 1 ∨ kk = 3 then (1 : ZMod M) else 0 := by
  simp [r410_site]

private theorem r410_site_one (M i kk : ℕ) :
    (r410_site M i kk) (1 : Fin 4)
      = if 2 ≤ kk then (1 : ZMod M) else 0 := by
  simp [r410_site]

private theorem r410_site_two (M i kk : ℕ) :
    (r410_site M i kk) (2 : Fin 4) = ((i : ℕ) : ZMod M) := by
  simp [r410_site]

private theorem r410_zero_ne_one {M : ℕ} [NeZero M] (h2 : 2 ≤ M) :
    (0 : ZMod M) ≠ 1 := by
  intro hc
  have : Fact (1 < M) := ⟨by omega⟩
  have hval := congrArg (ZMod.val : ZMod M → ℕ) hc
  rw [ZMod.val_zero, ZMod.val_one] at hval
  omega

private theorem r410_ite01_iff {M : ℕ} [NeZero M] (h2 : 2 ≤ M)
    {p p' : Prop} [Decidable p] [Decidable p']
    (h : (if p then (1 : ZMod M) else 0)
      = (if p' then (1 : ZMod M) else 0)) : p ↔ p' := by
  have h01 : (0 : ZMod M) ≠ 1 := r410_zero_ne_one h2
  by_cases hp : p
  · by_cases hp' : p'
    · exact ⟨fun _ => hp', fun _ => hp⟩
    · simp only [hp, hp', ite_true, ite_false] at h
      exact absurd h (Ne.symm h01)
  · by_cases hp' : p'
    · simp only [hp, hp', ite_true, ite_false] at h
      exact absurd h h01
    · exact ⟨fun hpp => absurd hpp hp, fun hpp => absurd hpp hp'⟩

private theorem r410_site_inj {M : ℕ} [NeZero M] (h2 : 2 ≤ M)
    {i i' kk kk' : ℕ} (hi : i < M) (hi' : i' < M)
    (hkk : kk < 4) (hkk' : kk' < 4)
    (hE : r410_site M i kk = r410_site M i' kk') :
    i = i' ∧ kk = kk' := by
  have hc2 : ((i : ℕ) : ZMod M) = ((i' : ℕ) : ZMod M) := by
    have h := congrFun hE (2 : Fin 4)
    rw [r410_site_two, r410_site_two] at h
    exact h
  have hval : i % M = i' % M := by
    have hv := congrArg (ZMod.val : ZMod M → ℕ) hc2
    rw [ZMod.val_natCast, ZMod.val_natCast] at hv
    exact hv
  have hii : i = i' := by
    have h1 := Nat.mod_eq_of_lt hi
    have h2' := Nat.mod_eq_of_lt hi'
    omega
  have hc0 : (if kk = 1 ∨ kk = 3 then (1 : ZMod M) else 0)
      = (if kk' = 1 ∨ kk' = 3 then (1 : ZMod M) else 0) := by
    have h := congrFun hE (0 : Fin 4)
    rw [r410_site_zero, r410_site_zero] at h
    exact h
  have hc1 : (if 2 ≤ kk then (1 : ZMod M) else 0)
      = (if 2 ≤ kk' then (1 : ZMod M) else 0) := by
    have h := congrFun hE (1 : Fin 4)
    rw [r410_site_one, r410_site_one] at h
    exact h
  refine ⟨hii, ?_⟩
  subst hii
  have hb0 : (kk = 1 ∨ kk = 3) ↔ (kk' = 1 ∨ kk' = 3) :=
    r410_ite01_iff h2 hc0
  have hb1 : (2 ≤ kk) ↔ (2 ≤ kk') := r410_ite01_iff h2 hc1
  rcases hb0 with ⟨h0f, h0b⟩
  rcases hb1 with ⟨h1f, h1b⟩
  omega

private theorem r410_agree_one (i : ℕ) (m : ((Fin 4 → ZMod 1) → ZMod 1)) :
    r410_agree i m = 1 := by
  have h : m (r410_site 1 i 0) = m (r410_site 1 i 1)
      ∧ m (r410_site 1 i 1) = m (r410_site 1 i 2)
      ∧ m (r410_site 1 i 2) = m (r410_site 1 i 3) :=
    ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  simp [r410_agree, h]

/-! ### 3. The lift machinery (the one-point cards, the pi-fibre) -/

private def r410_liftSet {P Q : ℕ} [NeZero P] [NeZero Q] (a : ZMod P) :
    Finset (ZMod Q) :=
  Finset.univ.filter (fun v : ZMod Q => ZMod.cast v = a)

private theorem r410_lift_card {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (a : ZMod P) : (r410_liftSet (P := P) (Q := Q) a).card = Q / P := by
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

private def r410_pointSet {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P)) (y : Fin 4 → ZMod Q) :
    Finset (ZMod Q) :=
  if h : ∃ x : Fin 4 → ZMod P, zmodE (L := P) (L' := Q) x = y then
    Finset.univ.filter (fun v : ZMod Q => ZMod.cast v = m (Classical.choose h))
  else Finset.univ

private theorem r410_fiber_eq_pi {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P)) :
    (Finset.univ.filter
        (fun k : ((Fin 4 → ZMod Q) → ZMod Q) =>
          r394_cfgProj (L := P) (L' := Q) k = m))
      = Fintype.piFinset (r410_pointSet (Q := Q) m) := by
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
      simp only [r410_pointSet, hx, dite_true]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcast⟩
    · simp only [r410_pointSet, hx, dite_false]
      exact Finset.mem_univ _
  · intro hk
    funext x
    have hx : ∃ x' : Fin 4 → ZMod P,
        zmodE (L := P) (L' := Q) x' = zmodE (L := P) (L' := Q) x := ⟨x, rfl⟩
    have hmem := hk (zmodE x)
    simp only [r410_pointSet, hx, dite_true] at hmem
    have hcast : ZMod.cast (k (zmodE x)) = m (Classical.choose hx) :=
      (Finset.mem_filter.mp hmem).2
    have hxe : Classical.choose hx = x :=
      r334_zmod_e_injective (Classical.choose_spec hx)
    rw [hxe] at hcast
    exact hcast

private theorem r410_site_card_img {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P)) (y : Fin 4 → ZMod Q)
    (hy : ∃ x : Fin 4 → ZMod P, zmodE (L := P) (L' := Q) x = y) :
    (r410_pointSet m y).card = Q / P := by
  simp only [r410_pointSet, hy, dite_true]
  exact r410_lift_card (P := P) (Q := Q) (m (Classical.choose hy))

private theorem r410_site_card_free {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P)) (y : Fin 4 → ZMod Q)
    (hy : ¬∃ x : Fin 4 → ZMod P, zmodE (L := P) (L' := Q) x = y) :
    (r410_pointSet m y).card = Q := by
  simp only [r410_pointSet, hy, dite_false]
  rw [Finset.card_univ, ZMod.card]

private theorem r410_pi_prod {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P)) :
    (Fintype.piFinset (r410_pointSet (Q := Q) m)).card
      = ∏ y : Fin 4 → ZMod Q, (r410_pointSet m y).card := by
  have h := Finset.prod_univ_sum (t := r410_pointSet (Q := Q) m)
    (f := fun (_y : Fin 4 → ZMod Q) (_u : ZMod Q) => (1 : ℕ))
  rw [Finset.prod_congr rfl (fun y _ => by
    rw [Finset.sum_const, Nat.nsmul_eq_mul, mul_one])] at h
  rw [Finset.sum_congr rfl (fun _ _ => by
    rw [Finset.prod_const, one_pow])] at h
  rw [Finset.sum_const, Nat.nsmul_eq_mul, mul_one] at h
  exact h.symm

private theorem r410_castDiv {P Q : ℕ} [NeZero P] [Fact (P ∣ Q)] :
    ((Q / P : ℕ) : ℝ) = ((Q : ℕ) : ℝ) / ((P : ℕ) : ℝ) := by
  rw [eq_div_iff (Nat.cast_ne_zero.mpr (NeZero.ne P))]
  have h : (Q / P) * P = Q := by
    rw [Nat.mul_comm]
    exact Nat.mul_div_cancel' Fact.out
  exact_mod_cast h

/-! ### 4. The stack's own geometry: the embedding, the cards -/

private theorem r410_siteE {P Q : ℕ} [NeZero P] [NeZero Q] (h2P : 2 ≤ P)
    {i : ℕ} (hi : i < P) (kk : ℕ) :
    zmodE (L := P) (L' := Q) (r410_site P i kk) = r410_site Q i kk := by
  funext c
  have : Fact (1 < P) := ⟨by omega⟩
  have h1v : ((1 : ZMod P).val : ℕ) = 1 := ZMod.val_one P
  by_cases hc0 : c = (0 : Fin 4)
  · by_cases hkb : kk = 1 ∨ kk = 3
    · simp [zmodE, r410_site, hc0, hkb, h1v]
    · simp [zmodE, r410_site, hc0, hkb]
  · by_cases hc1 : c = (1 : Fin 4)
    · by_cases hk2 : 2 ≤ kk
      · simp [zmodE, r410_site, hc1, hk2, h1v]
      · simp [zmodE, r410_site, hc1, hk2]
    · by_cases hc2 : c = (2 : Fin 4)
      · have hval : (((i : ℕ) : ZMod P).val : ℕ) = i := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hi]
        simp [zmodE, r410_site, hc2, hval]
      · simp [zmodE, r410_site, hc0, hc1, hc2]

private theorem r410_stack_card {P Q n : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (hnp : n ≤ P) (m : ((Fin 4 → ZMod P) → ZMod P)) (i kk : ℕ) (hi : i < n) :
    (((r410_pointSet (Q := Q) m (r410_site Q i kk)).card : ℕ) : ℝ)
      = ((Q / P : ℕ) : ℝ) := by
  by_cases hw : ∃ x : Fin 4 → ZMod P,
      zmodE (L := P) (L' := Q) x = r410_site Q i kk
  · rw [r410_site_card_img m _ hw]
  · rw [r410_site_card_free m _ hw]
    have hP1 : P = 1 := by
      by_contra hc
      have h2 : 2 ≤ P := by have h0 : P ≠ 0 := NeZero.ne P; omega
      exact hw ⟨r410_site P i kk,
        r410_siteE h2 (Nat.lt_of_lt_of_le hi hnp) kk⟩
    rw [hP1, Nat.div_one]

private theorem r410_pi_closedℝ {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P)) :
    ((Fintype.piFinset (r410_pointSet (Q := Q) m)).card : ℝ)
      = r408_fiberConst P Q := by
  rw [r410_pi_prod m, Nat.cast_prod]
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
  have h1 : ∏ y ∈ img, ((r410_pointSet m y).card : ℝ)
      = ((Q / P : ℕ) : ℝ) ^ (P ^ 4) := by
    rw [himg, Finset.prod_image (fun x _ y _ hxy => r334_zmod_e_injective hxy)]
    rw [Finset.prod_congr rfl (fun x _ => by
      rw [r410_site_card_img m (zmodE (L := P) (L' := Q) x) ⟨x, rfl⟩])]
    rw [Finset.prod_const, Finset.card_univ, r335_torus_card]
  have h2 : ∏ y ∈ Finset.univ \ img, ((r410_pointSet m y).card : ℝ)
      = ((Q : ℕ) : ℝ) ^ (Q ^ 4 - P ^ 4) := by
    rw [Finset.prod_congr rfl (fun y hy => by
      have hy' : y ∉ img := (Finset.mem_sdiff.mp hy).2
      have hnex : ¬∃ x : Fin 4 → ZMod P, zmodE (L := P) (L' := Q) x = y := by
        rintro ⟨x, hx⟩
        exact hy' (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, hx⟩)
      rw [r410_site_card_free m y hnex])]
    rw [Finset.prod_const, hsdcard]
  rw [← hun, Finset.prod_union hdisj, h1, h2, r408_fiberConst]

/-! ### 5. The v-restructure and the option machinery -/

private theorem r410_vt {Q : ℕ} [NeZero Q] (i : ℕ)
    (j : ((Fin 4 → ZMod Q) → ZMod Q)) :
    r410_agree i j
      = ∑ v : ZMod Q,
          (if j (r410_site Q i 0) = v then (1 : ℝ) else 0)
          * (if j (r410_site Q i 1) = v then (1 : ℝ) else 0)
          * (if j (r410_site Q i 2) = v then (1 : ℝ) else 0)
          * (if j (r410_site Q i 3) = v then (1 : ℝ) else 0) := by
  by_cases h : j (r410_site Q i 0) = j (r410_site Q i 1)
        ∧ j (r410_site Q i 1) = j (r410_site Q i 2)
        ∧ j (r410_site Q i 2) = j (r410_site Q i 3)
  · simp only [r410_agree, h, and_self, ite_true]
    rw [Finset.sum_eq_single (j (r410_site Q i 3))]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · simp only [r410_agree, h, ite_false]
    symm
    apply Finset.sum_eq_zero
    intro v _
    by_cases h1 : j (r410_site Q i 0) = v
    · by_cases h2 : j (r410_site Q i 1) = v
      · by_cases h3 : j (r410_site Q i 2) = v
        · by_cases h4 : j (r410_site Q i 3) = v
          · exact absurd ⟨h1.trans h2.symm, h2.trans h3.symm, h3.trans h4.symm⟩ h
          · simp [h1, h2, h3, h4]
        · simp [h1, h2, h3]
      · simp [h1, h2]
    · simp [h1]

private def r410_opts {Q : ℕ} [NeZero Q] : Finset (Option (ZMod Q)) :=
  insert none (Finset.univ.image Option.some)

private def r410_W (k : ℝ) {Q : ℕ} (i : ℕ) (o : Option (ZMod Q))
    (j : ((Fin 4 → ZMod Q) → ZMod Q)) : ℝ :=
  (match o with | none => 1 | some _ => k * ((Q : ℕ) : ℝ) ^ 3)
  * (match o with
     | none => 1
     | some v => (if j (r410_site Q i 0) = v then (1 : ℝ) else 0)
       * (if j (r410_site Q i 1) = v then (1 : ℝ) else 0)
       * (if j (r410_site Q i 2) = v then (1 : ℝ) else 0)
       * (if j (r410_site Q i 3) = v then (1 : ℝ) else 0))

private theorem r410_W_sum (k : ℝ) {Q : ℕ} [NeZero Q] (i : ℕ)
    (j : ((Fin 4 → ZMod Q) → ZMod Q)) :
    ∑ o ∈ r410_opts (Q := Q), r410_W k i o j
      = 1 + k * ((Q : ℕ) : ℝ) ^ 3 * r410_agree i j := by
  have hnone : none ∉ Finset.univ.image (Option.some : ZMod Q → Option (ZMod Q)) := by
    intro h
    obtain ⟨_, _, hv⟩ := Finset.mem_image.mp h
    cases hv
  rw [r410_opts, Finset.sum_insert hnone,
    Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
  have hnoneW : r410_W k i none j = 1 := by simp [r410_W]
  rw [hnoneW, r410_vt i j, Finset.mul_sum]
  rfl

private def r410_doorF {Q : ℕ} (n : ℕ) (σ : Fin n → Option (ZMod Q))
    (y : Fin 4 → ZMod Q) (u : ZMod Q) : ℝ :=
  ∏ i ∈ (Finset.univ : Finset (Fin n)).filter
    (fun i => y = r410_site Q i.1 0 ∨ y = r410_site Q i.1 1
      ∨ y = r410_site Q i.1 2 ∨ y = r410_site Q i.1 3),
    (match σ i with
      | none => 1
      | some v => if u = v then (1 : ℝ) else 0)

private theorem r410_doorF_site {Q : ℕ} [NeZero Q] (h2Q : 2 ≤ Q) (n : ℕ)
    (hnq : n ≤ Q) (σ : Fin n → Option (ZMod Q)) (i : Fin n) (kk : ℕ)
    (hkk : kk < 4) (u : ZMod Q) :
    r410_doorF n σ (r410_site Q i.1 kk) u
      = match σ i with
        | none => 1
        | some v => if u = v then (1 : ℝ) else 0 := by
  have hmem : i ∈ (Finset.univ : Finset (Fin n)).filter
      (fun i' => (r410_site Q i.1 kk) = r410_site Q i'.1 0
        ∨ (r410_site Q i.1 kk) = r410_site Q i'.1 1
        ∨ (r410_site Q i.1 kk) = r410_site Q i'.1 2
        ∨ (r410_site Q i.1 kk) = r410_site Q i'.1 3) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases (by omega : kk = 0 ∨ kk = 1 ∨ kk = 2 ∨ kk = 3) with h0 | h1 | h2 | h3
    · rw [h0]; exact Or.inl rfl
    · rw [h1]; exact Or.inr (Or.inl rfl)
    · rw [h2]; exact Or.inr (Or.inr (Or.inl rfl))
    · rw [h3]; exact Or.inr (Or.inr (Or.inr rfl))
  unfold r410_doorF
  refine Finset.prod_eq_single i ?_ (fun h => absurd hmem h)
  intro b hb hne
  have hbdisj := (Finset.mem_filter.mp hb).2
  have hiQ : i.1 < Q := Nat.lt_of_lt_of_le i.2 hnq
  have hbQ : b.1 < Q := Nat.lt_of_lt_of_le b.2 hnq
  have hne' : b.1 ≠ i.1 := fun h => hne (Fin.ext h)
  rcases hbdisj with h | h | h | h
  · exact absurd (r410_site_inj h2Q hbQ hiQ (by omega) hkk h.symm).1 hne'
  · exact absurd (r410_site_inj h2Q hbQ hiQ (by omega) hkk h.symm).1 hne'
  · exact absurd (r410_site_inj h2Q hbQ hiQ (by omega) hkk h.symm).1 hne'
  · exact absurd (r410_site_inj h2Q hbQ hiQ (by omega) hkk h.symm).1 hne'

private theorem r410_doorF_out {Q : ℕ} (n : ℕ) (σ : Fin n → Option (ZMod Q))
    (y : Fin 4 → ZMod Q) (u : ZMod Q)
    (hy : ∀ i : Fin n, ∀ kk ∈ Finset.range 4, r410_site Q i.1 kk ≠ y) :
    r410_doorF n σ y u = 1 := by
  unfold r410_doorF
  have hfil : (Finset.univ : Finset (Fin n)).filter
      (fun i => y = r410_site Q i.1 0 ∨ y = r410_site Q i.1 1
        ∨ y = r410_site Q i.1 2 ∨ y = r410_site Q i.1 3) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro i _ hdisj
    rcases hdisj with h | h | h | h
    · exact hy i 0 (by simp) h.symm
    · exact hy i 1 (by simp) h.symm
    · exact hy i 2 (by simp) h.symm
    · exact hy i 3 (by simp) h.symm
  rw [hfil, Finset.prod_empty]

/-! ### 6. The disjointness product split: the per-site door -/

private def r410_E {Q : ℕ} (n : ℕ) : Finset (Fin 4 → ZMod Q) :=
  ((Finset.univ : Finset (Fin n)) ×ˢ Finset.range 4).image
    (fun p => r410_site Q p.1.1 p.2)

private theorem r410_E_inj {Q : ℕ} [NeZero Q] (h2Q : 2 ≤ Q) (n : ℕ) (hnq : n ≤ Q)
    (p p' : Fin n × ℕ)
    (hp : p ∈ (Finset.univ : Finset (Fin n)) ×ˢ Finset.range 4)
    (hp' : p' ∈ (Finset.univ : Finset (Fin n)) ×ˢ Finset.range 4)
    (hE : r410_site Q p.1.1 p.2 = r410_site Q p'.1.1 p'.2) : p = p' := by
  have h2 := Finset.mem_range.mp (Finset.mem_product.mp hp).2
  have h2' := Finset.mem_range.mp (Finset.mem_product.mp hp').2
  have hinj := r410_site_inj h2Q
    (Nat.lt_of_lt_of_le p.1.2 hnq) (Nat.lt_of_lt_of_le p'.1.2 hnq) h2 h2' hE
  exact Prod.ext (Fin.ext hinj.1) hinj.2

private theorem r410_door_eq {Q : ℕ} [NeZero Q] (k : ℝ) (h2Q : 2 ≤ Q) (n : ℕ)
    (hnq : n ≤ Q) (σ : Fin n → Option (ZMod Q))
    (j : ((Fin 4 → ZMod Q) → ZMod Q)) :
    ∏ i : Fin n, r410_W k i.1 (σ i) j
      = (∏ i : Fin n,
          (match σ i with | none => (1 : ℝ) | some _ => k * ((Q : ℕ) : ℝ) ^ 3))
        * ∏ y : Fin 4 → ZMod Q, r410_doorF n σ y (j y) := by
  have hL : ∏ i : Fin n, r410_W k i.1 (σ i) j
      = (∏ i : Fin n,
          (match σ i with | none => (1 : ℝ) | some _ => k * ((Q : ℕ) : ℝ) ^ 3))
        * (∏ i : Fin n,
          (match σ i with
            | none => (1 : ℝ)
            | some v => (if j (r410_site Q i.1 0) = v then (1 : ℝ) else 0)
              * (if j (r410_site Q i.1 1) = v then (1 : ℝ) else 0)
              * (if j (r410_site Q i.1 2) = v then (1 : ℝ) else 0)
              * (if j (r410_site Q i.1 3) = v then (1 : ℝ) else 0))) := by
    unfold r410_W
    exact Finset.prod_mul_distrib
  have hR : ∏ y : Fin 4 → ZMod Q, r410_doorF n σ y (j y)
      = ∏ i : Fin n,
          (match σ i with
            | none => (1 : ℝ)
            | some v => (if j (r410_site Q i.1 0) = v then (1 : ℝ) else 0)
              * (if j (r410_site Q i.1 1) = v then (1 : ℝ) else 0)
              * (if j (r410_site Q i.1 2) = v then (1 : ℝ) else 0)
              * (if j (r410_site Q i.1 3) = v then (1 : ℝ) else 0)) := by
    rw [← Finset.prod_sdiff (Finset.subset_univ (r410_E (Q := Q) n))]
    have hout : ∏ y ∈ Finset.univ \ r410_E (Q := Q) n,
        r410_doorF n σ y (j y) = 1 := by
      rw [Finset.prod_congr rfl (fun y hy => r410_doorF_out n σ y (j y)
        (fun i kk hkk hcon => by
          have hy' : y ∉ r410_E (Q := Q) n := (Finset.mem_sdiff.mp hy).2
          simp only [r410_E] at hy'
          exact hy' (Finset.mem_image.mpr ⟨(i, kk),
            Finset.mem_product.mpr ⟨Finset.mem_univ _, hkk⟩, hcon⟩))),
        Finset.prod_const, one_pow]
    rw [hout, one_mul, r410_E,
      Finset.prod_image (fun p hp p' hp' hpp => r410_E_inj h2Q n hnq p p' hp hp' hpp),
      Finset.prod_product]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [Finset.prod_congr rfl (fun kk hkk =>
      r410_doorF_site h2Q n hnq σ i kk (Finset.mem_range.mp hkk) _)]
    rcases σ i with _ | v
    · simp
    · simp [Finset.prod_range_succ]
  rw [hL, hR]

private theorem r410_sigma_sum {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (k : ℝ) (h2Q : 2 ≤ Q) (n : ℕ) (hnq : n ≤ Q)
    (σ : Fin n → Option (ZMod Q)) (m : ((Fin 4 → ZMod P) → ZMod P)) :
    ∑ j ∈ Fintype.piFinset (r410_pointSet (Q := Q) m),
        ∏ i : Fin n, r410_W k i.1 (σ i) j
      = (∏ i : Fin n,
          (match σ i with | none => (1 : ℝ) | some _ => k * ((Q : ℕ) : ℝ) ^ 3))
        * ∏ y : Fin 4 → ZMod Q,
            ∑ u ∈ r410_pointSet (Q := Q) m y, r410_doorF n σ y u := by
  rw [Finset.sum_congr rfl (fun j _ => r410_door_eq k h2Q n hnq σ j),
    ← Finset.mul_sum, ← Finset.prod_univ_sum (f := r410_doorF n σ)]

/-! ### 7. The membership laws and the hX count -/

private theorem r410_origin_emb {Q : ℕ} [NeZero Q] (i : ℕ) (hi : i < 1) :
    zmodE (L := 1) (L' := Q) (r410_site 1 i 0) = r410_site Q i 0 := by
  have hi0 : i = 0 := Nat.lt_one_iff.mp hi
  subst hi0
  funext c
  simp [zmodE, r410_site]

private theorem r410_z_mem0 {P Q n : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (hnp : n ≤ P) (m : ((Fin 4 → ZMod P) → ZMod P)) (i : ℕ) (hi : i < n)
    (v : ZMod Q) (hv : v ∈ r410_pointSet (Q := Q) m (r410_site Q i 0)) :
    ZMod.cast v = m (r410_site P i 0) := by
  by_cases hw0 : ∃ x : Fin 4 → ZMod P,
      zmodE (L := P) (L' := Q) x = r410_site Q i 0
  · by_cases h2P : 2 ≤ P
    · have hiP : i < P := Nat.lt_of_lt_of_le hi hnp
      have hch : Classical.choose hw0 = r410_site P i 0 :=
        r334_zmod_e_injective
          ((Classical.choose_spec hw0).trans (r410_siteE h2P hiP 0).symm)
      simp only [r410_pointSet, hw0, dite_true,
        Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rw [hch] at hv
      exact hv
    · have hP1 : P = 1 := by have h0 : P ≠ 0 := NeZero.ne P; omega
      subst hP1
      have hch : Classical.choose hw0 = r410_site 1 i 0 :=
        funext fun _ => Subsingleton.elim _ _
      simp only [r410_pointSet, hw0, dite_true,
        Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rw [hch] at hv
      exact hv
  · exact absurd (by
      by_cases h2P : 2 ≤ P
      · exact ⟨r410_site P i 0,
          r410_siteE h2P (Nat.lt_of_lt_of_le hi hnp) 0⟩
      · have hP1 : P = 1 := by have h0 : P ≠ 0 := NeZero.ne P; omega
        subst hP1
        exact ⟨r410_site 1 i 0, r410_origin_emb i (Nat.lt_of_lt_of_le hi hnp)⟩) hw0

private theorem r410_vt_mem {P Q n : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (hnp : n ≤ P) (m : ((Fin 4 → ZMod P) → ZMod P)) (i kk : ℕ) (hi : i < n)
    (hAg : m (r410_site P i 0) = m (r410_site P i kk)) (v : ZMod Q)
    (hv : v ∈ r410_pointSet (Q := Q) m (r410_site Q i 0)) :
    v ∈ r410_pointSet (Q := Q) m (r410_site Q i kk) := by
  by_cases h2P : 2 ≤ P
  · have hiP : i < P := Nat.lt_of_lt_of_le hi hnp
    have hw : ∃ x : Fin 4 → ZMod P,
        zmodE (L := P) (L' := Q) x = r410_site Q i kk :=
      ⟨r410_site P i kk, r410_siteE h2P hiP kk⟩
    have hch : Classical.choose hw = r410_site P i kk :=
      r334_zmod_e_injective
        ((Classical.choose_spec hw).trans (r410_siteE h2P hiP kk).symm)
    simp only [r410_pointSet, hw, dite_true,
      Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hch, r410_z_mem0 hnp m i hi v hv, hAg]
  · have hP1 : P = 1 := by have h0 : P ≠ 0 := NeZero.ne P; omega
    subst hP1
    by_cases hw : ∃ x : Fin 4 → ZMod 1,
        zmodE (L := 1) (L' := Q) x = r410_site Q i kk
    · simp only [r410_pointSet, hw, dite_true,
        Finset.mem_filter, Finset.mem_univ, true_and]
      exact Subsingleton.elim _ _
    · simp only [r410_pointSet, hw, dite_false]
      exact Finset.mem_univ v

private theorem r410_hmem {P Q n : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (hnp : n ≤ P) (m : ((Fin 4 → ZMod P) → ZMod P)) (i : ℕ) (hi : i < n)
    (hA : m (r410_site P i 0) = m (r410_site P i 1)
      ∧ m (r410_site P i 1) = m (r410_site P i 2)
      ∧ m (r410_site P i 2) = m (r410_site P i 3)) (v : ZMod Q) :
    (if v ∈ r410_pointSet (Q := Q) m (r410_site Q i 0) then (1 : ℝ) else 0)
      * (if v ∈ r410_pointSet (Q := Q) m (r410_site Q i 1) then (1 : ℝ) else 0)
      * (if v ∈ r410_pointSet (Q := Q) m (r410_site Q i 2) then (1 : ℝ) else 0)
      * (if v ∈ r410_pointSet (Q := Q) m (r410_site Q i 3) then (1 : ℝ) else 0)
    = (if v ∈ r410_pointSet (Q := Q) m (r410_site Q i 0) then (1 : ℝ) else 0) := by
  have hmem1 := r410_vt_mem hnp m i 1 hi hA.1 v
  have hmem2 := r410_vt_mem hnp m i 2 hi (hA.1.trans hA.2.1) v
  have hmem3 := r410_vt_mem hnp m i 3 hi ((hA.1.trans hA.2.1).trans hA.2.2) v
  by_cases hv : v ∈ r410_pointSet (Q := Q) m (r410_site Q i 0)
  · simp [hv, hmem1 hv, hmem2 hv, hmem3 hv]
  · simp [hv]

private theorem r410_hzero {P Q n : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (hnp : n ≤ P) (m : ((Fin 4 → ZMod P) → ZMod P)) (i : ℕ) (hi : i < n)
    (hA : ¬(m (r410_site P i 0) = m (r410_site P i 1)
      ∧ m (r410_site P i 1) = m (r410_site P i 2)
      ∧ m (r410_site P i 2) = m (r410_site P i 3))) (v : ZMod Q) :
    (if v ∈ r410_pointSet (Q := Q) m (r410_site Q i 0) then (1 : ℝ) else 0)
      * (if v ∈ r410_pointSet (Q := Q) m (r410_site Q i 1) then (1 : ℝ) else 0)
      * (if v ∈ r410_pointSet (Q := Q) m (r410_site Q i 2) then (1 : ℝ) else 0)
      * (if v ∈ r410_pointSet (Q := Q) m (r410_site Q i 3) then (1 : ℝ) else 0)
    = 0 := by
  have h2P : 2 ≤ P := by
    by_contra hc
    have hP1 : P = 1 := by have h0 : P ≠ 0 := NeZero.ne P; omega
    subst hP1
    exact hA ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  have hiP : i < P := Nat.lt_of_lt_of_le hi hnp
  have hread : ∀ kk : ℕ, v ∈ r410_pointSet (Q := Q) m (r410_site Q i kk)
      → ZMod.cast v = m (r410_site P i kk) := by
    intro kk hv
    have hw : ∃ x : Fin 4 → ZMod P,
        zmodE (L := P) (L' := Q) x = r410_site Q i kk :=
      ⟨r410_site P i kk, r410_siteE h2P hiP kk⟩
    have hch : Classical.choose hw = r410_site P i kk :=
      r334_zmod_e_injective
        ((Classical.choose_spec hw).trans (r410_siteE h2P hiP kk).symm)
    simp only [r410_pointSet, hw, dite_true,
      Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rw [hch] at hv
    exact hv
  by_cases h1 : v ∈ r410_pointSet (Q := Q) m (r410_site Q i 0)
  · by_cases h2 : v ∈ r410_pointSet (Q := Q) m (r410_site Q i 1)
    · by_cases h3 : v ∈ r410_pointSet (Q := Q) m (r410_site Q i 2)
      · by_cases h4 : v ∈ r410_pointSet (Q := Q) m (r410_site Q i 3)
        · exact absurd ⟨(hread 0 h1).symm.trans (hread 1 h2),
            (hread 1 h2).symm.trans (hread 2 h3),
            (hread 2 h3).symm.trans (hread 3 h4)⟩ hA
        · simp [h1, h2, h3, h4]
      · simp [h1, h2, h3]
    · simp [h1, h2]
  · simp [h1]

private theorem r410_hX {P Q n : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (hnp : n ≤ P) (m : ((Fin 4 → ZMod P) → ZMod P)) (i : ℕ) (hi : i < n) :
    ∑ v : ZMod Q,
      (if v ∈ r410_pointSet (Q := Q) m (r410_site Q i 0) then (1 : ℝ) else 0)
      * (if v ∈ r410_pointSet (Q := Q) m (r410_site Q i 1) then (1 : ℝ) else 0)
      * (if v ∈ r410_pointSet (Q := Q) m (r410_site Q i 2) then (1 : ℝ) else 0)
      * (if v ∈ r410_pointSet (Q := Q) m (r410_site Q i 3) then (1 : ℝ) else 0)
    = ((Q / P : ℕ) : ℝ) * r410_agree i m := by
  by_cases hA : m (r410_site P i 0) = m (r410_site P i 1)
      ∧ m (r410_site P i 1) = m (r410_site P i 2)
      ∧ m (r410_site P i 2) = m (r410_site P i 3)
  · rw [Finset.sum_congr rfl (fun v _ => r410_hmem hnp m i hi hA v),
      ← Finset.sum_filter]
    have hfil : (Finset.univ.filter
        (fun v : ZMod Q => v ∈ r410_pointSet (Q := Q) m (r410_site Q i 0)))
        = r410_pointSet (Q := Q) m (r410_site Q i 0) := by
      ext v; simp
    rw [hfil, Finset.sum_const, nsmul_eq_mul, mul_one,
      r410_stack_card hnp m i 0 hi]
    simp [r410_agree, hA]
  · rw [Finset.sum_eq_zero (fun v _ => r410_hzero hnp m i hi hA v)]
    simp [r410_agree, hA]

/-! ### 8. The block function and its option sum -/

private def r410_g (k : ℝ) {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P)) (i : ℕ) (o : Option (ZMod Q)) : ℝ :=
  (match o with | none => (1 : ℝ) | some _ => k * ((Q : ℕ) : ℝ) ^ 3)
  * (match o with
     | none => ((Q / P : ℕ) : ℝ) ^ 4
     | some v => (if v ∈ r410_pointSet (Q := Q) m (r410_site Q i 0)
          then (1 : ℝ) else 0)
       * (if v ∈ r410_pointSet (Q := Q) m (r410_site Q i 1)
          then (1 : ℝ) else 0)
       * (if v ∈ r410_pointSet (Q := Q) m (r410_site Q i 2)
          then (1 : ℝ) else 0)
       * (if v ∈ r410_pointSet (Q := Q) m (r410_site Q i 3)
          then (1 : ℝ) else 0))

private theorem r410_g_sum {P Q n : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (hnp : n ≤ P) (k : ℝ) (m : ((Fin 4 → ZMod P) → ZMod P)) (i : ℕ) (hi : i < n) :
    ∑ o ∈ r410_opts (Q := Q), r410_g k m i o
      = ((Q / P : ℕ) : ℝ) ^ 4
        * (1 + k * ((P : ℕ) : ℝ) ^ 3 * r410_agree i m) := by
  have hnone : none ∉ Finset.univ.image
      (Option.some : ZMod Q → Option (ZMod Q)) := by
    intro h
    obtain ⟨_, _, hv⟩ := Finset.mem_image.mp h
    cases hv
  rw [r410_opts, Finset.sum_insert hnone,
    Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
  have hnoneG : r410_g (Q := Q) k m i none = ((Q / P : ℕ) : ℝ) ^ 4 := by simp [r410_g]
  have hsomeG : ∑ v : ZMod Q, r410_g k m i (some v)
      = k * ((Q : ℕ) : ℝ) ^ 3 * (((Q / P : ℕ) : ℝ) * r410_agree i m) := by
    rw [← r410_hX (Q := Q) hnp m i hi, Finset.mul_sum]
    rfl
  rw [hnoneG, hsomeG]
  have hPx : ((P : ℕ) : ℝ) * ((Q / P : ℕ) : ℝ) = ((Q : ℕ) : ℝ) := by
    rw [r410_castDiv (P := P) (Q := Q),
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne P))]
  rw [← hPx]
  ring

/-! ### 9. The per-site door sums and the doorSums product -/

private theorem r410_site_sum_none {P Q n : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (h2Q : 2 ≤ Q) (hnq : n ≤ Q) (hnp : n ≤ P)
    (m : ((Fin 4 → ZMod P) → ZMod P)) (σ : Fin n → Option (ZMod Q))
    (i : Fin n) (kk : ℕ) (hkk : kk < 4) (hσ : σ i = none) :
    ∑ u ∈ r410_pointSet (Q := Q) m (r410_site Q i.1 kk),
        r410_doorF n σ (r410_site Q i.1 kk) u
      = ((Q / P : ℕ) : ℝ) := by
  rw [Finset.sum_congr rfl (fun u _ => by
    rw [r410_doorF_site h2Q n hnq σ i kk hkk u, hσ]),
    Finset.sum_const, nsmul_eq_mul, mul_one, r410_stack_card hnp m i.1 kk i.2]

private theorem r410_site_sum_some {P Q n : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (h2Q : 2 ≤ Q) (hnq : n ≤ Q)
    (m : ((Fin 4 → ZMod P) → ZMod P)) (σ : Fin n → Option (ZMod Q))
    (i : Fin n) (kk : ℕ) (hkk : kk < 4) (v : ZMod Q)
    (hσ : σ i = some v) :
    ∑ u ∈ r410_pointSet (Q := Q) m (r410_site Q i.1 kk),
        r410_doorF n σ (r410_site Q i.1 kk) u
      = if v ∈ r410_pointSet (Q := Q) m (r410_site Q i.1 kk)
          then (1 : ℝ) else 0 := by
  rw [Finset.sum_congr rfl (fun u _ => by
    rw [r410_doorF_site h2Q n hnq σ i kk hkk u, hσ]),
    Finset.sum_ite_eq']

private theorem r410_door_block {P Q n : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (h2Q : 2 ≤ Q) (hnq : n ≤ Q) (hnp : n ≤ P)
    (m : ((Fin 4 → ZMod P) → ZMod P)) (σ : Fin n → Option (ZMod Q))
    (i : Fin n) :
    (∑ u ∈ r410_pointSet (Q := Q) m (r410_site Q i.1 0),
        r410_doorF n σ (r410_site Q i.1 0) u)
      * (∑ u ∈ r410_pointSet (Q := Q) m (r410_site Q i.1 1),
          r410_doorF n σ (r410_site Q i.1 1) u)
      * (∑ u ∈ r410_pointSet (Q := Q) m (r410_site Q i.1 2),
          r410_doorF n σ (r410_site Q i.1 2) u)
      * (∑ u ∈ r410_pointSet (Q := Q) m (r410_site Q i.1 3),
          r410_doorF n σ (r410_site Q i.1 3) u)
    = (match σ i with
       | none => ((Q / P : ℕ) : ℝ) ^ 4
       | some v => (if v ∈ r410_pointSet (Q := Q) m (r410_site Q i.1 0)
            then (1 : ℝ) else 0)
         * (if v ∈ r410_pointSet (Q := Q) m (r410_site Q i.1 1)
            then (1 : ℝ) else 0)
         * (if v ∈ r410_pointSet (Q := Q) m (r410_site Q i.1 2)
            then (1 : ℝ) else 0)
         * (if v ∈ r410_pointSet (Q := Q) m (r410_site Q i.1 3)
            then (1 : ℝ) else 0)) := by
  rcases hσ : σ i with _ | v
  · rw [r410_site_sum_none h2Q hnq hnp m σ i 0 (by omega) hσ,
      r410_site_sum_none h2Q hnq hnp m σ i 1 (by omega) hσ,
      r410_site_sum_none h2Q hnq hnp m σ i 2 (by omega) hσ,
      r410_site_sum_none h2Q hnq hnp m σ i 3 (by omega) hσ]
    ring
  · rw [r410_site_sum_some h2Q hnq m σ i 0 (by omega) v hσ,
      r410_site_sum_some h2Q hnq m σ i 1 (by omega) v hσ,
      r410_site_sum_some h2Q hnq m σ i 2 (by omega) v hσ,
      r410_site_sum_some h2Q hnq m σ i 3 (by omega) v hσ]

private theorem r410_doorSums {P Q n : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (h2Q : 2 ≤ Q) (hnq : n ≤ Q) (hnp : n ≤ P)
    (m : ((Fin 4 → ZMod P) → ZMod P)) (σ : Fin n → Option (ZMod Q)) :
    ∏ y : Fin 4 → ZMod Q,
        ∑ u ∈ r410_pointSet (Q := Q) m y, r410_doorF n σ y u
      = (∏ y ∈ Finset.univ \ r410_E (Q := Q) n,
          (((r410_pointSet (Q := Q) m y).card : ℕ) : ℝ))
        * ∏ i : Fin n,
          (match σ i with
           | none => ((Q / P : ℕ) : ℝ) ^ 4
           | some v => (if v ∈ r410_pointSet (Q := Q) m (r410_site Q i.1 0)
                then (1 : ℝ) else 0)
             * (if v ∈ r410_pointSet (Q := Q) m (r410_site Q i.1 1)
                then (1 : ℝ) else 0)
             * (if v ∈ r410_pointSet (Q := Q) m (r410_site Q i.1 2)
                then (1 : ℝ) else 0)
             * (if v ∈ r410_pointSet (Q := Q) m (r410_site Q i.1 3)
                then (1 : ℝ) else 0)) := by
  rw [← Finset.prod_sdiff (Finset.subset_univ (r410_E (Q := Q) n))]
  have hrest : ∏ y ∈ Finset.univ \ r410_E (Q := Q) n,
      ∑ u ∈ r410_pointSet (Q := Q) m y, r410_doorF n σ y u
      = ∏ y ∈ Finset.univ \ r410_E (Q := Q) n,
          (((r410_pointSet (Q := Q) m y).card : ℕ) : ℝ) := by
    refine Finset.prod_congr rfl (fun y hy => ?_)
    rw [Finset.sum_congr rfl (fun u _ => r410_doorF_out n σ y u
      (fun i kk hkk hcon =>
        (Finset.mem_sdiff.mp hy).2 (Finset.mem_image.mpr ⟨(i, kk),
          Finset.mem_product.mpr ⟨Finset.mem_univ _, hkk⟩, hcon⟩))),
      Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hrest, r410_E,
    Finset.prod_image (fun p hp p' hp' hpp => r410_E_inj h2Q n hnq p p' hp hp' hpp),
    Finset.prod_product]
  congr 1
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_zero, one_mul,
    r410_door_block h2Q hnq hnp m σ i]

/-! ### 10. The card products and the σ-close -/

private theorem r410_E_card_prod {P Q n : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (h2Q : 2 ≤ Q) (hnq : n ≤ Q) (hnp : n ≤ P)
    (m : ((Fin 4 → ZMod P) → ZMod P)) :
    ∏ y ∈ r410_E (Q := Q) n,
        (((r410_pointSet (Q := Q) m y).card : ℕ) : ℝ)
      = ((Q / P : ℕ) : ℝ) ^ (4 * n) := by
  rw [r410_E,
    Finset.prod_image (fun p hp p' hp' hpp => r410_E_inj h2Q n hnq p p' hp hp' hpp),
    Finset.prod_product,
    Finset.prod_congr rfl (fun i _ => Finset.prod_congr rfl (fun kk _ =>
      r410_stack_card hnp m i.1 kk i.2)),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_const, Finset.card_range, ← pow_mul]

private theorem r410_all_card_prod {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P)) :
    ∏ y : Fin 4 → ZMod Q,
        (((r410_pointSet (Q := Q) m y).card : ℕ) : ℝ)
      = r408_fiberConst P Q := by
  rw [← Nat.cast_prod, ← r410_pi_prod m, r410_pi_closedℝ m]

private theorem r410_rest_close {P Q n : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (h2Q : 2 ≤ Q) (hnq : n ≤ Q) (hnp : n ≤ P)
    (m : ((Fin 4 → ZMod P) → ZMod P)) :
    (∏ y ∈ Finset.univ \ r410_E (Q := Q) n,
        (((r410_pointSet (Q := Q) m y).card : ℕ) : ℝ))
      * ((Q / P : ℕ) : ℝ) ^ (4 * n)
      = r408_fiberConst P Q := by
  have hsplit := Finset.prod_sdiff (Finset.subset_univ (r410_E (Q := Q) n))
    (f := fun (y : Fin 4 → ZMod Q) =>
      (((r410_pointSet (Q := Q) m y).card : ℕ) : ℝ))
  rw [r410_all_card_prod m, r410_E_card_prod h2Q hnq hnp m] at hsplit
  exact hsplit

private theorem r410_sigma_term {P Q n : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (k' : ℝ) (h2Q : 2 ≤ Q) (hnq : n ≤ Q) (hnp : n ≤ P)
    (m : ((Fin 4 → ZMod P) → ZMod P)) (σ : Fin n → Option (ZMod Q)) :
    (∏ i : Fin n,
        (match σ i with | none => (1 : ℝ) | some _ => k' * ((Q : ℕ) : ℝ) ^ 3))
      * ∏ y : Fin 4 → ZMod Q,
          ∑ u ∈ r410_pointSet (Q := Q) m y, r410_doorF n σ y u
      = (∏ y ∈ Finset.univ \ r410_E (Q := Q) n,
          (((r410_pointSet (Q := Q) m y).card : ℕ) : ℝ))
        * ∏ i : Fin n, r410_g k' m i.1 (σ i) := by
  rw [r410_doorSums h2Q hnq hnp m σ]
  have hprod : ∏ i : Fin n, r410_g k' m i.1 (σ i)
      = (∏ i : Fin n,
          (match σ i with | none => (1 : ℝ) | some _ => k' * ((Q : ℕ) : ℝ) ^ 3))
        * ∏ i : Fin n,
          (match σ i with
           | none => ((Q / P : ℕ) : ℝ) ^ 4
           | some v => (if v ∈ r410_pointSet (Q := Q) m (r410_site Q i.1 0)
                then (1 : ℝ) else 0)
             * (if v ∈ r410_pointSet (Q := Q) m (r410_site Q i.1 1)
                then (1 : ℝ) else 0)
             * (if v ∈ r410_pointSet (Q := Q) m (r410_site Q i.1 2)
                then (1 : ℝ) else 0)
             * (if v ∈ r410_pointSet (Q := Q) m (r410_site Q i.1 3)
                then (1 : ℝ) else 0)) := by
    unfold r410_g
    exact Finset.prod_mul_distrib
  rw [hprod]
  ring

private theorem r410_sigma_close {P Q n : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (h2Q : 2 ≤ Q) (hnq : n ≤ Q) (hnp : n ≤ P) (k' : ℝ)
    (m : ((Fin 4 → ZMod P) → ZMod P)) :
    ∑ σ ∈ Fintype.piFinset (fun (_ : Fin n) => r410_opts (Q := Q)),
        ∑ j ∈ Fintype.piFinset (r410_pointSet (Q := Q) m),
            ∏ i : Fin n, r410_W k' i.1 (σ i) j
      = (∏ y ∈ Finset.univ \ r410_E (Q := Q) n,
          (((r410_pointSet (Q := Q) m y).card : ℕ) : ℝ))
        * ∏ i : Fin n,
          (((Q / P : ℕ) : ℝ) ^ 4
            * (1 + k' * ((P : ℕ) : ℝ) ^ 3 * r410_agree i.1 m)) := by
  rw [Finset.sum_congr rfl (fun σ _ => r410_sigma_sum k' h2Q n hnq σ m),
    Finset.sum_congr rfl (fun σ _ => r410_sigma_term k' h2Q hnq hnp m σ),
    ← Finset.mul_sum,
    ← Finset.prod_univ_sum (f := fun (i : Fin n) (o : Option (ZMod Q)) => r410_g k' m i.1 o)]
  congr 1
  exact Finset.prod_congr rfl (fun i _ => r410_g_sum hnp k' m i.1 i.2)

/-! ### 11. The fibre sum — the stack's head theorem -/

theorem r410_fiber_sum (β k : ℝ) (hβ : β ≠ 0) (hk : 0 ≤ k) (n : ℕ)
    {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (hnp : n ≤ P) (hnq : n ≤ Q)
    (m : ((Fin 4 → ZMod P) → ZMod P)) :
    ∑ j ∈ Finset.univ.filter
        (fun j => r394_cfgProj (L := P) (L' := Q) j = m),
      Real.exp (-(β * r410_sumV β k n Q j))
    = r408_fiberConst P Q * Real.exp (-(β * r410_sumV β k n P m)) := by
  rw [Finset.sum_congr rfl (fun j _ => r410_boltzmann β k hβ hk n j),
    r410_fiber_eq_pi m, r410_boltzmann β k hβ hk n m]
  by_cases hQ1 : Q = 1
  · subst hQ1
    have hP1 : P = 1 := by
      have hd : P ∣ 1 := Fact.out
      have hle := Nat.le_of_dvd (by norm_num : (0 : ℕ) < 1) hd
      have h0 : P ≠ 0 := NeZero.ne P
      omega
    subst hP1
    have hterm : ∀ g : ((Fin 4 → ZMod 1) → ZMod 1),
        ∏ i ∈ Finset.range n, (1 + k * ((1 : ℕ) : ℝ) ^ 3 * r410_agree i g)
          = (1 + k) ^ n := by
      intro g
      simp [r410_agree_one]
    rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_const,
      r410_pi_prod m, Finset.prod_eq_one (fun y _ => by
        by_cases hy : ∃ x : Fin 4 → ZMod 1, zmodE (L := 1) (L' := 1) x = y
        · rw [r410_site_card_img m y hy]; rfl
        · rw [r410_site_card_free m y hy]),
      one_nsmul, hterm m, r408_fiberConst]
    norm_num
  · have h2Q : 2 ≤ Q := by have h0 : Q ≠ 0 := NeZero.ne Q; omega
    have hexpand : ∀ j : ((Fin 4 → ZMod Q) → ZMod Q),
        ∏ i ∈ Finset.range n, (1 + k * ((Q : ℕ) : ℝ) ^ 3 * r410_agree i j)
          = ∑ σ ∈ Fintype.piFinset (fun (_ : Fin n) => r410_opts (Q := Q)),
              ∏ i : Fin n, r410_W k i.1 (σ i) j := by
      intro j
      rw [← Fin.prod_univ_eq_prod_range
            (fun i => 1 + k * ((Q : ℕ) : ℝ) ^ 3 * r410_agree i j) n,
        Finset.prod_congr rfl (fun i _ => (r410_W_sum k i.1 j).symm),
        Finset.prod_univ_sum (f := fun (i : Fin n) (o : Option (ZMod Q)) => r410_W k i.1 o j)]
    rw [Finset.sum_congr rfl (fun j _ => hexpand j), Finset.sum_comm,
      r410_sigma_close h2Q hnq hnp k m,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← pow_mul, ← mul_assoc, r410_rest_close h2Q hnq hnp m,
      Fin.prod_univ_eq_prod_range
        (fun i => 1 + k * ((P : ℕ) : ℝ) ^ 3 * r410_agree i m) n]

/-! ### 12. The stack rider, uniformity, non-uniformity -/

def r410_StackRider
    (famV : (n : ℕ) → ((M : ℕ) → (((Fin 4 → ZMod M) → ZMod M) → ℝ))) (β : ℝ) :
    Prop :=
  ∀ (P Q n : ℕ) [NeZero P] [NeZero Q] [Fact (P ∣ Q)],
    n ≤ P → n ≤ Q → ∃ c : ℝ,
      ∀ m : ((Fin 4 → ZMod P) → ZMod P),
        ∑ j ∈ Finset.univ.filter
            (fun j => r394_cfgProj (L := P) (L' := Q) j = m),
          Real.exp (-(β * famV n Q j))
        = c * Real.exp (-(β * famV n P m))

theorem r410_stackRider_sum (β k : ℝ) (hβ : β ≠ 0) (hk : 0 ≤ k) :
    r410_StackRider (r410_sumV β k) β := by
  intro P Q n _ _ _ hnp hnq
  exact ⟨r408_fiberConst P Q,
    fun m => r410_fiber_sum β k hβ hk n hnp hnq m⟩

theorem r410_uniform_of_zero (β : ℝ) (n M : ℕ)
    (g : ((Fin 4 → ZMod M) → ZMod M)) :
    r410_sumV β 0 n M g = r396_uniformV M g := by
  simp [r410_sumV, r396_uniformV, Real.log_one]

theorem r410_nonuniform (β k : ℝ) (hβ : β ≠ 0) (hk : 0 < k) :
    r410_sumV β k 2 2 (fun _ => (0 : ZMod 2))
      ≠ r396_uniformV 2 (fun _ => (0 : ZMod 2)) := by
  have hAg : ∀ (i : ℕ), r410_agree i (fun _ => (0 : ZMod 2)) = 1 := by
    intro i; simp [r410_agree]
  have hsum : ∑ i ∈ Finset.range 2, r410_agree i (fun _ => (0 : ZMod 2)) = 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, hAg 0, hAg 1]
    norm_num
  have h8 : (0 : ℝ) < ((2 : ℕ) : ℝ) ^ 3 := by norm_num
  have hln : 0 < Real.log (1 + k * ((2 : ℕ) : ℝ) ^ 3) :=
    Real.log_pos (by
      have hk2 : 0 < k * ((2 : ℕ) : ℝ) ^ 3 := mul_pos hk h8
      linarith)
  simp only [r396_uniformV, r410_sumV, hsum]
  have hz : -(1 / β) * Real.log (1 + k * ((2 : ℕ) : ℝ) ^ 3) * 2
      = -(2 / β) * Real.log (1 + k * ((2 : ℕ) : ℝ) ^ 3) := by ring
  rw [hz]
  exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero two_ne_zero hβ))
    (ne_of_gt hln)

end GaugeCylinderStack
end
