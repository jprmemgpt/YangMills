/-
  R419 — THE WINDOW ENGINE: THE WALL AT (2, 4, 3)
  (THE EIGHTY-EIGHTH INFINITE-VOLUME STONE; 234TH MODULE.)

  1. RESTATED GEOMETRY & FIBRE BLOCK (§1–§3).
  2. WINDOW INSTANCE (2, 4, 3): WRAP, FREE FACE, CARDS, BLOCKS (§4–§7).
  3. WITNESSES & NO-GO STONE (§8): `r419_window_no_go`.
  4. DIAGONAL, ZERO-COUPLING BLANKET, TETRAD (§9–§10): `r419_diagonal_any`,
     `r419_blanket_zero`, `r419_window_tetrad`.

  Baseline: dc4c5fe (R418 GaugeCylinderOffwindow green, 233/233, 0 warnings,
  4/4 notary clean). Target: 234/234.
-/

import YangMills.DualBook.GaugeCylinderMeasure
import YangMills.DualBook.GaugeCylinderFiber
import YangMills.DualBook.GaugeCylinderPremeasure
import YangMills.DualBook.GaugeCylinderAlgebra
import YangMills.DualBook.GaugeCylinderOuter
import YangMills.DualBook.GaugeCylinderCaratheodory
import YangMills.DualBook.GaugeCylinderCompact
import YangMills.DualBook.GaugeCylinderGibbs
import YangMills.DualBook.GaugeCylinderStack
import YangMills.DualBook.GaugeCylinderDiscrete
import YangMills.DualBook.GaugeCylinderInteract
import YangMills.DualBook.GaugeCylinderMarginal
import YangMills.DualBook.GaugeCylinderPlaquette
import YangMills.DualBook.GaugeCylinderProjective
import Mathlib

noncomputable section
open scoped Classical ENNReal
namespace GaugeCylinderWindow
open MeasureTheory GaugeThread GaugeCylinderMeasure GaugeCylinderFiber
  GaugeCylinderPremeasure GaugeCylinderAlgebra GaugeCylinderOuter
  GaugeCylinderCaratheodory GaugeCylinderCompact GaugeCylinderGibbs
  GaugeCylinderStack GaugeCylinderDiscrete GaugeCylinderInteract
  GaugeCylinderMarginal GaugeCylinderPlaquette GaugeCylinderProjective CylinderZMod

attribute [local instance] r413_disc

/-! ### 1. The restated geometry -/

private def r419_site (M i kk : ℕ) : Fin 4 → ZMod M :=
  fun c => if c = 0 ∧ (kk = 1 ∨ kk = 3) then 1
    else if c = 1 ∧ 2 ≤ kk then 1
    else if c = 2 then ((i : ℕ) : ZMod M) else 0

private def r419_agree {M : ℕ} (i : ℕ) (g : ((Fin 4 → ZMod M) → ZMod M)) : ℝ :=
  if g (r419_site M i 0) = g (r419_site M i 1)
      ∧ g (r419_site M i 1) = g (r419_site M i 2)
      ∧ g (r419_site M i 2) = g (r419_site M i 3) then 1 else 0

private theorem r419_site_zero (M i kk : ℕ) :
    (r419_site M i kk) (0 : Fin 4)
      = if kk = 1 ∨ kk = 3 then (1 : ZMod M) else 0 := by
  simp [r419_site]

private theorem r419_site_one (M i kk : ℕ) :
    (r419_site M i kk) (1 : Fin 4)
      = if 2 ≤ kk then (1 : ZMod M) else 0 := by
  simp [r419_site]

private theorem r419_site_two (M i kk : ℕ) :
    (r419_site M i kk) (2 : Fin 4) = ((i : ℕ) : ZMod M) := by
  simp [r419_site]

private theorem r419_zero_ne_one {M : ℕ} [NeZero M] (h2 : 2 ≤ M) :
    (0 : ZMod M) ≠ 1 := by
  have : Fact (1 < M) := ⟨by omega⟩
  intro hc
  have hval := congrArg (ZMod.val : ZMod M → ℕ) hc
  rw [ZMod.val_zero, ZMod.val_one] at hval
  omega

private theorem r419_ite01_iff {M : ℕ} [NeZero M] (h2 : 2 ≤ M)
    {p p' : Prop} [Decidable p] [Decidable p']
    (h : (if p then (1 : ZMod M) else 0)
      = (if p' then (1 : ZMod M) else 0)) : p ↔ p' := by
  have h01 : (0 : ZMod M) ≠ 1 := r419_zero_ne_one h2
  by_cases hp : p
  · by_cases hp' : p'
    · exact ⟨fun _ => hp', fun _ => hp⟩
    · simp only [hp, hp', ite_true, ite_false] at h
      exact absurd h (Ne.symm h01)
  · by_cases hp' : p'
    · simp only [hp, hp', ite_true, ite_false] at h
      exact absurd h h01
    · exact ⟨fun hpp => absurd hpp hp, fun hpp => absurd hpp hp'⟩

private theorem r419_site_inj {M : ℕ} [NeZero M] (h2 : 2 ≤ M)
    {i i' kk kk' : ℕ} (hi : i < M) (hi' : i' < M)
    (hkk : kk < 4) (hkk' : kk' < 4)
    (hE : r419_site M i kk = r419_site M i' kk') :
    i = i' ∧ kk = kk' := by
  have hc2 : ((i : ℕ) : ZMod M) = ((i' : ℕ) : ZMod M) := by
    have h := congrFun hE (2 : Fin 4)
    rw [r419_site_two, r419_site_two] at h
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
    rw [r419_site_zero, r419_site_zero] at h
    exact h
  have hc1 : (if 2 ≤ kk then (1 : ZMod M) else 0)
      = (if 2 ≤ kk' then (1 : ZMod M) else 0) := by
    have h := congrFun hE (1 : Fin 4)
    rw [r419_site_one, r419_site_one] at h
    exact h
  refine ⟨hii, ?_⟩
  subst hii
  have hb0 : (kk = 1 ∨ kk = 3) ↔ (kk' = 1 ∨ kk' = 3) :=
    r419_ite01_iff h2 hc0
  have hb1 : (2 ≤ kk) ↔ (2 ≤ kk') := r419_ite01_iff h2 hc1
  rcases hb0 with ⟨h0f, h0b⟩
  rcases hb1 with ⟨h1f, h1b⟩
  omega

/-! ### 2. The restated fibre block -/

private def r419_liftSet {P Q : ℕ} [NeZero P] [NeZero Q] (a : ZMod P) :
    Finset (ZMod Q) :=
  Finset.univ.filter (fun v : ZMod Q => ZMod.cast v = a)

private theorem r419_lift_card {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (a : ZMod P) : (r419_liftSet (P := P) (Q := Q) a).card = Q / P := by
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
      rw [← ZMod.natCast_zmod_val v, ZMod.cast_natCast (Fact.out : P ∣ Q)] at hv
      rw [← ZMod.natCast_zmod_val a] at hv
      have hmod : (v : ZMod Q).val % P = (a : ZMod P).val := by
        have hval := congrArg (ZMod.val : ZMod P → ℕ) hv
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt] at hval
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
              ≤ P * ((v : ZMod Q).val / P) + a.val := Nat.le_add_right _ _
            _ = (v : ZMod Q).val := hPj
        have hPjlt : P * ((v : ZMod Q).val / P) < Q :=
          Nat.lt_of_le_of_lt hle (ZMod.val_lt v)
        have hmul : ((v : ZMod Q).val / P) * P < (Q / P) * P := by
          rw [Nat.mul_comm, Nat.mul_comm (Q / P) P, hdvd]
          exact hPjlt
        exact Nat.lt_of_mul_lt_mul_right hmul
      refine ⟨(v : ZMod Q).val / P, hjlt, ?_⟩
      have hcast : ((a.val + (v : ZMod Q).val / P * P : ℕ) : ZMod Q)
          = (((v : ZMod Q).val : ℕ) : ZMod Q) :=
        congrArg (fun n : ℕ => (n : ZMod Q)) hval.symm
      rw [ZMod.natCast_zmod_val v] at hcast
      exact hcast.symm
    · rintro ⟨j, _, rfl⟩
      rw [ZMod.cast_natCast (Fact.out : P ∣ Q)]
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
    have hval := congrArg (ZMod.val : ZMod Q → ℕ) hij
    rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (hb j₁ (Finset.mem_range.mp h₁)),
      Nat.mod_eq_of_lt (hb j₂ (Finset.mem_range.mp h₂))] at hval
    exact Nat.eq_of_mul_eq_mul_right hPpos (Nat.add_left_cancel hval)
  unfold r419_liftSet
  rw [hfin, Finset.card_image_of_injOn hinj, Finset.card_range]

private def r419_pointSet {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P)) (y : Fin 4 → ZMod Q) :
    Finset (ZMod Q) :=
  if h : ∃ x : Fin 4 → ZMod P, zmodE (L := P) (L' := Q) x = y then
    Finset.univ.filter (fun v : ZMod Q => ZMod.cast v = m (Classical.choose h))
  else Finset.univ

private theorem r419_fiber_eq_pi {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P)) :
    (Finset.univ.filter
        (fun k : ((Fin 4 → ZMod Q) → ZMod Q) =>
          r394_cfgProj (L := P) (L' := Q) k = m))
      = Fintype.piFinset (r419_pointSet m) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
  constructor
  · intro hk y
    by_cases hx : ∃ x : Fin 4 → ZMod P, zmodE (L := P) (L' := Q) x = y
    · have hy : zmodE (L := P) (L' := Q) (Classical.choose hx) = y := Classical.choose_spec hx
      have hcast : ZMod.cast (k (zmodE (L := P) (L' := Q) (Classical.choose hx)))
          = m (Classical.choose hx) :=
        congrFun hk (Classical.choose hx)
      rw [hy] at hcast
      simp only [r419_pointSet, hx, dite_true]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcast⟩
    · simp only [r419_pointSet, hx, dite_false]
      exact Finset.mem_univ _
  · intro hk
    funext x
    have hx : ∃ x' : Fin 4 → ZMod P, zmodE (L := P) (L' := Q) x' = zmodE (L := P) (L' := Q) x :=
      ⟨x, rfl⟩
    have hmem := hk (zmodE (L := P) (L' := Q) x)
    simp only [r419_pointSet, hx, dite_true] at hmem
    have hcast : ZMod.cast (k (zmodE (L := P) (L' := Q) x)) = m (Classical.choose hx) :=
      (Finset.mem_filter.mp hmem).2
    have hxe : Classical.choose hx = x :=
      r334_zmod_e_injective (Classical.choose_spec hx)
    rw [hxe] at hcast
    exact hcast

private theorem r419_site_card_img {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P)) (y : Fin 4 → ZMod Q)
    (hy : ∃ x : Fin 4 → ZMod P, zmodE (L := P) (L' := Q) x = y) :
    (r419_pointSet m y).card = Q / P := by
  simp only [r419_pointSet, hy, dite_true]
  exact r419_lift_card (P := P) (Q := Q) (m (Classical.choose hy))

private theorem r419_site_card_free {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P)) (y : Fin 4 → ZMod Q)
    (hy : ¬∃ x : Fin 4 → ZMod P, zmodE (L := P) (L' := Q) x = y) :
    (r419_pointSet m y).card = Q := by
  simp only [r419_pointSet, hy, dite_false]
  rw [Finset.card_univ, ZMod.card]

/-! ### 3. The restated option machinery -/

private theorem r419_siteE {P Q : ℕ} [NeZero P] [NeZero Q] (h2P : 2 ≤ P)
    {i : ℕ} (hi : i < P) (kk : ℕ) :
    zmodE (L := P) (L' := Q) (r419_site P i kk) = r419_site Q i kk := by
  have : Fact (1 < P) := ⟨by omega⟩
  funext c
  have h1v : ((1 : ZMod P).val : ℕ) = 1 := ZMod.val_one P
  fin_cases c
  · by_cases hkb : kk = 1 ∨ kk = 3
    · simp [zmodE, r419_site, hkb, h1v]
    · simp [zmodE, r419_site, hkb]
  · by_cases hk2 : 2 ≤ kk
    · simp [zmodE, r419_site, hk2, h1v]
    · simp [zmodE, r419_site, hk2]
  · have hval : (((i : ℕ) : ZMod P).val : ℕ) = i := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hi]
    simp [zmodE, r419_site, hval]
  · simp [zmodE, r419_site]

private theorem r419_vt {Q : ℕ} [NeZero Q] (i : ℕ)
    (j : ((Fin 4 → ZMod Q) → ZMod Q)) :
    r419_agree i j
      = ∑ v : ZMod Q,
          (if j (r419_site Q i 0) = v then (1 : ℝ) else 0)
          * (if j (r419_site Q i 1) = v then (1 : ℝ) else 0)
          * (if j (r419_site Q i 2) = v then (1 : ℝ) else 0)
          * (if j (r419_site Q i 3) = v then (1 : ℝ) else 0) := by
  by_cases h : j (r419_site Q i 0) = j (r419_site Q i 1)
        ∧ j (r419_site Q i 1) = j (r419_site Q i 2)
        ∧ j (r419_site Q i 2) = j (r419_site Q i 3)
  · unfold r419_agree
    rw [ite_eq_left_iff.mpr (fun hn => absurd h hn)]
    rw [Finset.sum_eq_single (j (r419_site Q i 0))]
    · have h1 : j (r419_site Q i 1) = j (r419_site Q i 0) := h.1.symm
      have h2 : j (r419_site Q i 2) = j (r419_site Q i 0) := h.2.1.symm.trans h1
      have h3 : j (r419_site Q i 3) = j (r419_site Q i 0) := h.2.2.symm.trans h2
      simp only [h1, h2, h3, ite_true, mul_one]
    · intro b _ hb
      have hne : j (r419_site Q i 0) ≠ b := Ne.symm hb
      simp only [hne, ite_false, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · simp only [r419_agree, h, ite_false]
    symm
    apply Finset.sum_eq_zero
    intro v _
    by_cases h1 : j (r419_site Q i 0) = v
    · by_cases h2 : j (r419_site Q i 1) = v
      · by_cases h3 : j (r419_site Q i 2) = v
        · by_cases h4 : j (r419_site Q i 3) = v
          · exact absurd ⟨h1.trans h2.symm, h2.trans h3.symm,
              h3.trans h4.symm⟩ h
          · simp [h4]
        · simp [h3]
      · simp [h2]
    · simp [h1]

private def r419_opts {Q : ℕ} [NeZero Q] : Finset (Option (ZMod Q)) :=
  insert none (Finset.univ.image Option.some)

private def r419_W (k : ℝ) {Q : ℕ} (i : ℕ) (o : Option (ZMod Q))
    (j : ((Fin 4 → ZMod Q) → ZMod Q)) : ℝ :=
  (match o with | none => 1 | some _ => k * ((Q : ℕ) : ℝ) ^ 3)
  * (match o with
     | none => 1
     | some v => (if j (r419_site Q i 0) = v then (1 : ℝ) else 0)
       * (if j (r419_site Q i 1) = v then (1 : ℝ) else 0)
       * (if j (r419_site Q i 2) = v then (1 : ℝ) else 0)
       * (if j (r419_site Q i 3) = v then (1 : ℝ) else 0))

private theorem r419_W_none (k : ℝ) {Q : ℕ} (i : ℕ)
    (j : ((Fin 4 → ZMod Q) → ZMod Q)) : r419_W k i none j = 1 := by
  simp [r419_W]

private theorem r419_W_sum (k : ℝ) {Q : ℕ} [NeZero Q] (i : ℕ)
    (j : ((Fin 4 → ZMod Q) → ZMod Q)) :
    ∑ o ∈ r419_opts, r419_W k i o j
      = 1 + k * ((Q : ℕ) : ℝ) ^ 3 * r419_agree i j := by
  have hnone : none ∉ Finset.univ.image (Option.some : ZMod Q → Option (ZMod Q)) := by
    intro h
    obtain ⟨_, _, hv⟩ := Finset.mem_image.mp h
    cases hv
  rw [r419_opts, Finset.sum_insert hnone, r419_W_none,
    Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
  have hsum : ∑ v : ZMod Q, r419_W k i (some v) j
      = k * ((Q : ℕ) : ℝ) ^ 3 * r419_agree i j := by
    rw [r419_vt i j, Finset.mul_sum]
    rfl
  rw [hsum]

private def r419_doorF {Q : ℕ} (n : ℕ) (σ : ℕ → Option (ZMod Q))
    (y : Fin 4 → ZMod Q) (u : ZMod Q) : ℝ :=
  ∏ i ∈ (Finset.range n).filter
    (fun i => y = r419_site Q i 0 ∨ y = r419_site Q i 1
      ∨ y = r419_site Q i 2 ∨ y = r419_site Q i 3),
    (match σ i with
      | none => 1
      | some v => if u = v then (1 : ℝ) else 0)

private theorem r419_doorF_site {Q : ℕ} [NeZero Q] (h2Q : 2 ≤ Q) (n : ℕ)
    (hnq : n ≤ Q) (σ : ℕ → Option (ZMod Q)) (i kk : ℕ)
    (hi : i < n) (hkk : kk < 4) (u : ZMod Q) :
    r419_doorF n σ (r419_site Q i kk) u
      = match σ i with
        | none => 1
        | some v => if u = v then (1 : ℝ) else 0 := by
  have hmem : i ∈ (Finset.range n).filter
      (fun i' => (r419_site Q i kk) = r419_site Q i' 0
        ∨ (r419_site Q i kk) = r419_site Q i' 1
        ∨ (r419_site Q i kk) = r419_site Q i' 2
        ∨ (r419_site Q i kk) = r419_site Q i' 3) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, ?_⟩
    rcases (by omega : kk = 0 ∨ kk = 1 ∨ kk = 2 ∨ kk = 3) with hkk0 | hkk1 | hkk2 | hkk3
    · rw [hkk0]; exact Or.inl rfl
    · rw [hkk1]; exact Or.inr (Or.inl rfl)
    · rw [hkk2]; exact Or.inr (Or.inr (Or.inl rfl))
    · rw [hkk3]; exact Or.inr (Or.inr (Or.inr rfl))
  unfold r419_doorF
  refine Finset.prod_eq_single i ?_ (fun h => absurd hmem h)
  intro b hb hne
  obtain ⟨hb1, hbdisj⟩ := Finset.mem_filter.mp hb
  have hbn : b < n := Finset.mem_range.mp hb1
  have hpin : i < Q := Nat.lt_of_lt_of_le hi hnq
  have hbnQ : b < Q := Nat.lt_of_lt_of_le hbn hnq
  rcases hbdisj with h | h | h | h
  · exact absurd (r419_site_inj h2Q hpin hbnQ hkk (by omega : 0 < 4) h).1.symm hne
  · exact absurd (r419_site_inj h2Q hpin hbnQ hkk (by omega : 1 < 4) h).1.symm hne
  · exact absurd (r419_site_inj h2Q hpin hbnQ hkk (by omega : 2 < 4) h).1.symm hne
  · exact absurd (r419_site_inj h2Q hpin hbnQ hkk (by omega : 3 < 4) h).1.symm hne

private theorem r419_doorF_out {Q : ℕ} (n : ℕ) (σ : ℕ → Option (ZMod Q))
    (y : Fin 4 → ZMod Q) (u : ZMod Q)
    (hy : ∀ i ∈ Finset.range n, ∀ kk ∈ Finset.range 4,
      r419_site Q i kk ≠ y) :
    r419_doorF n σ y u = 1 := by
  unfold r419_doorF
  have hfil : (Finset.range n).filter
      (fun i => y = r419_site Q i 0 ∨ y = r419_site Q i 1
        ∨ y = r419_site Q i 2 ∨ y = r419_site Q i 3) = ∅ := by
    refine Finset.filter_eq_empty_iff.mpr (fun i hi hcon => ?_)
    rcases hcon with h | h | h | h
    · exact hy i hi 0 (Finset.mem_range.mpr (by omega)) h.symm
    · exact hy i hi 1 (Finset.mem_range.mpr (by omega)) h.symm
    · exact hy i hi 2 (Finset.mem_range.mpr (by omega)) h.symm
    · exact hy i hi 3 (Finset.mem_range.mpr (by omega)) h.symm
  rw [hfil, Finset.prod_empty]

private def r419_E {Q : ℕ} (n : ℕ) : Finset (Fin 4 → ZMod Q) :=
  (Finset.range n ×ˢ Finset.range 4).image
    (fun p => r419_site Q p.1 p.2)

private theorem r419_E_inj {Q : ℕ} [NeZero Q] (h2Q : 2 ≤ Q) (n : ℕ) (hnq : n ≤ Q)
    (p p' : ℕ × ℕ) (hp : p ∈ Finset.range n ×ˢ Finset.range 4)
    (hp' : p' ∈ Finset.range n ×ˢ Finset.range 4)
    (hE : r419_site Q p.1 p.2 = r419_site Q p'.1 p'.2) : p = p' := by
  obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
  obtain ⟨h1', h2'⟩ := Finset.mem_product.mp hp'
  have hinj := r419_site_inj h2Q
    (Nat.lt_of_lt_of_le (Finset.mem_range.mp h1) hnq)
    (Nat.lt_of_lt_of_le (Finset.mem_range.mp h1') hnq)
    (Finset.mem_range.mp h2) (Finset.mem_range.mp h2') hE
  exact Prod.ext hinj.1 hinj.2

private theorem r419_door_eq {Q : ℕ} [NeZero Q] (k : ℝ) (h2Q : 2 ≤ Q) (n : ℕ)
    (hnq : n ≤ Q) (σ : ℕ → Option (ZMod Q))
    (j : ((Fin 4 → ZMod Q) → ZMod Q)) :
    ∏ i ∈ Finset.range n, r419_W k i (σ i) j
      = (∏ i ∈ Finset.range n,
          (match σ i with | none => (1 : ℝ) | some _ => k * ((Q : ℕ) : ℝ) ^ 3))
        * ∏ y : Fin 4 → ZMod Q, r419_doorF n σ y (j y) := by
  have hL : ∏ i ∈ Finset.range n, r419_W k i (σ i) j
      = (∏ i ∈ Finset.range n,
          (match σ i with | none => (1 : ℝ) | some _ => k * ((Q : ℕ) : ℝ) ^ 3))
        * (∏ i ∈ Finset.range n,
          (match σ i with
            | none => (1 : ℝ)
            | some v => (if j (r419_site Q i 0) = v then (1 : ℝ) else 0)
              * (if j (r419_site Q i 1) = v then (1 : ℝ) else 0)
              * (if j (r419_site Q i 2) = v then (1 : ℝ) else 0)
              * (if j (r419_site Q i 3) = v then (1 : ℝ) else 0))) := by
    simp only [r419_W]
    exact Finset.prod_mul_distrib
  have hR : ∏ y : Fin 4 → ZMod Q, r419_doorF n σ y (j y)
      = ∏ i ∈ Finset.range n,
          (match σ i with
            | none => (1 : ℝ)
            | some v => (if j (r419_site Q i 0) = v then (1 : ℝ) else 0)
              * (if j (r419_site Q i 1) = v then (1 : ℝ) else 0)
              * (if j (r419_site Q i 2) = v then (1 : ℝ) else 0)
              * (if j (r419_site Q i 3) = v then (1 : ℝ) else 0)) := by
    rw [← Finset.prod_subset (Finset.subset_univ (r419_E n))]
    · rw [r419_E, Finset.prod_image (fun p hp p' hp' hpp =>
        r419_E_inj h2Q n hnq p p' hp hp' hpp), Finset.prod_product]
      refine Finset.prod_congr rfl (fun i hi => ?_)
      rw [Finset.prod_congr rfl (fun kk hkk =>
        r419_doorF_site h2Q n hnq σ i kk (Finset.mem_range.mp hi)
          (Finset.mem_range.mp hkk) (j (r419_site Q i kk)))]
      cases σ i with
      | none => simp
      | some v =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ,
          Finset.prod_range_succ, Finset.prod_range_succ,
          Finset.prod_range_zero, one_mul]
    · intro y _ hy
      exact r419_doorF_out n σ y (j y) (fun i hi kk hkk hcon =>
        hy (Finset.mem_image.mpr ⟨(i, kk), Finset.mem_product.mpr ⟨hi, hkk⟩, hcon⟩))
  rw [hL, hR]

private theorem r419_sigma_sum {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (k : ℝ) (h2Q : 2 ≤ Q) (n : ℕ) (hnq : n ≤ Q)
    (σ : ℕ → Option (ZMod Q)) (m : ((Fin 4 → ZMod P) → ZMod P)) :
    ∑ j ∈ Fintype.piFinset (r419_pointSet m),
        ∏ i ∈ Finset.range n, r419_W k i (σ i) j
      = (∏ i ∈ Finset.range n,
          (match σ i with | none => (1 : ℝ) | some _ => k * ((Q : ℕ) : ℝ) ^ 3))
        * ∏ y : Fin 4 → ZMod Q,
            ∑ u ∈ r419_pointSet m y, r419_doorF n σ y u := by
  rw [Finset.sum_congr rfl (fun j _ => r419_door_eq k h2Q n hnq σ j),
    ← Finset.mul_sum]
  exact congrArg _ (Finset.prod_univ_sum (r419_pointSet m)
    (fun (y : Fin 4 → ZMod Q) (u : ZMod Q) => r419_doorF n σ y u)).symm

local instance r419_fact_two_dvd_four : Fact (2 ∣ 4) := ⟨by norm_num⟩

/-! ### 4. The window instance: the wrap, the free face, the cards -/

private theorem r419_two_cast : ((2 : ℕ) : ZMod 2) = 0 := by
  decide

private theorem r419_site_wrap (kk : ℕ) :
    r419_site 2 2 kk = r419_site 2 0 kk := by
  funext c
  simp only [r419_site, r419_two_cast, Nat.cast_zero]

private theorem r419_agree_wrap (m : ((Fin 4 → ZMod 2) → ZMod 2)) :
    r419_agree 2 m = r419_agree 0 m := by
  simp only [r419_agree, r419_site_wrap]

private theorem r419_face2_free (kk : ℕ) :
    ¬ ∃ x : Fin 4 → ZMod 2, zmodE (L := 2) (L' := 4) x = r419_site 4 2 kk := by
  rintro ⟨x, hx⟩
  have h2 := congrFun hx (2 : Fin 4)
  rw [r419_site_two] at h2
  have hL : ((x 2).val : ZMod 4) = ((2 : ℕ) : ZMod 4) := h2
  have hval := congrArg (ZMod.val : ZMod 4 → ℕ) hL
  rw [ZMod.val_natCast, ZMod.val_natCast] at hval
  have hx2 : (x 2).val < 2 := ZMod.val_lt (x 2)
  rw [Nat.mod_eq_of_lt (by omega : (x 2).val < 4),
    Nat.mod_eq_of_lt (by omega : 2 < 4)] at hval
  omega

private theorem r419_stack_card_emb (m : ((Fin 4 → ZMod 2) → ZMod 2))
    (i kk : ℕ) (hi : i < 2) :
    (((r419_pointSet (P := 2) (Q := 4) m (r419_site 4 i kk)).card : ℕ) : ℝ) = 2 := by
  have hw : ∃ x : Fin 4 → ZMod 2, zmodE (L := 2) (L' := 4) x = r419_site 4 i kk :=
    ⟨r419_site 2 i kk, r419_siteE (by omega : 2 ≤ 2) hi kk⟩
  rw [r419_site_card_img m _ hw]
  norm_num

private theorem r419_stack_card_free (m : ((Fin 4 → ZMod 2) → ZMod 2))
    (i kk : ℕ) (hi : i = 2) :
    (((r419_pointSet (P := 2) (Q := 4) m (r419_site 4 i kk)).card : ℕ) : ℝ) = 4 := by
  rw [r419_site_card_free m _ (by rw [hi]; exact r419_face2_free kk)]
  norm_num

private def r419_rcard (y : Fin 4 → ZMod 4) : ℝ :=
  if ∃ x : Fin 4 → ZMod 2, zmodE (L := 2) (L' := 4) x = y then 2 else 4

private theorem r419_card_at (m : ((Fin 4 → ZMod 2) → ZMod 2))
    (y : Fin 4 → ZMod 4) :
    (((r419_pointSet (P := 2) (Q := 4) m y).card : ℕ) : ℝ) = r419_rcard y := by
  by_cases hy : ∃ x : Fin 4 → ZMod 2, zmodE (L := 2) (L' := 4) x = y
  · rw [r419_site_card_img m y hy, r419_rcard]; simp [hy]
  · rw [r419_site_card_free m y hy, r419_rcard]; simp [hy]

private def r419_RC : ℝ :=
  ∏ y ∈ Finset.univ \ r419_E (Q := 4) 3, r419_rcard y

private theorem r419_RC_pos : (0 : ℝ) < r419_RC := by
  unfold r419_RC
  have haux : ∀ s : Finset (Fin 4 → ZMod 4),
      (0 : ℝ) < ∏ y ∈ s, r419_rcard y := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        rw [Finset.prod_empty]
        exact zero_lt_one
    | @insert a s ha ih =>
        rw [Finset.prod_insert ha]
        refine mul_pos ?_ ih
        unfold r419_rcard
        split_ifs <;> norm_num
  exact haux _

/-! ### 5. The membership laws and the hX counts -/

private theorem r419_z_mem (m : ((Fin 4 → ZMod 2) → ZMod 2)) (i kk : ℕ)
    (hi : i < 2) (v : ZMod 4)
    (hv : v ∈ r419_pointSet (P := 2) (Q := 4) m (r419_site 4 i kk)) :
    ZMod.cast v = m (r419_site 2 i kk) := by
  have hw : ∃ x : Fin 4 → ZMod 2, zmodE (L := 2) (L' := 4) x = r419_site 4 i kk :=
    ⟨r419_site 2 i kk, r419_siteE (by omega : 2 ≤ 2) hi kk⟩
  have hch : Classical.choose hw = r419_site 2 i kk :=
    r334_zmod_e_injective
      ((Classical.choose_spec hw).trans (r419_siteE (by omega : 2 ≤ 2) hi kk).symm)
  simp only [r419_pointSet, hw, dite_true, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  rw [hch] at hv
  exact hv

private theorem r419_vt_mem (m : ((Fin 4 → ZMod 2) → ZMod 2)) (i kk : ℕ)
    (hi : i < 2)
    (hAg : m (r419_site 2 i 0) = m (r419_site 2 i kk)) (v : ZMod 4)
    (hv : v ∈ r419_pointSet (P := 2) (Q := 4) m (r419_site 4 i 0)) :
    v ∈ r419_pointSet (P := 2) (Q := 4) m (r419_site 4 i kk) := by
  have hw : ∃ x : Fin 4 → ZMod 2, zmodE (L := 2) (L' := 4) x = r419_site 4 i kk :=
    ⟨r419_site 2 i kk, r419_siteE (by omega : 2 ≤ 2) hi kk⟩
  have hch : Classical.choose hw = r419_site 2 i kk :=
    r334_zmod_e_injective
      ((Classical.choose_spec hw).trans (r419_siteE (by omega : 2 ≤ 2) hi kk).symm)
  simp only [r419_pointSet, hw, dite_true, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hch, r419_z_mem m i 0 hi v hv, hAg]

private theorem r419_hmem (m : ((Fin 4 → ZMod 2) → ZMod 2)) (i : ℕ) (hi : i < 2)
    (hA : m (r419_site 2 i 0) = m (r419_site 2 i 1)
      ∧ m (r419_site 2 i 1) = m (r419_site 2 i 2)
      ∧ m (r419_site 2 i 2) = m (r419_site 2 i 3)) (v : ZMod 4) :
    (if v ∈ r419_pointSet (P := 2) (Q := 4) m (r419_site 4 i 0) then (1 : ℝ) else 0)
      * (if v ∈ r419_pointSet (P := 2) (Q := 4) m (r419_site 4 i 1) then (1 : ℝ) else 0)
      * (if v ∈ r419_pointSet (P := 2) (Q := 4) m (r419_site 4 i 2) then (1 : ℝ) else 0)
      * (if v ∈ r419_pointSet (P := 2) (Q := 4) m (r419_site 4 i 3) then (1 : ℝ) else 0)
    = (if v ∈ r419_pointSet (P := 2) (Q := 4) m (r419_site 4 i 0)
        then (1 : ℝ) else 0) := by
  have hmem1 := r419_vt_mem m i 1 hi hA.1 v
  have hmem2 := r419_vt_mem m i 2 hi (hA.1.trans hA.2.1) v
  have hmem3 := r419_vt_mem m i 3 hi ((hA.1.trans hA.2.1).trans hA.2.2) v
  generalize r419_pointSet (P := 2) (Q := 4) m (r419_site 4 i 0) = S0 at hmem1 hmem2 hmem3 ⊢
  generalize r419_pointSet (P := 2) (Q := 4) m (r419_site 4 i 1) = S1 at hmem1 ⊢
  generalize r419_pointSet (P := 2) (Q := 4) m (r419_site 4 i 2) = S2 at hmem2 ⊢
  generalize r419_pointSet (P := 2) (Q := 4) m (r419_site 4 i 3) = S3 at hmem3 ⊢
  by_cases hv : v ∈ S0
  · simp [hv, hmem1 hv, hmem2 hv, hmem3 hv]
  · simp [hv]

private theorem r419_hzero (m : ((Fin 4 → ZMod 2) → ZMod 2)) (i : ℕ) (hi : i < 2)
    (hA : ¬(m (r419_site 2 i 0) = m (r419_site 2 i 1)
      ∧ m (r419_site 2 i 1) = m (r419_site 2 i 2)
      ∧ m (r419_site 2 i 2) = m (r419_site 2 i 3))) (v : ZMod 4) :
    (if v ∈ r419_pointSet (P := 2) (Q := 4) m (r419_site 4 i 0) then (1 : ℝ) else 0)
      * (if v ∈ r419_pointSet (P := 2) (Q := 4) m (r419_site 4 i 1) then (1 : ℝ) else 0)
      * (if v ∈ r419_pointSet (P := 2) (Q := 4) m (r419_site 4 i 2) then (1 : ℝ) else 0)
      * (if v ∈ r419_pointSet (P := 2) (Q := 4) m (r419_site 4 i 3) then (1 : ℝ) else 0)
    = 0 := by
  have hr0 := r419_z_mem m i 0 hi v
  have hr1 := r419_z_mem m i 1 hi v
  have hr2 := r419_z_mem m i 2 hi v
  have hr3 := r419_z_mem m i 3 hi v
  generalize r419_pointSet (P := 2) (Q := 4) m (r419_site 4 i 0) = S0 at hr0 ⊢
  generalize r419_pointSet (P := 2) (Q := 4) m (r419_site 4 i 1) = S1 at hr1 ⊢
  generalize r419_pointSet (P := 2) (Q := 4) m (r419_site 4 i 2) = S2 at hr2 ⊢
  generalize r419_pointSet (P := 2) (Q := 4) m (r419_site 4 i 3) = S3 at hr3 ⊢
  by_cases h1 : v ∈ S0
  · by_cases h2 : v ∈ S1
    · by_cases h3 : v ∈ S2
      · by_cases h4 : v ∈ S3
        · exact absurd ⟨(hr0 h1).symm.trans (hr1 h2),
            (hr1 h2).symm.trans (hr2 h3),
            (hr2 h3).symm.trans (hr3 h4)⟩ hA
        · simp [h4]
      · simp [h3]
    · simp [h2]
  · simp [h1]

private theorem r419_hX_emb (m : ((Fin 4 → ZMod 2) → ZMod 2)) (i : ℕ)
    (hi : i < 2) :
    ∑ v : ZMod 4,
      (if v ∈ r419_pointSet (P := 2) (Q := 4) m (r419_site 4 i 0) then (1 : ℝ) else 0)
      * (if v ∈ r419_pointSet (P := 2) (Q := 4) m (r419_site 4 i 1) then (1 : ℝ) else 0)
      * (if v ∈ r419_pointSet (P := 2) (Q := 4) m (r419_site 4 i 2) then (1 : ℝ) else 0)
      * (if v ∈ r419_pointSet (P := 2) (Q := 4) m (r419_site 4 i 3) then (1 : ℝ) else 0)
    = 2 * r419_agree i m := by
  by_cases hA : m (r419_site 2 i 0) = m (r419_site 2 i 1)
      ∧ m (r419_site 2 i 1) = m (r419_site 2 i 2)
      ∧ m (r419_site 2 i 2) = m (r419_site 2 i 3)
  · rw [Finset.sum_congr rfl (fun v _ => r419_hmem m i hi hA v),
      ← Finset.sum_filter]
    have hfil : (Finset.univ.filter
        (fun v : ZMod 4 => v ∈ r419_pointSet (P := 2) (Q := 4)
          m (r419_site 4 i 0)))
        = r419_pointSet (P := 2) (Q := 4) m (r419_site 4 i 0) := by
      ext v; simp
    rw [hfil, Finset.sum_const, nsmul_eq_mul, mul_one,
      r419_stack_card_emb m i 0 hi, r419_agree]
    simp [hA]
  · rw [Finset.sum_eq_zero (fun v _ => r419_hzero m i hi hA v), r419_agree]
    simp [hA]

private theorem r419_hX_free (m : ((Fin 4 → ZMod 2) → ZMod 2)) :
    ∑ v : ZMod 4,
      (if v ∈ r419_pointSet (P := 2) (Q := 4) m (r419_site 4 2 0) then (1 : ℝ) else 0)
      * (if v ∈ r419_pointSet (P := 2) (Q := 4) m (r419_site 4 2 1) then (1 : ℝ) else 0)
      * (if v ∈ r419_pointSet (P := 2) (Q := 4) m (r419_site 4 2 2) then (1 : ℝ) else 0)
      * (if v ∈ r419_pointSet (P := 2) (Q := 4) m (r419_site 4 2 3) then (1 : ℝ) else 0)
    = 4 := by
  have hfree : ∀ kk : ℕ,
      r419_pointSet (P := 2) (Q := 4) m (r419_site 4 2 kk) = Finset.univ := by
    intro kk
    simp only [r419_pointSet, r419_face2_free kk, dite_false]
  rw [hfree 0, hfree 1, hfree 2, hfree 3]
  simp only [Finset.mem_univ, ite_true, mul_one]
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, ZMod.card]
  norm_num

/-! ### 6. The per-face block function and its option sum -/

private def r419_g (k : ℝ) (m : ((Fin 4 → ZMod 2) → ZMod 2)) (i : ℕ)
    (o : Option (ZMod 4)) : ℝ :=
  (match o with | none => (1 : ℝ) | some _ => k * ((4 : ℕ) : ℝ) ^ 3)
  * (match o with
     | none =>
         (((r419_pointSet (P := 2) (Q := 4) m (r419_site 4 i 0)).card : ℕ) : ℝ)
       * (((r419_pointSet (P := 2) (Q := 4) m (r419_site 4 i 1)).card : ℕ) : ℝ)
       * (((r419_pointSet (P := 2) (Q := 4) m (r419_site 4 i 2)).card : ℕ) : ℝ)
       * (((r419_pointSet (P := 2) (Q := 4) m (r419_site 4 i 3)).card : ℕ) : ℝ)
     | some v =>
         (if v ∈ r419_pointSet (P := 2) (Q := 4) m (r419_site 4 i 0)
            then (1 : ℝ) else 0)
       * (if v ∈ r419_pointSet (P := 2) (Q := 4) m (r419_site 4 i 1)
            then (1 : ℝ) else 0)
       * (if v ∈ r419_pointSet (P := 2) (Q := 4) m (r419_site 4 i 2)
            then (1 : ℝ) else 0)
       * (if v ∈ r419_pointSet (P := 2) (Q := 4) m (r419_site 4 i 3)
            then (1 : ℝ) else 0))

private theorem r419_g_sum (k : ℝ) (m : ((Fin 4 → ZMod 2) → ZMod 2))
    (i : ℕ) (hi : i < 3) :
    ∑ o ∈ r419_opts, r419_g k m i o
      = if i < 2 then 16 + 128 * k * r419_agree i m else 256 + 256 * k := by
  have hnone : none ∉ Finset.univ.image
      (Option.some : ZMod 4 → Option (ZMod 4)) := by
    intro h
    obtain ⟨_, _, hv⟩ := Finset.mem_image.mp h
    cases hv
  have hgn : r419_g k m i none
      = (((r419_pointSet (P := 2) (Q := 4) m (r419_site 4 i 0)).card : ℕ) : ℝ)
        * (((r419_pointSet (P := 2) (Q := 4) m (r419_site 4 i 1)).card : ℕ) : ℝ)
        * (((r419_pointSet (P := 2) (Q := 4) m (r419_site 4 i 2)).card : ℕ) : ℝ)
        * (((r419_pointSet (P := 2) (Q := 4) m (r419_site 4 i 3)).card : ℕ) : ℝ) := by
    simp only [r419_g, one_mul]
  have hsplit : ∑ o ∈ r419_opts, r419_g k m i o
      = r419_g k m i none + ∑ v : ZMod 4, r419_g k m i (some v) := by
    rw [r419_opts, Finset.sum_insert hnone,
      Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
  rw [hsplit, hgn]
  have hsum : ∑ v : ZMod 4, r419_g k m i (some v)
      = k * ((4 : ℕ) : ℝ) ^ 3 * ∑ v : ZMod 4,
          (if v ∈ r419_pointSet (P := 2) (Q := 4) m (r419_site 4 i 0) then (1 : ℝ) else 0)
          * (if v ∈ r419_pointSet (P := 2) (Q := 4) m (r419_site 4 i 1) then (1 : ℝ) else 0)
          * (if v ∈ r419_pointSet (P := 2) (Q := 4) m (r419_site 4 i 2) then (1 : ℝ) else 0)
          * (if v ∈ r419_pointSet (P := 2) (Q := 4) m (r419_site 4 i 3) then (1 : ℝ) else 0) := by
    rw [Finset.mul_sum]; rfl
  rw [hsum]
  by_cases hi2 : i < 2
  · simp only [hi2, ite_true]
    rw [r419_stack_card_emb m i 0 hi2, r419_stack_card_emb m i 1 hi2,
      r419_stack_card_emb m i 2 hi2, r419_stack_card_emb m i 3 hi2,
      r419_hX_emb m i hi2]
    ring
  · have hi2' : i = 2 := by omega
    subst hi2'
    simp only [show ¬((2 : ℕ) < 2) by omega, ite_false]
    rw [r419_stack_card_free m 2 0 rfl, r419_stack_card_free m 2 1 rfl,
      r419_stack_card_free m 2 2 rfl, r419_stack_card_free m 2 3 rfl,
      r419_hX_free m]
    ring

/-! ### 7. The window assembly -/

private theorem r419_site_doorsum (m : ((Fin 4 → ZMod 2) → ZMod 2)) (i kk : ℕ)
    (hi : i < 3) (hkk : kk < 4) (σ : ℕ → Option (ZMod 4)) :
    ∑ u ∈ r419_pointSet (P := 2) (Q := 4) m (r419_site 4 i kk),
      r419_doorF 3 σ (r419_site 4 i kk) u
      = match σ i with
      | none =>
          (((r419_pointSet (P := 2) (Q := 4) m (r419_site 4 i kk)).card : ℕ) : ℝ)
      | some v =>
          if v ∈ r419_pointSet (P := 2) (Q := 4) m (r419_site 4 i kk)
            then (1 : ℝ) else 0 := by
  rw [Finset.sum_congr rfl (fun u _ =>
    r419_doorF_site (by omega : 2 ≤ 4) 3 (by omega : 3 ≤ 4) σ i kk hi hkk u)]
  cases σ i with
  | none => simp
  | some v => simp

private theorem r419_face_block (k : ℝ) (m : ((Fin 4 → ZMod 2) → ZMod 2)) (i : ℕ)
    (hi : i < 3) (σ : ℕ → Option (ZMod 4)) :
    (match σ i with | none => (1 : ℝ) | some _ => k * ((4 : ℕ) : ℝ) ^ 3)
      * ∏ kk ∈ Finset.range 4,
          ∑ u ∈ r419_pointSet (P := 2) (Q := 4) m (r419_site 4 i kk),
            r419_doorF 3 σ (r419_site 4 i kk) u
      = r419_g k m i (σ i) := by
  rw [Finset.prod_congr rfl (fun kk hkk =>
    r419_site_doorsum m i kk hi (Finset.mem_range.mp hkk) σ)]
  rw [Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_zero, one_mul]
  cases σ i with
  | none => simp only [r419_g]
  | some v => simp only [r419_g]

private theorem r419_doorSums (m : ((Fin 4 → ZMod 2) → ZMod 2))
    (σ : ℕ → Option (ZMod 4)) :
    ∏ y : Fin 4 → ZMod 4,
      ∑ u ∈ r419_pointSet (P := 2) (Q := 4) m y, r419_doorF 3 σ y u
    = (∏ i ∈ Finset.range 3, ∏ kk ∈ Finset.range 4,
        ∑ u ∈ r419_pointSet (P := 2) (Q := 4) m (r419_site 4 i kk),
          r419_doorF 3 σ (r419_site 4 i kk) u) * r419_RC := by
  have hout : ∀ y ∈ Finset.univ \ r419_E (Q := 4) 3,
      ∑ u ∈ r419_pointSet (P := 2) (Q := 4) m y, r419_doorF 3 σ y u
      = r419_rcard y := by
    intro y hy
    have hne : ∀ i ∈ Finset.range 3, ∀ kk ∈ Finset.range 4,
        r419_site 4 i kk ≠ y := by
      intro i hi kk hkk hcon
      exact (Finset.mem_sdiff.mp hy).2
        (Finset.mem_image.mpr ⟨(i, kk), Finset.mem_product.mpr ⟨hi, hkk⟩, hcon⟩)
    rw [Finset.sum_congr rfl (fun u _ => r419_doorF_out 3 σ y u hne),
      Finset.sum_const, nsmul_eq_mul, mul_one, r419_card_at m y]
  have hunion : (Finset.univ : Finset (Fin 4 → ZMod 4))
      = r419_E (Q := 4) 3 ∪ (Finset.univ \ r419_E (Q := 4) 3) := by
    ext y; simp
  conv_lhs => rw [hunion]
  rw [Finset.prod_union (Finset.disjoint_left.mpr (fun _ hx hy => (Finset.mem_sdiff.mp hy).2 hx)),
    Finset.prod_congr rfl hout]
  congr 1
  rw [r419_E, Finset.prod_image (fun p hp p' hp' hpp =>
    r419_E_inj (by omega : 2 ≤ 4) 3 (by omega : 3 ≤ 4) p p' hp hp' hpp),
    Finset.prod_product]

private theorem r419_sigma_close (k : ℝ) (m : ((Fin 4 → ZMod 2) → ZMod 2)) :
    ∑ σ ∈ Fintype.piFinset (fun _ : Fin 3 => r419_opts (Q := 4)),
      ∑ j ∈ Fintype.piFinset (r419_pointSet (P := 2) (Q := 4) m),
        ∏ i : Fin 3, r419_W k i.1 (σ i) j
    = r419_RC * (16 + 128 * k * r419_agree 0 m)
      * (16 + 128 * k * r419_agree 1 m) * (256 + 256 * k) := by
  have hval : ∀ σ : Fin 3 → Option (ZMod 4),
      ∑ j ∈ Fintype.piFinset (r419_pointSet (P := 2) (Q := 4) m),
        ∏ i : Fin 3, r419_W k i.1 (σ i) j
      = (∏ i : Fin 3, r419_g k m i.1 (σ i)) * r419_RC := by
    intro σ
    let σ' : ℕ → Option (ZMod 4) := fun i => if h : i < 3 then σ ⟨i, h⟩ else none
    have hprod : ∀ j, (∏ i : Fin 3, r419_W k i.1 (σ i) j)
        = ∏ i ∈ Finset.range 3, r419_W k i (σ' i) j := by
      intro j
      rw [Fin.prod_univ_three, Finset.prod_range_succ, Finset.prod_range_succ,
        Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
      simp [σ']
    rw [Finset.sum_congr rfl (fun j _ => hprod j),
      r419_sigma_sum k (by omega : 2 ≤ 4) 3 (by omega : 3 ≤ 4) σ' m,
      r419_doorSums m σ', ← mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    trans (∏ i ∈ Finset.range 3, r419_g k m i (σ' i))
    · exact Finset.prod_congr rfl (fun i hi => by
        convert r419_face_block k m i (Finset.mem_range.mp hi) σ'
        cases σ' i <;> rfl)
    · rw [Fin.prod_univ_three, Finset.prod_range_succ, Finset.prod_range_succ,
        Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
      simp only [σ', Fin.val_zero, Fin.val_one, Fin.val_two,
        show (0 : ℕ) < 3 by omega, show (1 : ℕ) < 3 by omega,
        show (2 : ℕ) < 3 by omega, dite_true]
      rfl
  rw [Finset.sum_congr rfl (fun σ _ => hval σ), ← Finset.sum_mul,
    ← Finset.prod_univ_sum, Fin.prod_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  rw [r419_g_sum k m 0 (by omega), r419_g_sum k m 1 (by omega),
    r419_g_sum k m 2 (by omega)]
  simp only [show (0 : ℕ) < 2 by omega, show (1 : ℕ) < 2 by omega,
    show ¬((2 : ℕ) < 2) by omega, ite_true, ite_false]
  ring

private theorem r419_fiber_law (β k : ℝ) (hβ : β ≠ 0) (hk : 0 < k)
    (m : ((Fin 4 → ZMod 2) → ZMod 2)) :
    ∑ j ∈ Finset.univ.filter
        (fun j : ((Fin 4 → ZMod 4) → ZMod 4) =>
          r394_cfgProj (L := 2) (L' := 4) j = m),
      Real.exp (-(β * r410_sumV β k 3 4 j))
    = r419_RC * (16 + 128 * k * r419_agree 0 m)
      * (16 + 128 * k * r419_agree 1 m) * (256 + 256 * k) := by
  have hbt : ∀ j : ((Fin 4 → ZMod 4) → ZMod 4),
      Real.exp (-(β * r410_sumV β k 3 4 j))
      = ∏ i : Fin 3, ∑ o ∈ r419_opts (Q := 4), r419_W k i.1 o j := by
    intro j
    rw [r410_boltzmann β k hβ (le_of_lt hk) 3 j, Fin.prod_univ_three,
      Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_zero, one_mul]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    rw [r419_W_sum k 0 j, r419_W_sum k 1 j, r419_W_sum k 2 j]
    rfl
  rw [r419_fiber_eq_pi m,
    Finset.sum_congr rfl (fun j _ => hbt j),
    Finset.sum_congr rfl (fun j _ =>
      Finset.prod_univ_sum (fun _ : Fin 3 => r419_opts (Q := 4))
        (fun (i : Fin 3) (o : Option (ZMod 4)) => r419_W k i.1 o j)),
    Finset.sum_comm]
  exact r419_sigma_close k m

/-! ### 8. The witnesses and the no-go stone -/

private def r419_m0 : ((Fin 4 → ZMod 2) → ZMod 2) := fun _ => 0

private def r419_m1 : ((Fin 4 → ZMod 2) → ZMod 2) :=
  fun x => if x = r419_site 2 0 1 then 1 else 0

private theorem r419_agree_m0 (i : ℕ) : r419_agree i r419_m0 = 1 := by
  simp [r419_agree, r419_m0]

private theorem r419_site0x_ne {kk : ℕ} (hkk : kk < 4) (hne : kk ≠ 1) :
    r419_site 2 0 kk ≠ r419_site 2 0 1 := by
  intro hcon
  have hinj := r419_site_inj (by omega : 2 ≤ 2) (by omega : 0 < 2)
    (by omega : 0 < 2) hkk (by omega : 1 < 4) hcon
  exact absurd hinj.2 hne

private theorem r419_site1x_ne (kk : ℕ) (hkk : kk < 4) :
    r419_site 2 1 kk ≠ r419_site 2 0 1 := by
  intro hcon
  have hinj := r419_site_inj (by omega : 2 ≤ 2) (by omega : 1 < 2)
    (by omega : 0 < 2) hkk (by omega : 1 < 4) hcon
  exact absurd hinj.1 (by omega)

private theorem r419_agree0_m1 : r419_agree 0 r419_m1 = 0 := by
  have h0 : r419_m1 (r419_site 2 0 0) = 0 := by
    simp [r419_m1, r419_site0x_ne (by omega : 0 < 4) (by omega : (0 : ℕ) ≠ 1)]
  have h1 : r419_m1 (r419_site 2 0 1) = 1 := by
    simp [r419_m1]
  have h2 : r419_m1 (r419_site 2 0 2) = 0 := by
    simp [r419_m1, r419_site0x_ne (by omega : 2 < 4) (by omega : (2 : ℕ) ≠ 1)]
  have h3 : r419_m1 (r419_site 2 0 3) = 0 := by
    simp [r419_m1, r419_site0x_ne (by omega : 3 < 4) (by omega : (3 : ℕ) ≠ 1)]
  simp [r419_agree, h0, h1, h2, h3]

private theorem r419_agree1_m1 : r419_agree 1 r419_m1 = 1 := by
  have h0 : r419_m1 (r419_site 2 1 0) = 0 := by simp [r419_m1, r419_site1x_ne 0 (by omega)]
  have h1 : r419_m1 (r419_site 2 1 1) = 0 := by simp [r419_m1, r419_site1x_ne 1 (by omega)]
  have h2 : r419_m1 (r419_site 2 1 2) = 0 := by simp [r419_m1, r419_site1x_ne 2 (by omega)]
  have h3 : r419_m1 (r419_site 2 1 3) = 0 := by simp [r419_m1, r419_site1x_ne 3 (by omega)]
  simp [r419_agree, h0, h1, h2, h3]

attribute [irreducible] r419_RC

theorem r419_window_no_go (β k : ℝ) (hβ : β ≠ 0) (hk : 0 < k) :
    ¬ r402_FiberRider (fun M g => r410_sumV β k 3 M g) β := by
  intro hrider
  obtain ⟨c, hc⟩ := hrider 2 4
  have hc0 : ∑ j ∈ Finset.univ.filter
        (fun j : ((Fin 4 → ZMod 4) → ZMod 4) =>
          r394_cfgProj (L := 2) (L' := 4) j = r419_m0),
      Real.exp (-(β * r410_sumV β k 3 4 j))
      = c * Real.exp (-(β * r410_sumV β k 3 2 r419_m0)) := hc r419_m0
  have hc1 : ∑ j ∈ Finset.univ.filter
        (fun j : ((Fin 4 → ZMod 4) → ZMod 4) =>
          r394_cfgProj (L := 2) (L' := 4) j = r419_m1),
      Real.exp (-(β * r410_sumV β k 3 4 j))
      = c * Real.exp (-(β * r410_sumV β k 3 2 r419_m1)) := hc r419_m1
  rw [r419_fiber_law β k hβ hk r419_m0, r419_agree_m0 0, r419_agree_m0 1] at hc0
  rw [r419_fiber_law β k hβ hk r419_m1, r419_agree0_m1, r419_agree1_m1] at hc1
  have hw0 : Real.exp (-(β * r410_sumV β k 3 2 r419_m0)) = (1 + 8 * k) ^ 3 := by
    have h' : Real.exp (-(β * r410_sumV β k 3 2 r419_m0))
        = ∏ i ∈ Finset.range 3,
            (1 + k * ((2 : ℕ) : ℝ) ^ 3 * r419_agree i r419_m0) :=
      r410_boltzmann β k hβ (le_of_lt hk) 3 r419_m0
    rw [h', Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_zero, one_mul,
      r419_agree_wrap, r419_agree_m0 0, r419_agree_m0 1]
    norm_num
    ring
  have hw1 : Real.exp (-(β * r410_sumV β k 3 2 r419_m1)) = 1 + 8 * k := by
    have h' : Real.exp (-(β * r410_sumV β k 3 2 r419_m1))
        = ∏ i ∈ Finset.range 3,
            (1 + k * ((2 : ℕ) : ℝ) ^ 3 * r419_agree i r419_m1) :=
      r410_boltzmann β k hβ (le_of_lt hk) 3 r419_m1
    rw [h', Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_zero, one_mul,
      r419_agree_wrap, r419_agree0_m1, r419_agree1_m1]
    norm_num
    ring
  rw [hw0] at hc0
  rw [hw1] at hc1
  have hmid : r419_RC * (16 + 128 * k * 1) * (16 + 128 * k * 1) * (256 + 256 * k)
      = (r419_RC * (16 + 128 * k * 0) * (16 + 128 * k * 1) * (256 + 256 * k))
        * (1 + 8 * k) ^ 2 := by
    calc r419_RC * (16 + 128 * k * 1) * (16 + 128 * k * 1) * (256 + 256 * k)
        = c * (1 + 8 * k) ^ 3 := hc0
      _ = (c * (1 + 8 * k)) * (1 + 8 * k) ^ 2 := by ring
      _ = (r419_RC * (16 + 128 * k * 0) * (16 + 128 * k * 1) * (256 + 256 * k))
          * (1 + 8 * k) ^ 2 := by rw [← hc1]
  have hRC_pos := r419_RC_pos
  generalize r419_RC = RC at hmid hRC_pos
  have hzero : 256 * RC * (1 + 8 * k) * (256 + 256 * k) * (8 * k * (1 + 8 * k)) = 0 := by
    linear_combination -hmid
  have hpos : (0 : ℝ) < 256 * RC * (1 + 8 * k) * (256 + 256 * k) * (8 * k * (1 + 8 * k)) := by
    have h18 : (0 : ℝ) < 1 + 8 * k := by linarith
    have h8k : (0 : ℝ) < 8 * k := by linarith
    have hD : (0 : ℝ) < 256 + 256 * k := by linarith
    have h256 : (0 : ℝ) < 256 := by linarith
    exact mul_pos (mul_pos (mul_pos (mul_pos h256 hRC_pos) h18) hD) (mul_pos h8k h18)
  linarith

/-! ### 9. The diagonal and the tetrad -/

private theorem r419_zmodE_self {P : ℕ} [NeZero P] (x : Fin 4 → ZMod P) :
    zmodE (L := P) (L' := P) x = x := by
  funext k
  simp only [zmodE, ZMod.natCast_zmod_val]

private theorem r419_cfg_self {P : ℕ} [NeZero P] [Fact (P ∣ P)]
    (m : ((Fin 4 → ZMod P) → ZMod P)) :
    r394_cfgProj (L := P) (L' := P) m = m := by
  funext x
  simp only [r394_cfgProj, r419_zmodE_self, ZMod.cast_id', id_eq]

theorem r419_diagonal_any (β k : ℝ) (P : ℕ) [NeZero P] [Fact (P ∣ P)] (n : ℕ) :
    ∃ c, ∀ m : ((Fin 4 → ZMod P) → ZMod P),
      ∑ j ∈ Finset.univ.filter
        (fun j : ((Fin 4 → ZMod P) → ZMod P) =>
          r394_cfgProj (L := P) (L' := P) j = m),
        Real.exp (-(β * r410_sumV β k n P j))
      = c * Real.exp (-(β * r410_sumV β k n P m)) := by
  refine ⟨1, fun m => ?_⟩
  have hfil : Finset.univ.filter
      (fun j : ((Fin 4 → ZMod P) → ZMod P) =>
        r394_cfgProj (L := P) (L' := P) j = m) = {m} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      r419_cfg_self]
  rw [hfil, Finset.sum_singleton, one_mul]

/-! ### 10. The k = 0 blanket and the window tetrad -/

theorem r419_blanket_zero (β : ℝ) :
    r402_FiberRider (fun M g => r410_sumV β 0 3 M g) β := by
  intro P Q _ _ _
  obtain ⟨c, hc⟩ := r403_fiberRider_uniform β P Q
  refine ⟨c, fun m => ?_⟩
  have h := hc m
  simp only [r410_uniform_of_zero]
  exact h

theorem r419_window_tetrad (P Q n : ℕ) (hPQ : P ∣ Q) (hP0 : P ≠ 0)
    (hQ0 : Q ≠ 0) :
    P = 1 ∨ P = Q ∨ n ≤ P ∨ (2 ≤ P ∧ P < n ∧ P < Q) := by
  by_cases h1 : P = 1
  · exact Or.inl h1
  by_cases h2 : P = Q
  · exact Or.inr (Or.inl h2)
  by_cases h3 : n ≤ P
  · exact Or.inr (Or.inr (Or.inl h3))
  have hPQ' : P ≤ Q := Nat.le_of_dvd (Nat.pos_of_ne_zero hQ0) hPQ
  exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))

end GaugeCylinderWindow
end
