/-
  R405 — THE TILT STONE
  (THE SEVENTY-FOURTH INFINITE-VOLUME STONE; 220TH MODULE.)

  1. THE FAMILY & BOLTZMANN PRODUCT (§1): `r405_tiltV`, `r405_boltzmann_prod`.
  2. THE 1-D LIFT LAW (§2): `r405_lift_sum`.
  3. THE FIBRE AS A PI-FINSET (§3): `r405_pointSet`, `r405_fiber_eq_pi`.
  4. THE FIBRE SUM & RIDER (§4): `r405_fiberConst`, `r405_fiber_sum`,
     `r405_fiberRider_tilt`.
  5. THE UNCONDITIONAL EXTENSION (§5): `r405_sigmaRider_tilt`,
     `r405_pmf_fiber_sum`, `r405_mu_box_eq`, `r405_mu_cyl_eq`,
     `r405_mu_univ`, `r405_mu_unique`.
  6. NON-UNIFORMITY & UNIFORM RE-DERIVATION (§6): `r405_nonuniform`,
     `r405_uniform_of_zero`, `r405_fiberRider_uniform_rederived`.

  Baseline: defe567 (R404 GaugeCylinderGibbs green, 219/219, 0 warnings,
  8/8 notary clean). Target: 220/220.
-/

import YangMills.DualBook.GaugeCylinderGibbs
import Mathlib

noncomputable section
open scoped Classical ENNReal
namespace GaugeCylinderTilt
open MeasureTheory GaugeThread CylinderZMod GaugeCylinderMeasure
  GaugeCylinderMarginal GaugeCylinderFiber GaugeCylinderPremeasure
  GaugeCylinderAlgebra GaugeCylinderOuter GaugeCylinderCaratheodory
  GaugeCylinderGibbs

/-! ### 1. The family and its pointwise product -/

def r405_tiltV (γ : ℝ) (M : ℕ) (g : ((Fin 4 → ZMod M) → ZMod M)) : ℝ :=
  if h : 0 < M then
    letI : NeZero M := ⟨h.ne'⟩
    γ * ∑ y : Fin 4 → ZMod M, ((g y).val : ℝ)
  else 0

private theorem r405_tiltV_eq (γ : ℝ) {M : ℕ} [NeZero M]
    (g : ((Fin 4 → ZMod M) → ZMod M)) :
    r405_tiltV γ M g = γ * ∑ y : Fin 4 → ZMod M, ((g y).val : ℝ) := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  simp [r405_tiltV, hM]

theorem r405_boltzmann_prod (γ β : ℝ) {M : ℕ} [NeZero M]
    (g : ((Fin 4 → ZMod M) → ZMod M)) :
    Real.exp (-(β * r405_tiltV γ M g))
      = ∏ y : Fin 4 → ZMod M,
          Real.exp (-(β * γ) * ((g y).val : ℝ)) := by
  have h : -(β * r405_tiltV γ M g)
      = -(β * γ) * ∑ y : Fin 4 → ZMod M, ((g y).val : ℝ) := by
    rw [r405_tiltV_eq]
    ring
  rw [h, Finset.mul_sum, Real.exp_sum]

/-! ### 2. The one-dimensional lift law (the geometric coarsening) -/

theorem r405_lift_sum {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (t : ℝ) (a : ZMod P) :
    ∑ v ∈ Finset.univ.filter (fun v : ZMod Q => ZMod.cast v = a),
        Real.exp (-t * ((v : ZMod Q).val : ℝ))
      = Real.exp (-t * ((a : ZMod P).val : ℝ))
        * ∑ j ∈ Finset.range (Q / P),
            Real.exp (-t * ((j * P : ℕ) : ℝ)) := by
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
  rw [hfin, Finset.sum_image hinj]
  have hval : ∀ j ∈ Finset.range (Q / P),
      (((a.val + j * P : ℕ) : ZMod Q).val : ℕ) = a.val + j * P := by
    intro j hj
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hb j (Finset.mem_range.mp hj))]
  rw [Finset.sum_congr rfl (fun j hj => by rw [hval j hj])]
  have hsplit : ∀ j ∈ Finset.range (Q / P),
      Real.exp (-t * ((a.val + j * P : ℕ) : ℝ))
        = Real.exp (-t * ((a.val : ℕ) : ℝ))
          * Real.exp (-t * ((j * P : ℕ) : ℝ)) := by
    intro j _
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [Finset.sum_congr rfl (fun j hj => hsplit j hj), ← Finset.mul_sum]

/-! ### 3. The fibre as a pi-finset -/

private def r405_pointSet {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P)) (y : Fin 4 → ZMod Q) :
    Finset (ZMod Q) :=
  if h : ∃ x : Fin 4 → ZMod P, zmodE x = y then
    Finset.univ.filter (fun v : ZMod Q => ZMod.cast v = m (Classical.choose h))
  else Finset.univ

private theorem r405_fiber_eq_pi {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P)) :
    (Finset.univ.filter
        (fun k : ((Fin 4 → ZMod Q) → ZMod Q) =>
          r394_cfgProj (L := P) (L' := Q) k = m))
      = Fintype.piFinset (r405_pointSet m) := by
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
      simp only [r405_pointSet, hx, dite_true]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcast⟩
    · simp only [r405_pointSet, hx, dite_false]
      exact Finset.mem_univ _
  · intro hk
    funext x
    have hx : ∃ x' : Fin 4 → ZMod P,
        zmodE (L := P) (L' := Q) x' = zmodE (L := P) (L' := Q) x := ⟨x, rfl⟩
    have hmem := hk (zmodE x)
    simp only [r405_pointSet, hx, dite_true] at hmem
    have hcast : ZMod.cast (k (zmodE x)) = m (Classical.choose hx) :=
      (Finset.mem_filter.mp hmem).2
    have hxe : Classical.choose hx = x :=
      r334_zmod_e_injective (Classical.choose_spec hx)
    rw [hxe] at hcast
    exact hcast

/-! ### 4. The fibre sum and the rider -/

def r405_fiberConst (γ β : ℝ) {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)] :
    ℝ :=
  (∏ _ : Fin 4 → ZMod P,
      ∑ j ∈ Finset.range (Q / P),
        Real.exp (-(β * γ) * ((j * P : ℕ) : ℝ)))
    * ∏ _ ∈ Finset.univ \ Finset.univ.image (zmodE (L := P) (L' := Q)),
      ∑ v : ZMod Q, Real.exp (-(β * γ) * ((v : ZMod Q).val : ℝ))

theorem r405_fiber_sum (γ β : ℝ) {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P)) :
    ∑ k ∈ Finset.univ.filter
        (fun k => r394_cfgProj (L := P) (L' := Q) k = m),
      Real.exp (-(β * r405_tiltV γ Q k))
      = r405_fiberConst (P := P) (Q := Q) γ β * Real.exp (-(β * r405_tiltV γ P m)) := by
  rw [Finset.sum_congr rfl (fun k _ => r405_boltzmann_prod γ β k),
    r405_fiber_eq_pi m]
  rw [← Finset.prod_univ_sum (f := fun (_ : Fin 4 → ZMod Q) (v : ZMod Q) => Real.exp (-(β * γ) * ((v : ZMod Q).val : ℝ)))]
  set img : Finset (Fin 4 → ZMod Q) :=
    Finset.univ.image (zmodE (L := P) (L' := Q)) with himg
  have hun : img ∪ (Finset.univ \ img) = Finset.univ :=
    Finset.union_sdiff_of_subset (Finset.subset_univ img)
  have hdisj : Disjoint img (Finset.univ \ img) :=
    Finset.disjoint_right.mpr fun _ ha => (Finset.mem_sdiff.mp ha).2
  have hP1 : ∏ y ∈ img,
      ∑ v ∈ r405_pointSet m y,
        Real.exp (-(β * γ) * ((v : ZMod Q).val : ℝ))
    = ∏ x : Fin 4 → ZMod P,
        (Real.exp (-(β * γ) * ((m x).val : ℝ))
          * ∑ j ∈ Finset.range (Q / P),
              Real.exp (-(β * γ) * ((j * P : ℕ) : ℝ))) := by
    rw [Finset.prod_image (fun x _ y _ hxy => r334_zmod_e_injective hxy)]
    refine Finset.prod_congr rfl fun x _ => ?_
    have hx : ∃ x' : Fin 4 → ZMod P,
        zmodE (L := P) (L' := Q) x' = zmodE (L := P) (L' := Q) x := ⟨x, rfl⟩
    simp only [r405_pointSet, hx, dite_true]
    have hxe : Classical.choose hx = x :=
      r334_zmod_e_injective (Classical.choose_spec hx)
    rw [hxe]
    exact r405_lift_sum (β * γ) (m x)
  have hP2 : ∏ y ∈ Finset.univ \ img,
      ∑ v ∈ r405_pointSet m y,
        Real.exp (-(β * γ) * ((v : ZMod Q).val : ℝ))
    = ∏ _ ∈ Finset.univ \ img,
        ∑ v : ZMod Q,
          Real.exp (-(β * γ) * ((v : ZMod Q).val : ℝ)) := by
    refine Finset.prod_congr rfl fun y hy => ?_
    have hy' : y ∉ img := (Finset.mem_sdiff.mp hy).2
    have hnex : ¬∃ x : Fin 4 → ZMod P, zmodE x = y := by
      rintro ⟨x, hx⟩
      exact hy' (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, hx⟩)
    simp only [r405_pointSet, hnex, dite_false]
  rw [← hun, Finset.prod_union hdisj, hP1, hP2,
    Finset.prod_mul_distrib]
  have hE : ∏ x : Fin 4 → ZMod P,
      Real.exp (-(β * γ) * ((m x).val : ℝ))
    = Real.exp (-(β * r405_tiltV γ P m)) := by
    have hsum : ∑ x : Fin 4 → ZMod P, -(β * γ) * ((m x).val : ℝ)
        = -(β * r405_tiltV γ P m) := by
      rw [r405_tiltV_eq, ← Finset.mul_sum]
      ring
    rw [← hsum, Real.exp_sum]
  rw [hE, himg]
  simp only [r405_fiberConst]
  ring

theorem r405_fiberRider_tilt (γ β : ℝ) :
    r402_FiberRider (r405_tiltV γ) β := by
  intro P Q _ _ _
  exact ⟨r405_fiberConst (P := P) (Q := Q) γ β, fun m => r405_fiber_sum γ β m⟩

/-! ### 5. The engine, one line per stone (R404 read through the tilt) -/

theorem r405_sigmaRider_tilt (γ β : ℝ) :
    r402_SigmaRider (r405_tiltV γ) β :=
  r404_sigmaRider_gibbs (r405_tiltV γ) β (r405_fiberRider_tilt γ β)

theorem r405_pmf_fiber_sum (γ β : ℝ) {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (m : ((Fin 4 → ZMod P) → ZMod P)) :
    (r393_pmf (r405_tiltV γ) β P) m
      = ∑ z ∈ Finset.univ.filter
          (fun z => r394_cfgProj (L := P) (L' := Q) z = m),
        (r393_pmf (r405_tiltV γ) β Q) z :=
  r404_pmf_fiber_sum (r405_tiltV γ) β (r405_fiberRider_tilt γ β) m

theorem r405_mu_box_eq (γ β : ℝ) {M : ℕ} [NeZero M]
    (s : Finset ((Fin 4 → ZMod M) → ZMod M)) :
    r402_mu (r405_tiltV γ) β (r401_box M s)
      = r400_cylMass (r405_tiltV γ) β s :=
  r404_mu_box_eq (r405_tiltV γ) β (r405_fiberRider_tilt γ β) s

theorem r405_mu_cyl_eq (γ β : ℝ) {L : ℕ} [NeZero L]
    (g : ((Fin 4 → ZMod L) → ZMod L)) :
    r402_mu (r405_tiltV γ) β (r398_cyl g) = r398_cylMass (r405_tiltV γ) β g :=
  r404_mu_cyl_eq (r405_tiltV γ) β (r405_fiberRider_tilt γ β) g

theorem r405_mu_univ (γ β : ℝ) :
    r402_mu (r405_tiltV γ) β (Set.univ : Set r397_Thread) = 1 :=
  r404_mu_univ (r405_tiltV γ) β (r405_fiberRider_tilt γ β)

theorem r405_mu_unique (γ β : ℝ)
    (ν : @Measure r397_Thread r402_sigmaPos)
    (hν : ∀ (M : ℕ) [NeZero M]
      (s : Finset ((Fin 4 → ZMod M) → ZMod M)),
      ν (r401_box M s) = r400_cylMass (r405_tiltV γ) β s) :
    ∀ A, @MeasurableSet r397_Thread r402_sigmaPos A →
      ν A = r402_mu (r405_tiltV γ) β A :=
  r404_mu_unique (r405_tiltV γ) β (r405_fiberRider_tilt γ β) ν hν

/-! ### 6. Non-uniformity witnessed, uniformity re-derived -/

theorem r405_nonuniform (γ : ℝ) (hγ : γ ≠ 0) :
    r405_tiltV γ 2 (fun _ => 1) ≠ r396_uniformV 2 (fun _ => 1) := by
  have hval : ∀ _ : Fin 4 → ZMod 2,
      (((1 : ZMod 2).val : ℕ) : ℝ) = 1 := by
    intro _
    simp [ZMod.val_one]
  have hS : 0 < ∑ _ : Fin 4 → ZMod 2,
      (((1 : ZMod 2).val : ℕ) : ℝ) :=
    Finset.sum_pos (fun y _ => by rw [hval y]; exact zero_lt_one)
      ⟨fun _ => 0, Finset.mem_univ _⟩
  rw [r405_tiltV_eq]
  simp only [r396_uniformV]
  exact mul_ne_zero hγ (ne_of_gt hS)

theorem r405_uniform_of_zero (M : ℕ)
    (g : ((Fin 4 → ZMod M) → ZMod M)) :
    r405_tiltV 0 M g = r396_uniformV M g := by
  by_cases hM : 0 < M <;> simp [r405_tiltV, r396_uniformV, hM]

theorem r405_fiberRider_uniform_rederived (β : ℝ) :
    r402_FiberRider r396_uniformV β := by
  have heq : r405_tiltV 0 = r396_uniformV := by
    funext M g
    exact r405_uniform_of_zero M g
  rw [← heq]
  exact r405_fiberRider_tilt 0 β

end GaugeCylinderTilt
end
