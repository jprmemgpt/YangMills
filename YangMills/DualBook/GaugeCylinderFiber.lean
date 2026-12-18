/-
  R396 — THE COMPOSED FIBER STONE
  (THE SIXTY-FIFTH INFINITE-VOLUME STONE; 211TH MODULE).

  0. THE PROJECTION ADDITIVITY (§0): `r396_cfgProj_add`.
  1. THE PROJECTION ZERO LAW (§1): `r396_cfgProj_zero`.
  2. THE PROJECTION SUBTRACTION LAW (§2): `r396_cfgProj_sub`.
  3. THE COMPOSED FIBER LAW (§3): `r396_fiber_composed`.
  4. THE KERNEL-COSET CARD LAW (§4): `r396_fiber_card_eq`.
  5. THE UNIFORM FIBER LAW (§5): `r396_uniformV`, `r396_uniform_fiber_law`.
  6. THE CARD MULTIPLICATIVITY (§6): `r396_card_mult`.

  Baseline: 5f2a41e (R395 GaugeCylinderProjective green, 210/210, 0 warnings,
  8/8 notary clean). Target: 211/211.
-/

import YangMills.DualBook.CylinderZMod
import YangMills.DualBook.GaugeCylinderMarginal
import YangMills.DualBook.GaugeCylinderProjective

noncomputable section
open scoped Classical
namespace GaugeCylinderFiber
open CylinderZMod GaugeCylinderMarginal GaugeCylinderProjective

/-! ### 0. The projection additivity -/

theorem r396_cfgProj_add {L L' : ℕ} [NeZero L] [NeZero L'] [Fact (L ∣ L')]
    (g₁ g₂ : ((Fin 4 → ZMod L') → ZMod L')) :
    r394_cfgProj (L := L) (L' := L') (g₁ + g₂) = r394_cfgProj (L := L) (L' := L') g₁ + r394_cfgProj (L := L) (L' := L') g₂ := by
  funext x
  show (ZMod.cast ((g₁ + g₂) (zmodE x)) : ZMod L)
      = (ZMod.cast (g₁ (zmodE x)) : ZMod L) + (ZMod.cast (g₂ (zmodE x)) : ZMod L)
  rw [Pi.add_apply]
  have h := (ZMod.castHom (Fact.out : L ∣ L') (ZMod L)).map_add (g₁ (zmodE x)) (g₂ (zmodE x))
  simpa [ZMod.castHom_apply] using h

/-! ### 1. The projection zero law -/

theorem r396_cfgProj_zero {L L' : ℕ} [NeZero L] [NeZero L'] [Fact (L ∣ L')] :
    r394_cfgProj (L := L) (L' := L') (0 : ((Fin 4 → ZMod L') → ZMod L')) = 0 := by
  have h := r396_cfgProj_add (L := L) (L' := L') (0 : ((Fin 4 → ZMod L') → ZMod L'))
      (0 : ((Fin 4 → ZMod L') → ZMod L'))
  rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

/-! ### 2. The projection subtraction law -/

theorem r396_cfgProj_sub {L L' : ℕ} [NeZero L] [NeZero L'] [Fact (L ∣ L')]
    (a b : ((Fin 4 → ZMod L') → ZMod L')) :
    r394_cfgProj (L := L) (L' := L') (a - b) = r394_cfgProj (L := L) (L' := L') a - r394_cfgProj (L := L) (L' := L') b := by
  have h := r396_cfgProj_add (L := L) (L' := L') (a - b) b
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

/-! ### 3. The composed fiber law -/

theorem r396_fiber_composed
    (famV : (M : ℕ) → (((Fin 4 → ZMod M) → ZMod M) → ℝ))
    (β : ℝ) {L L' L'' : ℕ} [NeZero L] [NeZero L'] [NeZero L'']
    [Fact (L ∣ L')] [Fact (L' ∣ L'')] [Fact (L ∣ L'')] {c c' : ℝ}
    (hFiber : ∀ g : ((Fin 4 → ZMod L) → ZMod L),
      ∑ g' ∈ Finset.univ.filter (fun g' => r394_cfgProj (L := L) (L' := L') g' = g),
        Real.exp (-(β * famV L' g')) = c * Real.exp (-(β * famV L g)))
    (hFiber' : ∀ m : ((Fin 4 → ZMod L') → ZMod L'),
      ∑ g'' ∈ Finset.univ.filter (fun g'' => r394_cfgProj (L := L') (L' := L'') g'' = m),
        Real.exp (-(β * famV L'' g'')) = c' * Real.exp (-(β * famV L' m))) :
    ∀ g : ((Fin 4 → ZMod L) → ZMod L),
      ∑ g'' ∈ Finset.univ.filter (fun g'' => r394_cfgProj (L := L) (L' := L'') g'' = g),
        Real.exp (-(β * famV L'' g''))
      = (c * c') * Real.exp (-(β * famV L g)) := by
  have hcomp : ∀ g'' : ((Fin 4 → ZMod L'') → ZMod L''),
      r394_cfgProj (L := L) (L' := L') (r394_cfgProj (L := L') (L' := L'') g'')
        = r394_cfgProj (L := L) (L' := L'') g'' :=
    fun g'' => congrFun r395_cfgProj_comp g''
  intro g
  have hSplit :
      ∑ g'' ∈ Finset.univ.filter
          (fun g'' => r394_cfgProj (L := L) (L' := L'') g'' = g),
        Real.exp (-(β * famV L'' g''))
      = ∑ m : ((Fin 4 → ZMod L') → ZMod L'),
          ∑ g'' ∈ Finset.univ.filter
              (fun g'' => r394_cfgProj (L := L') (L' := L'') g'' = m),
            if r394_cfgProj (L := L) (L' := L'') g'' = g
              then Real.exp (-(β * famV L'' g'')) else 0 := by
    have h1 : ∀ g'' : ((Fin 4 → ZMod L'') → ZMod L''),
        (∑ m : ((Fin 4 → ZMod L') → ZMod L'),
          if r394_cfgProj (L := L') (L' := L'') g'' = m
            then (if r394_cfgProj (L := L) (L' := L'') g'' = g
              then Real.exp (-(β * famV L'' g'')) else 0) else 0)
        = if r394_cfgProj (L := L) (L' := L'') g'' = g
            then Real.exp (-(β * famV L'' g'')) else 0 := by
      intro g''
      simp [Finset.sum_ite_eq]
    calc ∑ g'' ∈ Finset.univ.filter
            (fun g'' => r394_cfgProj (L := L) (L' := L'') g'' = g),
          Real.exp (-(β * famV L'' g''))
        = ∑ g'' : ((Fin 4 → ZMod L'') → ZMod L''),
            if r394_cfgProj (L := L) (L' := L'') g'' = g
              then Real.exp (-(β * famV L'' g'')) else 0 :=
          Finset.sum_filter _ _
      _ = ∑ g'' : ((Fin 4 → ZMod L'') → ZMod L''),
            ∑ m : ((Fin 4 → ZMod L') → ZMod L'),
            if r394_cfgProj (L := L') (L' := L'') g'' = m
              then (if r394_cfgProj (L := L) (L' := L'') g'' = g
                then Real.exp (-(β * famV L'' g'')) else 0) else 0 :=
          Finset.sum_congr rfl (fun g'' _ => (h1 g'').symm)
      _ = ∑ m : ((Fin 4 → ZMod L') → ZMod L'),
          ∑ g'' : ((Fin 4 → ZMod L'') → ZMod L''),
          if r394_cfgProj (L := L') (L' := L'') g'' = m
            then (if r394_cfgProj (L := L) (L' := L'') g'' = g
              then Real.exp (-(β * famV L'' g'')) else 0) else 0 :=
          Finset.sum_comm
      _ = ∑ m : ((Fin 4 → ZMod L') → ZMod L'),
          ∑ g'' ∈ Finset.univ.filter
              (fun g'' => r394_cfgProj (L := L') (L' := L'') g'' = m),
            if r394_cfgProj (L := L) (L' := L'') g'' = g
              then Real.exp (-(β * famV L'' g'')) else 0 :=
          Finset.sum_congr rfl (fun m _ => (Finset.sum_filter _ _).symm)
  have hInner : ∀ m : ((Fin 4 → ZMod L') → ZMod L'),
      ∑ g'' ∈ Finset.univ.filter
          (fun g'' => r394_cfgProj (L := L') (L' := L'') g'' = m),
        (if r394_cfgProj (L := L) (L' := L'') g'' = g
          then Real.exp (-(β * famV L'' g'')) else 0)
      = if r394_cfgProj (L := L) (L' := L') m = g
          then c' * Real.exp (-(β * famV L' m)) else 0 := by
    intro m
    by_cases h : r394_cfgProj (L := L) (L' := L') m = g
    · have hFull : ∀ g'' ∈ Finset.univ.filter
          (fun g'' => r394_cfgProj (L := L') (L' := L'') g'' = m),
          r394_cfgProj (L := L) (L' := L'') g'' = g := by
        intro g'' hg
        have hg' := (Finset.mem_filter.mp hg).2
        rw [← hcomp g'', hg', h]
      have hSum : ∑ g'' ∈ Finset.univ.filter (fun g'' => r394_cfgProj (L := L') (L' := L'') g'' = m),
          (if r394_cfgProj (L := L) (L' := L'') g'' = g then Real.exp (-(β * famV L'' g'')) else 0)
          = ∑ g'' ∈ Finset.univ.filter (fun g'' => r394_cfgProj (L := L') (L' := L'') g'' = m),
            Real.exp (-(β * famV L'' g'')) :=
        Finset.sum_congr rfl (fun g'' hg => by simp [hFull g'' hg])
      rw [hSum, hFiber' m]
      simp [h]
    · have hEmpty : ∀ g'' ∈ Finset.univ.filter
          (fun g'' => r394_cfgProj (L := L') (L' := L'') g'' = m),
          ¬ r394_cfgProj (L := L) (L' := L'') g'' = g := by
        intro g'' hg
        have hg' := (Finset.mem_filter.mp hg).2
        intro hbig
        rw [← hcomp g'', hg'] at hbig
        exact h hbig
      have hSum : ∑ g'' ∈ Finset.univ.filter (fun g'' => r394_cfgProj (L := L') (L' := L'') g'' = m),
          (if r394_cfgProj (L := L) (L' := L'') g'' = g then Real.exp (-(β * famV L'' g'')) else 0)
          = ∑ g'' ∈ Finset.univ.filter (fun g'' => r394_cfgProj (L := L') (L' := L'') g'' = m), (0 : ℝ) :=
        Finset.sum_congr rfl (fun g'' hg => by simp [hEmpty g'' hg])
      rw [hSum, Finset.sum_const_zero]
      simp [h]
  rw [hSplit, Finset.sum_congr rfl (fun m _ => hInner m), ← Finset.sum_filter,
      ← Finset.mul_sum, hFiber g]
  ring

/-! ### 4. The kernel-coset card law -/

theorem r396_fiber_card_eq {L L' : ℕ} [NeZero L] [NeZero L'] [Fact (L ∣ L')]
    (g₁ g₂ : ((Fin 4 → ZMod L) → ZMod L)) :
    (Finset.univ.filter
        (fun g' => r394_cfgProj (L := L) (L' := L') g' = g₁)).card
    = (Finset.univ.filter
        (fun g' => r394_cfgProj (L := L) (L' := L') g' = g₂)).card := by
  obtain ⟨t₁, ht₁⟩ := r394_cfgProj_surjective (L := L) (L' := L') g₁
  obtain ⟨t₂, ht₂⟩ := r394_cfgProj_surjective (L := L) (L' := L') g₂
  have e : {g' : ((Fin 4 → ZMod L') → ZMod L') //
        r394_cfgProj (L := L) (L' := L') g' = g₁}
      ≃ {g' : ((Fin 4 → ZMod L') → ZMod L') //
        r394_cfgProj (L := L) (L' := L') g' = g₂} := {
    toFun := fun a => ⟨a.1 - t₁ + t₂, by
      show r394_cfgProj (L := L) (L' := L') (a.1 - t₁ + t₂) = g₂
      rw [r396_cfgProj_add, r396_cfgProj_sub, a.2, ht₁, ht₂,
        sub_self, zero_add]⟩
    invFun := fun b => ⟨b.1 - t₂ + t₁, by
      show r394_cfgProj (L := L) (L' := L') (b.1 - t₂ + t₁) = g₁
      rw [r396_cfgProj_add, r396_cfgProj_sub, b.2, ht₂, ht₁,
        sub_self, zero_add]⟩
    left_inv := fun a => Subtype.ext (by simp)
    right_inv := fun b => Subtype.ext (by simp) }
  have key : ∀ g : ((Fin 4 → ZMod L) → ZMod L),
      (Finset.univ.filter
          (fun g' => r394_cfgProj (L := L) (L' := L') g' = g)).card
      = Fintype.card {g' : ((Fin 4 → ZMod L') → ZMod L') //
          r394_cfgProj (L := L) (L' := L') g' = g} :=
    fun g => (Fintype.card_subtype _).symm
  rw [key g₁, key g₂, Fintype.card_congr e]

/-! ### 5. The uniform fiber law -/

def r396_uniformV (M : ℕ) (_g : ((Fin 4 → ZMod M) → ZMod M)) : ℝ := 0

theorem r396_uniform_fiber_law {L L' : ℕ} [NeZero L] [NeZero L'] [Fact (L ∣ L')]
    (β : ℝ) (m : ((Fin 4 → ZMod L) → ZMod L)) :
    ∑ g' ∈ Finset.univ.filter
        (fun g' => r394_cfgProj (L := L) (L' := L') g' = m),
      Real.exp (-(β * r396_uniformV L' g'))
    = ((Finset.univ.filter
          (fun g' => r394_cfgProj (L := L) (L' := L') g' = 0)).card : ℝ)
      * Real.exp (-(β * r396_uniformV L m)) := by
  have h1 := r396_fiber_card_eq (L := L) (L' := L') m 0
  simp only [r396_uniformV, mul_zero, neg_zero, Real.exp_zero]
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, mul_one, h1]

/-! ### 6. The card multiplicativity -/

theorem r396_card_mult {L L' L'' : ℕ} [NeZero L] [NeZero L'] [NeZero L'']
    [Fact (L ∣ L')] [Fact (L' ∣ L'')] [Fact (L ∣ L'')]
    (g : ((Fin 4 → ZMod L) → ZMod L)) :
    (Finset.univ.filter
        (fun g'' => r394_cfgProj (L := L) (L' := L'') g'' = g)).card
    = (Finset.univ.filter
        (fun g' => r394_cfgProj (L := L) (L' := L') g' = g)).card
      * (Finset.univ.filter
          (fun g'' => r394_cfgProj (L := L') (L' := L'') g'' = 0)).card := by
  have hFiber : ∀ g0 : ((Fin 4 → ZMod L) → ZMod L),
      ∑ g' ∈ Finset.univ.filter
          (fun g' => r394_cfgProj (L := L) (L' := L') g' = g0),
        Real.exp (-(0 * r396_uniformV L' g'))
      = ((Finset.univ.filter
            (fun g' => r394_cfgProj (L := L) (L' := L') g' = 0)).card : ℝ)
        * Real.exp (-(0 * r396_uniformV L g0)) :=
    fun g0 => r396_uniform_fiber_law (L := L) (L' := L') 0 g0
  have hFiber' : ∀ m : ((Fin 4 → ZMod L') → ZMod L'),
      ∑ g'' ∈ Finset.univ.filter
          (fun g'' => r394_cfgProj (L := L') (L' := L'') g'' = m),
        Real.exp (-(0 * r396_uniformV L'' g''))
      = ((Finset.univ.filter
            (fun g'' => r394_cfgProj (L := L') (L' := L'') g'' = 0)).card : ℝ)
        * Real.exp (-(0 * r396_uniformV L' m)) :=
    fun m => r396_uniform_fiber_law (L := L') (L' := L'') 0 m
  have hC := r396_fiber_composed r396_uniformV 0 hFiber hFiber' g
  have hsmall := r396_fiber_card_eq (L := L) (L' := L') g 0
  simp only [r396_uniformV, zero_mul, neg_zero, Real.exp_zero] at hC
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, mul_one] at hC
  refine Nat.cast_injective (R := ℝ) ?_
  rw [Nat.cast_mul, hsmall]
  exact hC

end GaugeCylinderFiber
end
