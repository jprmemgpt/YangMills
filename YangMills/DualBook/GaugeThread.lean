/-
  R397 — THE THREAD SPACE STONE
  (THE SIXTY-SIXTH INFINITE-VOLUME STONE; 212TH MODULE).

  0. THE COMPATIBILITY PREDICATE (§0): `r397_threadPred`.
  1. THE THREAD SPACE (§1): `r397_Thread`.
  2. THE ZERO THREAD (§2): `r397_zero_thread`.
  3. THE ADDITION CLOSURE (§3): `r397_thread_add`.
  4. THE NEGATION CLOSURE (§4): `r397_thread_neg`.
  5. THE CYLINDER MONOTONICITY (§5): `r397_cyl_mono`.
  6. THE INVERSE-LIMIT UNIVERSAL PROPERTY (§6): `r397_thread_universal`.

  Baseline: b9d84fa (R396 GaugeCylinderFiber green, 211/211, 0 warnings,
  7/7 notary clean). Target: 212/212.
-/

import YangMills.DualBook.GaugeCylinderFiber

noncomputable section
open scoped Classical
namespace GaugeThread
open GaugeCylinderMarginal GaugeCylinderFiber

/-! ### 0. The compatibility predicate -/

def r397_threadPred
    (t : (M : ℕ) → ((Fin 4 → ZMod M) → ZMod M)) : Prop :=
  ∀ (L L' : ℕ) [NeZero L] [NeZero L'] [Fact (L ∣ L')],
    r394_cfgProj (L := L) (L' := L') (t L') = t L

/-! ### 1. The thread space -/

def r397_Thread : Type :=
  {t : (M : ℕ) → ((Fin 4 → ZMod M) → ZMod M) // r397_threadPred t}

/-! ### 2. The zero thread -/

theorem r397_zero_thread :
    r397_threadPred fun (_ : ℕ) => 0 := by
  intro L L' _ _ _
  exact r396_cfgProj_zero (L := L) (L' := L')

/-! ### 3. The addition closure -/

theorem r397_thread_add {t s : (M : ℕ) → ((Fin 4 → ZMod M) → ZMod M)}
    (ht : r397_threadPred t) (hs : r397_threadPred s) :
    r397_threadPred (t + s) := by
  intro L L' _ _ _
  have h1 := ht L L'
  have h2 := hs L L'
  rw [Pi.add_apply, Pi.add_apply, r396_cfgProj_add, h1, h2]

/-! ### 4. The negation closure -/

theorem r397_thread_neg {t : (M : ℕ) → ((Fin 4 → ZMod M) → ZMod M)}
    (ht : r397_threadPred t) :
    r397_threadPred (-t) := by
  intro L L' _ _ _
  have h1 := ht L L'
  have h0 := r396_cfgProj_zero (L := L) (L' := L')
  have hs := r396_cfgProj_sub (L := L) (L' := L')
    (0 : ((Fin 4 → ZMod L') → ZMod L')) (t L')
  rw [h0, h1] at hs
  rw [Pi.neg_apply, Pi.neg_apply, ← zero_sub (t L'), ← zero_sub (t L), hs]

/-! ### 5. The cylinder monotonicity -/

theorem r397_cyl_mono {t : (M : ℕ) → ((Fin 4 → ZMod M) → ZMod M)}
    (ht : r397_threadPred t) {L L' : ℕ} [NeZero L] [NeZero L']
    [Fact (L ∣ L')] (g' : ((Fin 4 → ZMod L') → ZMod L'))
    (hmem : t L' = g') :
    t L = r394_cfgProj (L := L) (L' := L') g' := by
  rw [← hmem]
  exact (ht L L').symm

/-! ### 6. The inverse-limit universal property -/

theorem r397_thread_universal {χ : Type*}
    (φ : (M : ℕ) → (χ → ((Fin 4 → ZMod M) → ZMod M)))
    (hφ : ∀ (L L' : ℕ) [NeZero L] [NeZero L'] [Fact (L ∣ L')],
      ∀ x : χ, r394_cfgProj (L := L) (L' := L') (φ L' x) = φ L x) :
    ∃! ψ : χ → r397_Thread, ∀ (L : ℕ) (x : χ), (ψ x).1 L = φ L x := by
  refine ⟨fun x => ⟨fun M => φ M x, ?_⟩, ?_, ?_⟩
  · intro L L' _ _ _
    exact hφ L L' x
  · intro L x
    rfl
  · intro ψ' hψ'
    funext x
    apply Subtype.ext
    funext M
    show (ψ' x).1 M = φ M x
    exact hψ' M x

end GaugeThread
end
