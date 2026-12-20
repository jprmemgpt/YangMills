/-
  R411 — THE SUB-CHAIN ENGINE STONE
  (THE EIGHTIETH INFINITE-VOLUME STONE; 226TH MODULE.)

  1. THE FIBER PARTITION (§1): `r411_pt`, `r411_partition`.
  2. THE CHAIN RIDER & ENGINE (§2–§3): `r411_ChainRider`, `r411_chain_engine`.
  3. THE STACK INSTANCE (§4): `r411_chain_sum`.
  4. THE COCYCLE & UNIT LAW (§5–§6): `r411_fiberConst_cocycle`,
     `r411_fiberConst_self`.
  5. THE DIRECT AGREEMENT (§7): `r411_chain_direct`.

  Baseline: ed0e9ea (R410 GaugeCylinderStack green, 225/225, 0 warnings,
  5/5 notary clean). Target: 226/226.
-/

import YangMills.DualBook.GaugeCylinderStack
import YangMills.DualBook.GaugeCylinderProjective
import Mathlib

noncomputable section
open scoped Classical ENNReal
namespace GaugeCylinderChain
open MeasureTheory GaugeThread CylinderZMod CylinderFraction GaugeCylinderMeasure
  GaugeCylinderMarginal GaugeCylinderFiber GaugeCylinderAlgebra GaugeCylinderOuter
  GaugeCylinderCaratheodory GaugeCylinderGibbs GaugeCylinderPremeasure
  GaugeCylinderPlaquette GaugeCylinderSum GaugeCylinderStack GaugeCylinderProjective

/-! ### 1. The fiber partition (the engine itself) -/

private theorem r411_pt {P Q R : ℕ} [NeZero P] [NeZero Q] [NeZero R]
    [Fact (P ∣ Q)] [Fact (Q ∣ R)] [Fact (P ∣ R)]
    (j : ((Fin 4 → ZMod R) → ZMod R)) :
    r394_cfgProj (L := P) (L' := R) j
      = r394_cfgProj (L := P) (L' := Q) (r394_cfgProj (L := Q) (L' := R) j) :=
  congrFun (r395_cfgProj_comp (L := P) (L' := Q) (L'' := R)).symm j

theorem r411_partition {P Q R : ℕ} [NeZero P] [NeZero Q] [NeZero R]
    [Fact (P ∣ Q)] [Fact (Q ∣ R)] [Fact (P ∣ R)]
    (w : ((Fin 4 → ZMod R) → ZMod R) → ℝ)
    (m : ((Fin 4 → ZMod P) → ZMod P)) :
    ∑ j ∈ Finset.univ.filter
        (fun j => r394_cfgProj (L := P) (L' := R) j = m), w j
    = ∑ j' ∈ Finset.univ.filter
        (fun j' => r394_cfgProj (L := P) (L' := Q) j' = m),
      ∑ j ∈ Finset.univ.filter
        (fun j => r394_cfgProj (L := Q) (L' := R) j = j'), w j := by
  have hcond : ∀ j : ((Fin 4 → ZMod R) → ZMod R),
      (if r394_cfgProj (L := P) (L' := R) j = m then w j else 0)
      = if r394_cfgProj (L := P) (L' := Q) (r394_cfgProj (L := Q) (L' := R) j) = m
          then w j else 0 := by
    intro j
    rw [r411_pt (Q := Q) j]
  rw [Finset.sum_filter, Finset.sum_congr rfl (fun j _ => hcond j)]
  have h1 : ∀ j : ((Fin 4 → ZMod R) → ZMod R),
      ∑ j' ∈ (Finset.univ : Finset (((Fin 4 → ZMod Q) → ZMod Q))),
        (if r394_cfgProj (L := Q) (L' := R) j = j'
          then if r394_cfgProj (L := P) (L' := Q) (r394_cfgProj (L := Q) (L' := R) j) = m
            then w j else 0
          else 0)
      = if r394_cfgProj (L := P) (L' := Q) (r394_cfgProj (L := Q) (L' := R) j) = m
          then w j else 0 := by
    intro j
    simp
  rw [Finset.sum_congr rfl (fun j _ => (h1 j).symm), Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun j' _ => (Finset.sum_filter _ _).symm)]
  have h2 : ∀ j' : ((Fin 4 → ZMod Q) → ZMod Q),
      ∑ j ∈ Finset.univ.filter
          (fun j => r394_cfgProj (L := Q) (L' := R) j = j'),
        (if r394_cfgProj (L := P) (L' := Q) (r394_cfgProj (L := Q) (L' := R) j) = m
          then w j else 0)
      = (if r394_cfgProj (L := P) (L' := Q) j' = m
          then ∑ j ∈ Finset.univ.filter
              (fun j => r394_cfgProj (L := Q) (L' := R) j = j'), w j
          else 0) := by
    intro j'
    by_cases hjm : r394_cfgProj (L := P) (L' := Q) j' = m
    · simp only [hjm, ite_true]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [(Finset.mem_filter.mp hj).2]
      simp [hjm]
    · simp only [hjm, ite_false]
      refine Finset.sum_eq_zero (fun j hj => ?_)
      rw [(Finset.mem_filter.mp hj).2]
      simp [hjm]
  rw [Finset.sum_congr rfl (fun j' _ => h2 j'), ← Finset.sum_filter]

/-! ### 2. The chain rider (the tower-strong hypothesis class) -/

def r411_ChainRider
    (famV : (n : ℕ) → ((M : ℕ) → (((Fin 4 → ZMod M) → ZMod M) → ℝ))) (β : ℝ) : Prop :=
  ∀ (P Q R n : ℕ) [NeZero P] [NeZero Q] [NeZero R]
    [Fact (P ∣ Q)] [Fact (Q ∣ R)] [Fact (P ∣ R)],
  ∀ (c₁ c₂ : ℝ),
    (∀ j' : ((Fin 4 → ZMod Q) → ZMod Q),
      ∑ j ∈ Finset.univ.filter
          (fun j => r394_cfgProj (L := Q) (L' := R) j = j'),
        Real.exp (-(β * famV n R j))
      = c₁ * Real.exp (-(β * famV n Q j'))) →
    (∀ m : ((Fin 4 → ZMod P) → ZMod P),
      ∑ j ∈ Finset.univ.filter
          (fun j => r394_cfgProj (L := P) (L' := Q) j = m),
        Real.exp (-(β * famV n Q j))
      = c₂ * Real.exp (-(β * famV n P m))) →
    ∀ m : ((Fin 4 → ZMod P) → ZMod P),
      ∑ j ∈ Finset.univ.filter
          (fun j => r394_cfgProj (L := P) (L' := R) j = m),
        Real.exp (-(β * famV n R j))
      = (c₁ * c₂) * Real.exp (-(β * famV n P m))

/-! ### 3. The engine: the rider is paid for every family -/

theorem r411_chain_engine
    (famV : (n : ℕ) → ((M : ℕ) → (((Fin 4 → ZMod M) → ZMod M) → ℝ))) (β : ℝ) :
    r411_ChainRider famV β := by
  intro P Q R n _ _ _ _ _ _ c₁ c₂ hQR hPQ m
  rw [r411_partition (Q := Q) (w := fun j => Real.exp (-(β * famV n R j))) m,
    Finset.sum_congr rfl (fun j' _ => hQR j'), ← Finset.mul_sum, hPQ m]
  ring

/-! ### 4. The stack instance: the composed law, constants exhibited -/

theorem r411_chain_sum (β k : ℝ) (hβ : β ≠ 0) (hk : 0 ≤ k) (n : ℕ)
    {P Q R : ℕ} [NeZero P] [NeZero Q] [NeZero R]
    [Fact (P ∣ Q)] [Fact (Q ∣ R)] [Fact (P ∣ R)]
    (hnp : n ≤ P) (m : ((Fin 4 → ZMod P) → ZMod P)) :
    ∑ j ∈ Finset.univ.filter
        (fun j => r394_cfgProj (L := P) (L' := R) j = m),
      Real.exp (-(β * r410_sumV β k n R j))
    = r408_fiberConst P Q * r408_fiberConst Q R
      * Real.exp (-(β * r410_sumV β k n P m)) := by
  have hPQ : P ≤ Q := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne Q)) Fact.out
  have hQR : Q ≤ R := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne R)) Fact.out
  have hnQ : n ≤ Q := by omega
  have hnR : n ≤ R := by omega
  rw [r411_partition (Q := Q) (w := fun j => Real.exp (-(β * r410_sumV β k n R j))) m,
    Finset.sum_congr rfl (fun j' _ => r410_fiber_sum β k hβ hk n hnQ hnR j'),
    ← Finset.mul_sum, r410_fiber_sum β k hβ hk n hnp hnQ m]
  ring

/-! ### 5. The cocycle: the constants multiply along towers -/

theorem r411_fiberConst_cocycle (P Q R : ℕ) [NeZero P] [NeZero Q] [NeZero R]
    [Fact (P ∣ Q)] [Fact (Q ∣ R)] :
    r408_fiberConst P R = r408_fiberConst P Q * r408_fiberConst Q R := by
  have : Fact (P ∣ R) := ⟨Nat.dvd_trans (Fact.out : P ∣ Q) (Fact.out : Q ∣ R)⟩
  have h1P : 1 ≤ P := by have h0 : P ≠ 0 := NeZero.ne P; omega
  have h1R : 1 ≤ R := by have h0 : R ≠ 0 := NeZero.ne R; omega
  have hDirect := r410_fiber_sum (P := P) (Q := R) (β := 1) (k := 0)
    one_ne_zero (le_refl 0) 1 h1P h1R (fun _ => 0)
  have hChain := r411_chain_sum (P := P) (Q := Q) (R := R) (β := 1) (k := 0)
    one_ne_zero (le_refl 0) 1 h1P (fun _ => 0)
  exact mul_right_cancel₀ (Real.exp_ne_zero _) (hDirect.symm.trans hChain)

/-! ### 6. The identity step: the tower's unit law -/

theorem r411_fiberConst_self (P : ℕ) [NeZero P] :
    r408_fiberConst P P = 1 := by
  rw [r408_fiberConst, Nat.div_self (Nat.pos_of_ne_zero (NeZero.ne P)),
    Nat.cast_one, one_pow, Nat.sub_self, pow_zero, mul_one]

/-! ### 7. The direct agreement: the composed route lands home -/

theorem r411_chain_direct (β k : ℝ) (hβ : β ≠ 0) (hk : 0 ≤ k) (n : ℕ)
    {P Q R : ℕ} [NeZero P] [NeZero Q] [NeZero R]
    [Fact (P ∣ Q)] [Fact (Q ∣ R)] [Fact (P ∣ R)]
    (hnp : n ≤ P) (m : ((Fin 4 → ZMod P) → ZMod P)) :
    ∑ j ∈ Finset.univ.filter
        (fun j => r394_cfgProj (L := P) (L' := R) j = m),
      Real.exp (-(β * r410_sumV β k n R j))
    = r408_fiberConst P R * Real.exp (-(β * r410_sumV β k n P m)) := by
  rw [r411_chain_sum (Q := Q) β k hβ hk n hnp m, ← r411_fiberConst_cocycle P Q R]

end GaugeCylinderChain
end
