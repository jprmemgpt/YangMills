/-
  R342 — THE PLAQUETTE FLOW
  (THE ELEVENTH INFINITE-VOLUME STONE).

  1. THE EFFECTIVE ENERGY (§0): `r342_effEnergy`, `r342_eff_pos`,
     `r342_eff_add`, `r342_eff_smul`, `r342_eff_semigroup`.
  2. THE BALABAN IDENTITY (§1): `r342_eff_partition`.
  3. THE RG FLOW EQUATION (§2): `r342_gibbs`, `r342_effGibbs`,
     `r342_gibbsFlow`, `r342_gibbs_partition`, `r342_effGibbs_partition`,
     `r342_state_flow`.
  4. THE INTEGER TOLL (§3): `r342_partition_const`.

  Baseline: fc0e457 (R341 CylinderSemigroup green, 156/156, 0 warnings,
  13/13 notary clean). Target: 157/157.
-/

import YangMills.DualBook.CylinderSemigroup

noncomputable section
open scoped Classical
namespace PlaquetteFlow
open NonabelianWilson TimeReflection WilsonChannel OSAssembly MixedPlane VolumeUniform
open CylinderConsistency CylinderZMod CylinderFraction CylinderPushforward CylinderState
open CylinderFamily CylinderWeight CylinderFlow CylinderSemigroup

private theorem r342_quot_pos {M M' : ℕ} [NeZero M] [NeZero M'] (h : M ∣ M') :
    0 < M' / M :=
  Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_neZero M') h) (Nat.pos_of_neZero M)

/-! ### 0. The effective energy (the Balaban block-spin aggregation) -/

/-- THE EFFECTIVE ENERGY: the coarse cell's energy is the fiber sum of
the fine energy. -/
def r342_effEnergy {M' M'' : ℕ} [NeZero M'] [NeZero M''] [Fact (M' ∣ M'')]
    (E'' : (Fin 4 → ZMod M'') → ℝ) : (Fin 4 → ZMod M') → ℝ :=
  r340_marginal E''

/-- POSITIVE ENERGIES AGGREGATE POSITIVE. -/
theorem r342_eff_pos {M' M'' : ℕ} [NeZero M'] [NeZero M''] [Fact (M' ∣ M'')]
    (E'' : (Fin 4 → ZMod M'') → ℝ) (hE : ∀ y'' : Fin 4 → ZMod M'', 0 < E'' y'')
    (x' : Fin 4 → ZMod M') : 0 < r342_effEnergy E'' x' :=
  r340_marginal_pos E'' hE x'

/-- THE AGGREGATION IS ADDITIVE. -/
theorem r342_eff_add {M' M'' : ℕ} [NeZero M'] [NeZero M''] [Fact (M' ∣ M'')]
    (w'' v'' : (Fin 4 → ZMod M'') → ℝ) (x' : Fin 4 → ZMod M') :
    r342_effEnergy (w'' + v'') x' = r342_effEnergy w'' x' + r342_effEnergy v'' x' :=
  r341_marginal_add w'' v'' x'

/-- THE AGGREGATION IS HOMOGENEOUS. -/
theorem r342_eff_smul {M' M'' : ℕ} [NeZero M'] [NeZero M''] [Fact (M' ∣ M'')]
    (c : ℝ) (E'' : (Fin 4 → ZMod M'') → ℝ) (x' : Fin 4 → ZMod M') :
    r342_effEnergy (c • E'') x' = c * r342_effEnergy E'' x' :=
  r341_marginal_smul c E'' x'

/-- INTEGRATING OUT IN STAGES IS INTEGRATING OUT AT ONCE. -/
theorem r342_eff_semigroup {M M' M'' : ℕ} [NeZero M] [NeZero M'] [NeZero M'']
    [Fact (M ∣ M')] [Fact (M' ∣ M'')] [Fact (M ∣ M'')]
    (E'' : (Fin 4 → ZMod M'') → ℝ) (x : Fin 4 → ZMod M) :
    r340_marginal (M := M) (M' := M') (r342_effEnergy (M' := M') (M'' := M'') E'') x
      = r340_marginal (M := M) (M' := M'') E'' x :=
  r341_marginal_semigroup (M := M) (M' := M') (M'' := M'') E'' x

/-! ### 1. The Balaban identity (the partition is preserved) -/

/-- THE EFFECTIVE ENERGY PRESERVES THE PARTITION (THE NAMED CARD). -/
theorem r342_eff_partition {M' M'' : ℕ} [NeZero M'] [NeZero M''] [Fact (M' ∣ M'')]
    (E'' : (Fin 4 → ZMod M'') → ℝ) :
    ∑ x' : Fin 4 → ZMod M', r342_effEnergy E'' x'
      = ∑ y'' : Fin 4 → ZMod M'', E'' y'' := by
  have : NeZero (M''/M') :=
    ⟨Nat.ne_of_gt (r342_quot_pos (Fact.out : M' ∣ M''))⟩
  unfold r342_effEnergy r340_marginal
  rw [← Fintype.sum_prod_type (f := fun p : (Fin 4 → ZMod M') × (Fin 4 → ZMod (M''/M')) =>
    E'' (r336_product_equiv (L := M') (L' := M'') p))]
  exact Fintype.sum_equiv (r336_product_equiv (L := M') (L' := M''))
    (fun p => E'' (r336_product_equiv (L := M') (L' := M'') p))
    (fun y'' => E'' y'')
    (fun _ => rfl)

/-! ### 2. The RG flow equation (the measures flow with the energy) -/

/-- THE FINE GIBBS MEASURE of the energy. -/
def r342_gibbs {M'' : ℕ} [NeZero M'']
    (E'' : (Fin 4 → ZMod M'') → ℝ) :
    (Fin 4 → ZMod M'') → ℝ :=
  fun y'' => E'' y'' / ∑ z'' : Fin 4 → ZMod M'', E'' z''

/-- THE EFFECTIVE GIBBS MEASURE. -/
def r342_effGibbs {M' M'' : ℕ} [NeZero M'] [NeZero M''] [Fact (M' ∣ M'')]
    (E'' : (Fin 4 → ZMod M'') → ℝ) :
    (Fin 4 → ZMod M') → ℝ :=
  fun x' => r342_effEnergy E'' x' / ∑ z' : Fin 4 → ZMod M', r342_effEnergy E'' z'

/-- THE RG FLOW EQUATION (THE NAMED CARD): the coarse Gibbs measure OF
THE EFFECTIVE ENERGY is the fine Gibbs measure's MARGINAL. -/
theorem r342_gibbsFlow {M' M'' : ℕ} [NeZero M'] [NeZero M''] [Fact (M' ∣ M'')]
    (E'' : (Fin 4 → ZMod M'') → ℝ) (_hE : ∀ y'' : Fin 4 → ZMod M'', 0 < E'' y'')
    (x' : Fin 4 → ZMod M') :
    r340_marginal (r342_gibbs E'') x' = r342_effGibbs E'' x' := by
  have : NeZero (M''/M') :=
    ⟨Nat.ne_of_gt (r342_quot_pos (Fact.out : M' ∣ M''))⟩
  unfold r340_marginal r342_gibbs r342_effGibbs
  rw [← Finset.sum_div, r342_eff_partition]
  rfl

/-- THE FINE MEASURE IS A PARTITION. -/
theorem r342_gibbs_partition {M'' : ℕ} [NeZero M'']
    (E'' : (Fin 4 → ZMod M'') → ℝ) (hE : ∀ y'' : Fin 4 → ZMod M'', 0 < E'' y'') :
    ∑ y'' : Fin 4 → ZMod M'', r342_gibbs E'' y'' = 1 := by
  have hZ : 0 < ∑ z'' : Fin 4 → ZMod M'', E'' z'' := r339_weight_pos E'' hE
  unfold r342_gibbs
  rw [← Finset.sum_div, div_self (ne_of_gt hZ)]

/-- THE EFFECTIVE MEASURE IS A PARTITION. -/
theorem r342_effGibbs_partition {M' M'' : ℕ} [NeZero M'] [NeZero M'']
    [Fact (M' ∣ M'')] (E'' : (Fin 4 → ZMod M'') → ℝ)
    (hE : ∀ y'' : Fin 4 → ZMod M'', 0 < E'' y'') :
    ∑ x' : Fin 4 → ZMod M', r342_effGibbs E'' x' = 1 := by
  have hZ : 0 < ∑ z' : Fin 4 → ZMod M', r342_effEnergy E'' z' :=
    r339_weight_pos _ (r342_eff_pos E'' hE)
  unfold r342_effGibbs
  rw [← Finset.sum_div, div_self (ne_of_gt hZ)]

/-- THE OBSERVABLES FLOW WITH THE MEASURE. -/
theorem r342_state_flow {M' M'' : ℕ} [NeZero M'] [NeZero M''] [Fact (M' ∣ M'')]
    (E'' : (Fin 4 → ZMod M'') → ℝ) (_hE : ∀ y'' : Fin 4 → ZMod M'', 0 < E'' y'')
    (F : (Fin 4 → ZMod M') → ℝ) :
    ∑ y'' : Fin 4 → ZMod M'', F (zmodProj y'') * r342_gibbs E'' y''
      = ∑ x' : Fin 4 → ZMod M', F x' * r342_effGibbs E'' x' := by
  have hL : ∑ y'' : Fin 4 → ZMod M'', F (zmodProj y'') * r342_gibbs E'' y''
      = r339_weightState E'' (fun y'' => F (zmodProj y'')) := by
    unfold r342_gibbs r339_weightState
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl (fun y'' _ => (mul_div_assoc _ _ _).symm)
  have hR : ∑ x' : Fin 4 → ZMod M', F x' * r342_effGibbs E'' x'
      = r339_weightState (r340_marginal E'') F := by
    unfold r342_effGibbs r342_effEnergy r339_weightState
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl (fun x' _ => (mul_div_assoc _ _ _).symm)
  rw [hL, hR, r340_marginal_law E'' F]

/-! ### 3. The integer toll (the fiber-constant collapse) -/

/-- THE FIBER-CONSTANT PARTITION: an energy constant on each fiber
partitions by the fiber cardinality. -/
theorem r342_partition_const {M' M'' : ℕ} [NeZero M'] [NeZero M''] [Fact (M' ∣ M'')]
    (E'' : (Fin 4 → ZMod M'') → ℝ) (w' : (Fin 4 → ZMod M') → ℝ)
    (hc : ∀ (x' : Fin 4 → ZMod M') (d₂ : Fin 4 → ZMod (M''/M')),
      E'' (r336_product_equiv (L := M') (L' := M'') (x', d₂)) = w' x') :
    ∑ y'' : Fin 4 → ZMod M'', E'' y''
      = ((M'' / M') ^ 4 : ℕ) • ∑ x' : Fin 4 → ZMod M', w' x' := by
  have : NeZero (M''/M') :=
    ⟨Nat.ne_of_gt (r342_quot_pos (Fact.out : M' ∣ M''))⟩
  have h1 : ∑ y'' : Fin 4 → ZMod M'', E'' y''
      = ∑ p : (Fin 4 → ZMod M') × (Fin 4 → ZMod (M''/M')),
        E'' (r336_product_equiv (L := M') (L' := M'') p) :=
    (Fintype.sum_equiv (r336_product_equiv (L := M') (L' := M''))
      (fun p => E'' (r336_product_equiv (L := M') (L' := M'') p))
      (fun y'' => E'' y'')
      (fun _ => rfl)).symm
  rw [h1, Fintype.sum_prod_type]
  simp_rw [hc, Finset.sum_const, Finset.card_univ, r335_torus_card, ← Finset.smul_sum]

end PlaquetteFlow
end
