/-
  R341 — THE RG SEMIGROUP
  (THE TENTH INFINITE-VOLUME STONE).

  1. THE TOWER ARITHMETIC (§0–§1): `r341_quot_decomp`, `r341_quot_equiv`,
     `r341_composite_match`.
  2. THE SEMIGROUP & FLOW TOWER (§2): `r341_marginal_add`,
     `r341_marginal_smul`, `r341_marginal_semigroup`, `r341_flow_tower`.
  3. THE GIBBS MEASURE (§3): `r341_gibbsMeasure`, `r341_measure_pos`,
     `r341_measure_partition`, `r341_measure_state`,
     `r341_measure_marginal`, `r341_measure_cons`.

  Baseline: 42dc7a2 (R340 CylinderFlow green, 155/155, 0 warnings,
  19/19 notary clean). Target: 156/156.
-/

import YangMills.DualBook.CylinderFlow

noncomputable section
open scoped Classical
namespace CylinderSemigroup
open NonabelianWilson TimeReflection WilsonChannel OSAssembly MixedPlane VolumeUniform
open CylinderConsistency CylinderZMod CylinderFraction CylinderPushforward CylinderState
open CylinderFamily CylinderWeight CylinderFlow

/-! ### 0. The private cores and the tower arithmetic -/

private theorem r341_quot_pos {M M' : ℕ} [NeZero M] [NeZero M'] (h : M ∣ M') :
    0 < M' / M :=
  Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_neZero M') h) (Nat.pos_of_neZero M)

/-- THE QUOTIENT OF QUOTIENTS: `M'' / M = (M' / M) * (M'' / M')`. -/
theorem r341_quot_decomp {M M' M'' : ℕ} [NeZero M] (h1 : M ∣ M') (h2 : M' ∣ M'') :
    M'' / M = (M'/M) * (M''/M') := by
  have h3 : M ∣ M'' := Nat.dvd_trans h1 h2
  have hL : M * (M''/M) = M'' := Nat.mul_div_cancel' h3
  have hR : M * ((M'/M) * (M''/M')) = M'' := by
    rw [← Nat.mul_assoc, Nat.mul_div_cancel' h1, Nat.mul_div_cancel' h2]
  exact Nat.mul_left_cancel (Nat.pos_of_neZero M) (by rw [hL, hR])

private theorem r341_phi_val {L L' : ℕ} [NeZero L] [NeZero L'] [Fact (L ∣ L')]
    (x : Fin 4 → ZMod L) (n : Fin 4 → ZMod (L'/L)) (k : Fin 4) :
    ((r336_product_equiv (L := L) (L' := L') (x, n)) k).val = (x k).val + L * (n k).val := by
  have : NeZero (L' / L) := ⟨Nat.ne_of_gt (r341_quot_pos (Fact.out : L ∣ L'))⟩
  show ((zmodE (L' := L') x + fun k => ((L * (n k).val : ℕ) : ZMod L')) k).val
      = (x k).val + L * (n k).val
  have hxl : (x k).val < L := ZMod.val_lt (x k)
  have hv : (n k).val < L' / L := ZMod.val_lt (n k)
  have hv1 : (n k).val + 1 ≤ L' / L := by omega
  have hsum : (x k).val + L * (n k).val < L' := by
    calc (x k).val + L * (n k).val < L + L * (n k).val := Nat.add_lt_add_right hxl _
      _ = L * ((n k).val + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      _ ≤ L * (L' / L) := Nat.mul_le_mul_left L hv1
      _ = L' := Nat.mul_div_cancel' (Fact.out : L ∣ L')
  have hcs : (zmodE (L' := L') x + fun k => ((L * (n k).val : ℕ) : ZMod L')) k
      = (((x k).val + L * (n k).val : ℕ) : ZMod L') := by
    simp only [zmodE, Pi.add_apply]
    rw [← Nat.cast_add]
  rw [hcs, ZMod.val_natCast, Nat.mod_eq_of_lt hsum]

private theorem r341_val_cast {N : ℕ} [NeZero N] (z : ZMod N) :
    ((z.val : ℕ) : ZMod N) = z :=
  ZMod.natCast_zmod_val z

private def r341_dig {M M' M'' : ℕ}
    (d₁ : Fin 4 → ZMod (M'/M)) (d₂ : Fin 4 → ZMod (M''/M')) :
    Fin 4 → ZMod (M''/M) :=
  fun k => (((d₁ k).val + (M'/M) * (d₂ k).val : ℕ) : ZMod (M''/M))

private def r341_undig {M M' M'' : ℕ} (q : Fin 4 → ZMod (M''/M)) :
    (Fin 4 → ZMod (M'/M)) × (Fin 4 → ZMod (M''/M')) :=
  (fun k => (((q k).val % (M'/M) : ℕ) : ZMod (M'/M)),
    fun k => (((q k).val / (M'/M) : ℕ) : ZMod (M''/M')))

private theorem r341_dig_lt {M M' M'' : ℕ} [NeZero M] [NeZero M'] [NeZero M'']
    [Fact (M ∣ M')] [Fact (M' ∣ M'')] [Fact (M ∣ M'')]
    [NeZero (M'/M)] [NeZero (M''/M')]
    (d₁ : Fin 4 → ZMod (M'/M)) (d₂ : Fin 4 → ZMod (M''/M')) (k : Fin 4) :
    (d₁ k).val + (M'/M) * (d₂ k).val < M'' / M := by
  have hv1 : (d₁ k).val < M'/M := ZMod.val_lt (d₁ k)
  have hv2 : (d₂ k).val < M''/M' := ZMod.val_lt (d₂ k)
  have hsplit : (d₁ k).val + (M'/M) * (d₂ k).val
      < (M'/M) * ((d₂ k).val + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hcap : (M'/M) * ((d₂ k).val + 1) ≤ (M'/M) * (M''/M') :=
    Nat.mul_le_mul_left _ (by omega)
  have hdecomp : (M'/M) * (M''/M') = M''/M :=
    (r341_quot_decomp (Fact.out : M ∣ M') (Fact.out : M' ∣ M'')).symm
  omega

private theorem r341_dig_val {M M' M'' : ℕ} [NeZero M] [NeZero M'] [NeZero M'']
    [Fact (M ∣ M')] [Fact (M' ∣ M'')] [Fact (M ∣ M'')]
    [NeZero (M'/M)] [NeZero (M''/M')]
    (d₁ : Fin 4 → ZMod (M'/M)) (d₂ : Fin 4 → ZMod (M''/M')) (k : Fin 4) :
    (r341_dig (M := M) (M' := M') (M'' := M'') d₁ d₂ k).val
      = (d₁ k).val + (M'/M) * (d₂ k).val := by
  show (((d₁ k).val + (M'/M) * (d₂ k).val : ℕ) : ZMod (M''/M)).val
      = (d₁ k).val + (M'/M) * (d₂ k).val
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (r341_dig_lt (M := M) (M' := M') (M'' := M'') d₁ d₂ k)]

private theorem r341_dig_undig {M M' M'' : ℕ} [NeZero M] [NeZero M'] [NeZero M'']
    [Fact (M ∣ M')] [Fact (M' ∣ M'')] [Fact (M ∣ M'')]
    [NeZero (M'/M)] [NeZero (M''/M')]
    (d₁ : Fin 4 → ZMod (M'/M)) (d₂ : Fin 4 → ZMod (M''/M')) :
    r341_undig (M := M) (M' := M') (M'' := M'')
      (r341_dig (M := M) (M' := M') (M'' := M'') d₁ d₂) = (d₁, d₂) := by
  have hv := r341_dig_val (M := M) (M' := M') (M'' := M'') d₁ d₂
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
  · show (((r341_dig (M := M) (M' := M') (M'' := M'') d₁ d₂ k).val % (M'/M) : ℕ) : ZMod (M'/M))
      = d₁ k
    rw [hv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt (d₁ k))]
    exact r341_val_cast (d₁ k)
  · show (((r341_dig (M := M) (M' := M') (M'' := M'') d₁ d₂ k).val / (M'/M) : ℕ) : ZMod (M''/M'))
      = d₂ k
    rw [hv, Nat.add_mul_div_left _ _ (Nat.pos_of_neZero (M'/M)),
      Nat.div_eq_of_lt (ZMod.val_lt (d₁ k)), Nat.zero_add]
    exact r341_val_cast (d₂ k)

private theorem r341_undig_dig {M M' M'' : ℕ} [NeZero M] [NeZero M'] [NeZero M'']
    [Fact (M ∣ M')] [Fact (M' ∣ M'')] [Fact (M ∣ M'')]
    [NeZero (M'/M)] [NeZero (M''/M')] [NeZero (M''/M)]
    (q : Fin 4 → ZMod (M''/M)) :
    r341_dig (M := M) (M' := M') (M'' := M'')
      (r341_undig (M := M) (M' := M') (M'' := M'') q).1
      (r341_undig (M := M) (M' := M') (M'' := M'') q).2 = q := by
  have hdecomp : (M'/M) * (M''/M') = M''/M :=
    (r341_quot_decomp (Fact.out : M ∣ M') (Fact.out : M' ∣ M'')).symm
  funext k
  have hmod : (((q k).val % (M'/M) : ℕ) : ZMod (M'/M)).val
      = (q k).val % (M'/M) := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ (Nat.pos_of_neZero (M'/M)))]
  have hdiv : (q k).val / (M'/M) < M''/M' := by
    have hb : (q k).val < (M'/M) * (M''/M') := by
      have hlt : (q k).val < M'' / M := ZMod.val_lt (q k)
      omega
    have hle : (M'/M) * ((q k).val / (M'/M)) ≤ (q k).val := by
      rw [mul_comm]
      exact Nat.div_mul_le_self _ _
    have hstep : (M'/M) * ((q k).val / (M'/M)) < (M'/M) * (M''/M') :=
      Nat.lt_of_le_of_lt hle hb
    exact Nat.lt_of_mul_lt_mul_left hstep
  have hdivcast : (((q k).val / (M'/M) : ℕ) : ZMod (M''/M')).val
      = (q k).val / (M'/M) := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hdiv]
  show (((((q k).val % (M'/M) : ℕ) : ZMod (M'/M)).val
      + (M'/M) * (((q k).val / (M'/M) : ℕ) : ZMod (M''/M')).val : ℕ)
      : ZMod (M''/M)) = q k
  rw [hmod, hdivcast, Nat.mod_add_div]
  exact r341_val_cast (q k)

/-! ### 1. The digit equivalence and the composite match -/

/-- THE DIGIT EQUIVALENCE: the fine fiber of the two-step tower is the
middle fiber TIMES the fine fiber. -/
def r341_quot_equiv {M M' M'' : ℕ} [NeZero M] [NeZero M'] [NeZero M'']
    [Fact (M ∣ M')] [Fact (M' ∣ M'')] [Fact (M ∣ M'')]
    [NeZero (M'/M)] [NeZero (M''/M')] [NeZero (M''/M)] :
    ((Fin 4 → ZMod (M'/M)) × (Fin 4 → ZMod (M''/M'))) ≃ (Fin 4 → ZMod (M''/M)) :=
  ⟨fun p => r341_dig (M := M) (M' := M') (M'' := M'') p.1 p.2,
    r341_undig (M := M) (M' := M') (M'' := M''),
    fun p => r341_dig_undig (M := M) (M' := M') (M'' := M'') p.1 p.2,
    r341_undig_dig (M := M) (M' := M') (M'' := M'')⟩

/-- THE TWO FIBER PARAMETRIZATIONS AGREE. -/
theorem r341_composite_match {M M' M'' : ℕ} [NeZero M] [NeZero M'] [NeZero M'']
    [Fact (M ∣ M')] [Fact (M' ∣ M'')] [Fact (M ∣ M'')]
    (x : Fin 4 → ZMod M) (d₁ : Fin 4 → ZMod (M'/M)) (d₂ : Fin 4 → ZMod (M''/M')) :
    r336_product_equiv (L := M) (L' := M'') (x, r341_dig (M := M) (M' := M') (M'' := M'') d₁ d₂)
      = r336_product_equiv (L := M') (L' := M'')
          (r336_product_equiv (L := M) (L' := M') (x, d₁), d₂) := by
  have : NeZero (M'/M) := ⟨Nat.ne_of_gt (r341_quot_pos (Fact.out : M ∣ M'))⟩
  have : NeZero (M''/M') := ⟨Nat.ne_of_gt (r341_quot_pos (Fact.out : M' ∣ M''))⟩
  funext k
  have hq : (r341_dig (M := M) (M' := M') (M'' := M'') d₁ d₂ k).val
      = (d₁ k).val + (M'/M) * (d₂ k).val :=
    r341_dig_val (M := M) (M' := M') (M'' := M'') d₁ d₂ k
  have hL := r341_phi_val (L := M) (L' := M'') x
    (r341_dig (M := M) (M' := M') (M'' := M'') d₁ d₂) k
  rw [hq] at hL
  have hy' := r341_phi_val (L := M) (L' := M') x d₁ k
  have hR := r341_phi_val (L := M') (L' := M'')
    (r336_product_equiv (L := M) (L' := M') (x, d₁)) d₂ k
  rw [hy'] at hR
  apply ZMod.val_injective
  rw [hL, hR, Nat.mul_add, ← mul_assoc,
    show M * (M'/M) = M' from Nat.mul_div_cancel' (Fact.out : M ∣ M')]
  omega

/-! ### 2. The semigroup and the flow tower -/

/-- THE MARGINAL IS ADDITIVE. -/
theorem r341_marginal_add {M M' : ℕ} [NeZero M] [NeZero M'] [Fact (M ∣ M')]
    (w' v' : (Fin 4 → ZMod M') → ℝ) :
    ∀ x : Fin 4 → ZMod M,
      r340_marginal (w' + v') x = r340_marginal w' x + r340_marginal v' x := by
  intro x
  have : NeZero (M'/M) := ⟨Nat.ne_of_gt (r341_quot_pos (Fact.out : M ∣ M'))⟩
  unfold r340_marginal
  simp only [Pi.add_apply]
  rw [Finset.sum_add_distrib]

/-- THE MARGINAL IS HOMOGENEOUS. -/
theorem r341_marginal_smul {M M' : ℕ} [NeZero M] [NeZero M'] [Fact (M ∣ M')]
    (c : ℝ) (w' : (Fin 4 → ZMod M') → ℝ) :
    ∀ x : Fin 4 → ZMod M, r340_marginal (c • w') x = c * r340_marginal w' x := by
  intro x
  have : NeZero (M'/M) := ⟨Nat.ne_of_gt (r341_quot_pos (Fact.out : M ∣ M'))⟩
  unfold r340_marginal
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← Finset.mul_sum]

/-- THE SEMIGROUP (THE NAMED CARD): marginalizing twice IS marginalizing once. -/
theorem r341_marginal_semigroup {M M' M'' : ℕ} [NeZero M] [NeZero M'] [NeZero M'']
    [Fact (M ∣ M')] [Fact (M' ∣ M'')] [Fact (M ∣ M'')]
    (w'' : (Fin 4 → ZMod M'') → ℝ) (x : Fin 4 → ZMod M) :
    r340_marginal (M := M) (M' := M') (r340_marginal (M := M') (M' := M'') w'') x
      = r340_marginal (M := M) (M' := M'') w'' x := by
  have : NeZero (M'/M) := ⟨Nat.ne_of_gt (r341_quot_pos (Fact.out : M ∣ M'))⟩
  have : NeZero (M''/M') := ⟨Nat.ne_of_gt (r341_quot_pos (Fact.out : M' ∣ M''))⟩
  have : NeZero (M''/M) := ⟨Nat.ne_of_gt (r341_quot_pos (Fact.out : M ∣ M''))⟩
  have hL : r340_marginal (M := M) (M' := M') (r340_marginal (M := M') (M' := M'') w'') x
      = ∑ p : (Fin 4 → ZMod (M'/M)) × (Fin 4 → ZMod (M''/M')),
        w'' (r336_product_equiv (L := M') (L' := M'')
          (r336_product_equiv (L := M) (L' := M') (x, p.1), p.2)) := by
    unfold r340_marginal
    rw [Fintype.sum_prod_type]
  have hR : r340_marginal (M := M) (M' := M'') w'' x
      = ∑ p : (Fin 4 → ZMod (M'/M)) × (Fin 4 → ZMod (M''/M')),
        w'' (r336_product_equiv (L := M') (L' := M'')
          (r336_product_equiv (L := M) (L' := M') (x, p.1), p.2)) := by
    unfold r340_marginal
    have h1 : ∑ d : Fin 4 → ZMod (M''/M), w'' (r336_product_equiv (L := M) (L' := M'') (x, d))
        = ∑ p : (Fin 4 → ZMod (M'/M)) × (Fin 4 → ZMod (M''/M')),
          w'' (r336_product_equiv (L := M) (L' := M'')
            (x, r341_dig (M := M) (M' := M') (M'' := M'') p.1 p.2)) :=
      (Fintype.sum_equiv (r341_quot_equiv (M := M) (M' := M') (M'' := M''))
        (fun p => w'' (r336_product_equiv (L := M) (L' := M'')
          (x, r341_dig (M := M) (M' := M') (M'' := M'') p.1 p.2)))
        (fun d => w'' (r336_product_equiv (L := M) (L' := M'') (x, d)))
        (fun _ => rfl)).symm
    rw [h1]
    exact Finset.sum_congr rfl (fun p _ =>
      congrArg w'' (r341_composite_match (M := M) (M' := M') (M'' := M'') x p.1 p.2))
  rw [hL, hR]

/-- THE FLOW TOWER: two adjacent RG flow equations compose to the long one. -/
theorem r341_flow_tower {M M' M'' : ℕ} [NeZero M] [NeZero M'] [NeZero M'']
    [Fact (M ∣ M')] [Fact (M' ∣ M'')] [Fact (M ∣ M'')]
    (w : (Fin 4 → ZMod M) → ℝ) (w' : (Fin 4 → ZMod M') → ℝ)
    (w'' : (Fin 4 → ZMod M'') → ℝ)
    (_hw : ∀ x, 0 < w x) (hw' : ∀ x', 0 < w' x') (_hw'' : ∀ x'', 0 < w'' x'')
    (h1 : ∀ x' : Fin 4 → ZMod M',
      r340_marginal (M := M') (M' := M'') w'' x' * ∑ y' : Fin 4 → ZMod M', w' y'
        = w' x' * ∑ y'' : Fin 4 → ZMod M'', w'' y'')
    (h2 : ∀ x : Fin 4 → ZMod M,
      r340_marginal (M := M) (M' := M') w' x * ∑ y : Fin 4 → ZMod M, w y
        = w x * ∑ y' : Fin 4 → ZMod M', w' y')
    (x : Fin 4 → ZMod M) :
    r340_marginal (M := M) (M' := M'') w'' x * ∑ y : Fin 4 → ZMod M, w y
      = w x * ∑ y'' : Fin 4 → ZMod M'', w'' y'' := by
  have : NeZero (M'/M) := ⟨Nat.ne_of_gt (r341_quot_pos (Fact.out : M ∣ M'))⟩
  have hZ' : 0 < ∑ y' : Fin 4 → ZMod M', w' y' := r339_weight_pos w' hw'
  rw [← r341_marginal_semigroup (M := M) (M' := M') (M'' := M'') w'' x]
  have h2x : (∑ d₁ : Fin 4 → ZMod (M'/M),
        w' (r336_product_equiv (L := M) (L' := M') (x, d₁)))
      * ∑ y : Fin 4 → ZMod M, w y = w x * ∑ y' : Fin 4 → ZMod M', w' y' := h2 x
  refine mul_right_cancel₀ (ne_of_gt hZ') ?_
  have hterm : ∀ d₁ : Fin 4 → ZMod (M'/M),
      r340_marginal (M := M') (M' := M'') w'' (r336_product_equiv (L := M) (L' := M') (x, d₁))
        * ((∑ y' : Fin 4 → ZMod M', w' y') * ∑ y : Fin 4 → ZMod M, w y)
      = w' (r336_product_equiv (L := M) (L' := M') (x, d₁))
        * ((∑ y'' : Fin 4 → ZMod M'', w'' y'') * ∑ y : Fin 4 → ZMod M, w y) := by
    intro d₁
    have h1e := h1 (r336_product_equiv (L := M) (L' := M') (x, d₁))
    rw [← mul_assoc, h1e, mul_assoc]
  have hstep : ∑ d₁ : Fin 4 → ZMod (M'/M),
      r340_marginal (M := M') (M' := M'') w'' (r336_product_equiv (L := M) (L' := M') (x, d₁))
        * ((∑ y' : Fin 4 → ZMod M', w' y') * ∑ y : Fin 4 → ZMod M, w y)
      = ∑ d₁ : Fin 4 → ZMod (M'/M),
      w' (r336_product_equiv (L := M) (L' := M') (x, d₁))
        * ((∑ y'' : Fin 4 → ZMod M'', w'' y'') * ∑ y : Fin 4 → ZMod M, w y) :=
    Finset.sum_congr rfl (fun d₁ _ => hterm d₁)
  change (∑ d₁ : Fin 4 → ZMod (M'/M),
      r340_marginal (M := M') (M' := M'') w'' (r336_product_equiv (L := M) (L' := M') (x, d₁)))
      * (∑ y : Fin 4 → ZMod M, w y) * (∑ y' : Fin 4 → ZMod M', w' y')
    = w x * (∑ y'' : Fin 4 → ZMod M'', w'' y'') * (∑ y' : Fin 4 → ZMod M', w' y')
  rw [mul_assoc, mul_comm (∑ y : Fin 4 → ZMod M, w y) (∑ y' : Fin 4 → ZMod M', w' y'),
    Finset.sum_mul, hstep, ← Finset.sum_mul,
    mul_comm (∑ y'' : Fin 4 → ZMod M'', w'' y'') (∑ y : Fin 4 → ZMod M, w y),
    ← mul_assoc, h2x]
  ring

/-! ### 3. The Gibbs measure -/

/-- THE GIBBS MEASURE: the flow family's normalized weight. -/
def r341_gibbsMeasure (W : r340_GibbsFlowFamily) (L : ℕ) [NeZero L] :
    (Fin 4 → ZMod L) → ℝ :=
  fun x => W.w L x / ∑ z : Fin 4 → ZMod L, W.w L z

/-- THE MEASURE IS STRICTLY POSITIVE. -/
theorem r341_measure_pos (W : r340_GibbsFlowFamily) (L : ℕ) [NeZero L]
    (x : Fin 4 → ZMod L) : 0 < r341_gibbsMeasure W L x :=
  div_pos (W.wpos L x) (r339_weight_pos (W.w L) (W.wpos L))

/-- THE MEASURE IS A PARTITION: the Gibbs measure sums to one. -/
theorem r341_measure_partition (W : r340_GibbsFlowFamily) (L : ℕ) [NeZero L] :
    ∑ x : Fin 4 → ZMod L, r341_gibbsMeasure W L x = 1 := by
  have hZ : 0 < ∑ z : Fin 4 → ZMod L, W.w L z := r339_weight_pos (W.w L) (W.wpos L)
  unfold r341_gibbsMeasure
  rw [← Finset.sum_div, div_self (ne_of_gt hZ)]

/-- THE WEIGHTED STATE IS THE MEASURE'S EXPECTATION. -/
theorem r341_measure_state (W : r340_GibbsFlowFamily) (L : ℕ) [NeZero L]
    (F : (Fin 4 → ZMod L) → ℝ) :
    r339_weightState (W.w L) F
      = ∑ x : Fin 4 → ZMod L, F x * r341_gibbsMeasure W L x := by
  have hZ : 0 < ∑ z : Fin 4 → ZMod L, W.w L z := r339_weight_pos (W.w L) (W.wpos L)
  unfold r339_weightState r341_gibbsMeasure
  rw [div_eq_iff (ne_of_gt hZ), Finset.sum_mul]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [← mul_div_assoc, div_mul_cancel₀ _ (ne_of_gt hZ)]

/-- THE MEASURE MARGINALIZES EXACTLY. -/
theorem r341_measure_marginal (W : r340_GibbsFlowFamily) {M M' : ℕ} [NeZero M]
    [NeZero M'] [Fact (M ∣ M')] (x : Fin 4 → ZMod M) :
    r340_marginal (r341_gibbsMeasure W M') x = r341_gibbsMeasure W M x := by
  have : NeZero (M'/M) := ⟨Nat.ne_of_gt (r341_quot_pos (Fact.out : M ∣ M'))⟩
  have hZ : 0 < ∑ z : Fin 4 → ZMod M, W.w M z := r339_weight_pos (W.w M) (W.wpos M)
  have hZ' : 0 < ∑ z : Fin 4 → ZMod M', W.w M' z :=
    r339_weight_pos (W.w M') (W.wpos M')
  have hm : r340_marginal (W.w M') x * ∑ z : Fin 4 → ZMod M, W.w M z
      = W.w M x * ∑ z : Fin 4 → ZMod M', W.w M' z := W.flow x
  unfold r340_marginal r341_gibbsMeasure
  rw [← Finset.sum_div, div_eq_div_iff (ne_of_gt hZ') (ne_of_gt hZ)]
  exact hm

/-- THE MEASURE'S STATES ARE CONSISTENT. -/
theorem r341_measure_cons (W : r340_GibbsFlowFamily) {M M' : ℕ} [NeZero M] [NeZero M']
    [Fact (M ∣ M')] (F : (Fin 4 → ZMod M) → ℝ) :
    ∑ x' : Fin 4 → ZMod M', F (zmodProj x') * r341_gibbsMeasure W M' x'
      = ∑ x : Fin 4 → ZMod M, F x * r341_gibbsMeasure W M x := by
  have h1 : r339_weightState (W.w M') (fun x' => F (zmodProj x'))
      = ∑ x' : Fin 4 → ZMod M', F (zmodProj x') * r341_gibbsMeasure W M' x' :=
    r341_measure_state W M' (fun x' => F (zmodProj x'))
  have h2 : r339_weightState (W.w M) F
      = ∑ x : Fin 4 → ZMod M, F x * r341_gibbsMeasure W M x :=
    r341_measure_state W M F
  rw [← h1, r340_flow_cons W F, h2]

end CylinderSemigroup
end
