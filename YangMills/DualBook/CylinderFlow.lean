/-
  R340 — THE RG MARGINAL AND THE GIBBS FLOW
  (THE NINTH INFINITE-VOLUME STONE).

  The card R339 named at its close: the Boltzmann lift reduces the Gibbs
  obligation to the energies' PROJECTIVE CONSISTENCY — the RG/Balaban
  bookkeeping — and nothing else. This is that stone, in its most
  irreducible form: THE FIBER MARGINAL and THE GIBBS FLOW — the
  renormalization step, its composition law, and the family condition
  that finally carries a genuinely interacting weight system.

  Baseline: 7baa26d (R339 CylinderWeight green, 154/154, 0 warnings,
  19/19 notary clean). Target 155/155.
-/

import YangMills.DualBook.CylinderWeight

noncomputable section
open scoped Classical
namespace CylinderFlow
open NonabelianWilson TimeReflection WilsonChannel OSAssembly MixedPlane VolumeUniform
open CylinderConsistency CylinderZMod CylinderFraction CylinderPushforward CylinderState
open CylinderFamily CylinderWeight

/-! ### 0. The private cores (the projection plumbing) -/

private theorem r340_quot_pos {M M' : ℕ} [NeZero M] [NeZero M'] (h : M ∣ M') :
    0 < M' / M :=
  Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_neZero M') h) (Nat.pos_of_neZero M)

private theorem r340_proj_add {M M' : ℕ} [NeZero M] [NeZero M'] [Fact (M ∣ M')]
    (y' z' : Fin 4 → ZMod M') :
    zmodProj (L := M) (L' := M') (y' + z')
      = zmodProj (L := M) (L' := M') y' + zmodProj (L := M) (L' := M') z' := by
  funext k
  have h : (ZMod.castHom (Fact.out : M ∣ M') (ZMod M)) (y' k + z' k)
      = (ZMod.castHom (Fact.out : M ∣ M') (ZMod M)) (y' k)
        + (ZMod.castHom (Fact.out : M ∣ M') (ZMod M)) (z' k) :=
    map_add _ (y' k) (z' k)
  simpa only [zmodProj, Pi.add_apply, ZMod.castHom_apply] using h

private theorem r340_mul_ker {M M' : ℕ} [NeZero M] [NeZero M'] [Fact (M ∣ M')]
    (d : Fin 4 → ZMod (M'/M)) :
    zmodProj (L := M) (L' := M') (fun k => ((M * (d k).val : ℕ) : ZMod M')) = 0 := by
  have : NeZero (M' / M) := ⟨Nat.ne_of_gt (r340_quot_pos (Fact.out : M ∣ M'))⟩
  rw [r335_ker_iff]
  intro k
  have hlt : M * (d k).val < M' := by
    calc M * (d k).val < M * (M' / M) :=
          Nat.mul_lt_mul_of_pos_left (ZMod.val_lt (d k)) (Nat.pos_of_neZero M)
      _ = M' := Nat.mul_div_cancel' (Fact.out : M ∣ M')
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  exact dvd_mul_right M (d k).val

private theorem r340_proj_fiber {M M' : ℕ} [NeZero M] [NeZero M'] [Fact (M ∣ M')]
    (x : Fin 4 → ZMod M) (d : Fin 4 → ZMod (M'/M)) :
    zmodProj (L := M) (L' := M') (r336_product_equiv (L := M) (L' := M') (x, d)) = x := by
  show zmodProj (L := M) (L' := M')
    (zmodE (L' := M') x + fun k => ((M * (d k).val : ℕ) : ZMod M')) = x
  rw [r340_proj_add, r334_zmod_retraction, r340_mul_ker, add_zero]

private theorem r340_zmod1_eq (a : ZMod 1) : a = 0 :=
  Subsingleton.elim a 0

/-! ### 1. The marginal (the RG step, its positivity, and its law) -/

/-- THE FIBER MARGINAL (THE RG STEP): the coarse weight's candidate is
the fine weight summed over the fiber. -/
def r340_marginal {M M' : ℕ} [NeZero M] [NeZero M'] [Fact (M ∣ M')]
    (w' : (Fin 4 → ZMod M') → ℝ) : (Fin 4 → ZMod M) → ℝ :=
  have : NeZero (M' / M) := ⟨Nat.ne_of_gt (r340_quot_pos (Fact.out : M ∣ M'))⟩
  fun x => ∑ d : Fin 4 → ZMod (M'/M), w' (r336_product_equiv (L := M) (L' := M') (x, d))

/-- THE MARGINAL OF A POSITIVE WEIGHT IS POSITIVE. -/
theorem r340_marginal_pos {M M' : ℕ} [NeZero M] [NeZero M'] [Fact (M ∣ M')]
    (w' : (Fin 4 → ZMod M') → ℝ) (hw' : ∀ x', 0 < w' x')
    (x : Fin 4 → ZMod M) : 0 < r340_marginal w' x := by
  have : NeZero (M' / M) := ⟨Nat.ne_of_gt (r340_quot_pos (Fact.out : M ∣ M'))⟩
  unfold r340_marginal
  exact Finset.sum_pos (fun d _ => hw' (r336_product_equiv (L := M) (L' := M') (x, d)))
    Finset.univ_nonempty

/-- THE MARGINAL LAW (THE NAMED CARD): the fine state of any lifted
observable IS the coarse state against the marginal. -/
theorem r340_marginal_law {M M' : ℕ} [NeZero M] [NeZero M'] [Fact (M ∣ M')]
    (w' : (Fin 4 → ZMod M') → ℝ) (F : (Fin 4 → ZMod M) → ℝ) :
    r339_weightState w' (fun x' => F (zmodProj x')) = r339_weightState (r340_marginal w') F := by
  have : NeZero (M' / M) := ⟨Nat.ne_of_gt (r340_quot_pos (Fact.out : M ∣ M'))⟩
  have hnum : ∑ x' : Fin 4 → ZMod M', F (zmodProj x') * w' x'
      = ∑ x : Fin 4 → ZMod M, F x * r340_marginal w' x := by
    have h1 : ∑ x' : Fin 4 → ZMod M', F (zmodProj x') * w' x'
        = ∑ p : (Fin 4 → ZMod M) × (Fin 4 → ZMod (M'/M)),
          F p.1 * w' (r336_product_equiv (L := M) (L' := M') p) :=
      (Fintype.sum_equiv (r336_product_equiv (L := M) (L' := M'))
        (fun p => F p.1 * w' (r336_product_equiv (L := M) (L' := M') p))
        (fun x' => F (zmodProj x') * w' x')
        (fun p => (congrArg (fun t => F t * w' (r336_product_equiv (L := M) (L' := M') p))
          (r340_proj_fiber p.1 p.2)).symm)).symm
    rw [h1, Fintype.sum_prod_type]
    dsimp only
    simp_rw [← Finset.mul_sum]
    rfl
  have hden : ∑ x' : Fin 4 → ZMod M', w' x'
      = ∑ x : Fin 4 → ZMod M, r340_marginal w' x := by
    have h1 : ∑ x' : Fin 4 → ZMod M', w' x'
        = ∑ p : (Fin 4 → ZMod M) × (Fin 4 → ZMod (M'/M)),
          w' (r336_product_equiv (L := M) (L' := M') p) :=
      (Fintype.sum_equiv (r336_product_equiv (L := M) (L' := M'))
        (fun p => w' (r336_product_equiv (L := M) (L' := M') p))
        (fun x' => w' x')
        (fun _ => rfl)).symm
    rw [h1, Fintype.sum_prod_type]
    rfl
  simp only [r339_weightState, hnum, hden]

/-- THE MARGINAL OF A CYLINDER WEIGHT. -/
theorem r340_marginal_cylinder {M M' : ℕ} [NeZero M] [NeZero M'] [Fact (M ∣ M')]
    (w : (Fin 4 → ZMod M) → ℝ) (w' : (Fin 4 → ZMod M') → ℝ)
    (hc : ∀ x' : Fin 4 → ZMod M', w' x' = w (zmodProj x')) (x : Fin 4 → ZMod M) :
    r340_marginal w' x = ((M' / M) ^ 4 : ℕ) • w x := by
  have : NeZero (M' / M) := ⟨Nat.ne_of_gt (r340_quot_pos (Fact.out : M ∣ M'))⟩
  unfold r340_marginal
  have h1 : ∑ d : Fin 4 → ZMod (M'/M), w' (r336_product_equiv (L := M) (L' := M') (x, d))
      = ∑ _d : Fin 4 → ZMod (M'/M), w x :=
    Finset.sum_congr rfl
      (fun d _ => by rw [hc (r336_product_equiv (L := M) (L' := M') (x, d)), r340_proj_fiber x d])
  rw [h1, Finset.sum_const, Finset.card_univ, r335_torus_card]

/-! ### 2. The Gibbs flow family (the interacting half-step's true condition) -/

/-- THE GIBBS FLOW FAMILY: strictly positive weights at every volume,
whose coarse weight is the fine weight's marginal UP TO NORMALIZATION. -/
structure r340_GibbsFlowFamily where
  w : (L : ℕ) → [NeZero L] → ((Fin 4 → ZMod L) → ℝ)
  wpos : ∀ (L : ℕ) [NeZero L] (x : Fin 4 → ZMod L), 0 < w L x
  flow : ∀ {M M' : ℕ} [NeZero M] [NeZero M'] [Fact (M ∣ M')]
      (x : Fin 4 → ZMod M),
      r340_marginal (w M') x * ∑ z : Fin 4 → ZMod M, w M z
        = w M x * ∑ x' : Fin 4 → ZMod M', w M' x'

/-- THE FLOW GIVES CONSISTENT STATES (THE NAMED CARD). -/
theorem r340_flow_cons (W : r340_GibbsFlowFamily) {M M' : ℕ} [NeZero M] [NeZero M']
    [Fact (M ∣ M')] (F : (Fin 4 → ZMod M) → ℝ) :
    r339_weightState (W.w M') (fun x' => F (zmodProj x')) = r339_weightState (W.w M) F := by
  rw [r340_marginal_law]
  have hS : 0 < ∑ z : Fin 4 → ZMod M, W.w M z := r339_weight_pos _ (W.wpos M)
  have hdm : 0 < ∑ x : Fin 4 → ZMod M, r340_marginal (W.w M') x :=
    r339_weight_pos _ (r340_marginal_pos (W.w M') (W.wpos M'))
  have hsum : (∑ x : Fin 4 → ZMod M, r340_marginal (W.w M') x) * (∑ z : Fin 4 → ZMod M, W.w M z)
      = (∑ z : Fin 4 → ZMod M, W.w M z) * (∑ x' : Fin 4 → ZMod M', W.w M' x') := by
    rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun x _ => W.flow x)
  have hmeq : ∑ x : Fin 4 → ZMod M, r340_marginal (W.w M') x
      = ∑ x' : Fin 4 → ZMod M', W.w M' x' :=
    mul_right_cancel₀ (ne_of_gt hS)
      (by rw [mul_comm (∑ x' : Fin 4 → ZMod M', W.w M' x') (∑ z : Fin 4 → ZMod M, W.w M z)];
          exact hsum)
  have hnum : (∑ x : Fin 4 → ZMod M, F x * r340_marginal (W.w M') x)
        * (∑ z : Fin 4 → ZMod M, W.w M z)
      = (∑ x : Fin 4 → ZMod M, F x * W.w M x) * (∑ x' : Fin 4 → ZMod M', W.w M' x') := by
    rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun x _ => by rw [mul_assoc, W.flow x, ← mul_assoc])
  simp only [r339_weightState]
  rw [div_eq_div_iff (ne_of_gt hdm) (ne_of_gt hS), hmeq]
  exact hnum

/-- THE FLOW FAMILY INHABITS THE CONSISTENT STATE FAMILY. -/
def r340_flowFamily (W : r340_GibbsFlowFamily) : r338_StateFamily where
  ω := fun L _ F => r339_weightState (W.w L) F
  add := fun F G => r339_wstate_add (W.w _) F G
  smul := fun c F => r339_wstate_smul (W.w _) c F
  neg := fun F => r339_wstate_neg (W.w _) F
  const := fun c => r339_wstate_const (W.w _) (W.wpos _) c
  one := r339_wstate_one (W.w _) (W.wpos _)
  nonneg := fun F h => r339_wstate_nonneg (W.w _) (W.wpos _) F h
  mono := fun F G h => r339_wstate_mono (W.w _) (W.wpos _) F G h
  cons := fun F => r340_flow_cons W F

/-- THE KOLMOGOROV HEART FOR EVERY FLOW FAMILY. -/
theorem r340_flow_wellDefined (W : r340_GibbsFlowFamily)
    (M M' M'' : ℕ) [NeZero M] [NeZero M'] [NeZero M'']
    [Fact (M ∣ M'')] [Fact (M' ∣ M'')]
    (F : (Fin 4 → ZMod M) → ℝ) (F' : (Fin 4 → ZMod M') → ℝ)
    (hagree : ∀ x'' : Fin 4 → ZMod M'', F (zmodProj x'') = F' (zmodProj x'')) :
    (r340_flowFamily W).ω M F = (r340_flowFamily W).ω M' F' :=
  r338_wellDefined (r340_flowFamily W) M M' M'' F F' hagree

/-- THE CROSS-LEVEL ADD FOR EVERY FLOW FAMILY. -/
theorem r340_flow_limit_add (W : r340_GibbsFlowFamily)
    (M M' M'' : ℕ) [NeZero M] [NeZero M'] [NeZero M'']
    [Fact (M ∣ M'')] [Fact (M' ∣ M'')]
    (F : (Fin 4 → ZMod M) → ℝ) (G : (Fin 4 → ZMod M') → ℝ) :
    (r340_flowFamily W).ω M'' (fun x'' => F (zmodProj x'') + G (zmodProj x''))
      = (r340_flowFamily W).ω M F + (r340_flowFamily W).ω M' G :=
  r338_limit_add (r340_flowFamily W) M M' M'' F G

/-! ### 3. The one-volume collapse (the cylinder condition's honest obituary) -/

/-- THE ONE-VOLUME COLLAPSE, PER VOLUME. -/
theorem r340_cylinder_const (W : r339_CylWeightFamily) (L : ℕ) [NeZero L]
    (x y : Fin 4 → ZMod L) : W.w L x = W.w L y := by
  have : NeZero 1 := ⟨one_ne_zero⟩
  have : Fact (1 ∣ L) := ⟨one_dvd L⟩
  have h1 : W.w L x = W.w 1 (zmodProj (L := 1) (L' := L) x) := W.wcons (M := 1) (M' := L) x
  have h2 : W.w L y = W.w 1 (zmodProj (L := 1) (L' := L) y) := W.wcons (M := 1) (M' := L) y
  have h3 : zmodProj (L := 1) (L' := L) x = zmodProj (L := 1) (L' := L) y := by
    funext k
    exact (r340_zmod1_eq _).trans (r340_zmod1_eq _).symm
  rw [h1, h2, h3]

/-- THE ONE-VOLUME COLLAPSE, ACROSS VOLUMES. -/
theorem r340_cylinder_const_cross (W : r339_CylWeightFamily) (M M' : ℕ) [NeZero M] [NeZero M']
    (x : Fin 4 → ZMod M) (x' : Fin 4 → ZMod M') : W.w M x = W.w M' x' := by
  have : NeZero 1 := ⟨one_ne_zero⟩
  have : Fact (1 ∣ M) := ⟨one_dvd M⟩
  have : Fact (1 ∣ M') := ⟨one_dvd M'⟩
  have h1 : W.w M x = W.w 1 (zmodProj (L := 1) (L' := M) x) := W.wcons (M := 1) (M' := M) x
  have h2 : W.w M' x' = W.w 1 (zmodProj (L := 1) (L' := M') x') := W.wcons (M := 1) (M' := M') x'
  have h4 : zmodProj (L := 1) (L' := M) x = zmodProj (L := 1) (L' := M') x' := by
    funext k
    exact (r340_zmod1_eq _).trans (r340_zmod1_eq _).symm
  rw [h1, h2, h4]

/-- THE ENERGY COLLAPSE. -/
theorem r340_ecylinder_const (E : r339_CylEnergyFamily) (L : ℕ) [NeZero L]
    (x y : Fin 4 → ZMod L) : E.e L x = E.e L y := by
  have : NeZero 1 := ⟨one_ne_zero⟩
  have : Fact (1 ∣ L) := ⟨one_dvd L⟩
  have h1 : E.e L x = E.e 1 (zmodProj (L := 1) (L' := L) x) := E.econs (M := 1) (M' := L) x
  have h2 : E.e L y = E.e 1 (zmodProj (L := 1) (L' := L) y) := E.econs (M := 1) (M' := L) y
  have h3 : zmodProj (L := 1) (L' := L) x = zmodProj (L := 1) (L' := L) y := by
    funext k
    exact (r340_zmod1_eq _).trans (r340_zmod1_eq _).symm
  rw [h1, h2, h3]

/-! ### 4. The bridge: R339 contained in R340 -/

/-- EVERY CYLINDER FAMILY IS A FLOW FAMILY. -/
def r340_cylinder_isFlow (W : r339_CylWeightFamily) : r340_GibbsFlowFamily where
  w := fun L _ x => W.w L x
  wpos := fun L _ x => W.wpos L x
  flow := by
    intro M M' _ _ _ x
    have h1 := r340_marginal_cylinder (W.w M) (W.w M') W.wcons x
    have h2 : ∑ x' : Fin 4 → ZMod M', W.w M' x'
        = ((M' / M) ^ 4 : ℕ) • ∑ z : Fin 4 → ZMod M, W.w M z :=
      (Finset.sum_congr rfl (fun x' _ => W.wcons x')).trans
        (r336_fiber_sum (L := M) (L' := M') (F := W.w M))
    rw [h1, h2, nsmul_eq_mul, nsmul_eq_mul]
    ring

/-! ### 5. The pinned family (the first non-uniform flow inhabitant) -/

/-- THE PINNED WEIGHT: a Haar part c/L^4 plus a defect mass (1-c) at the origin. -/
def r340_pinnedWeight (c : ℝ) (L : ℕ) [NeZero L] : (Fin 4 → ZMod L) → ℝ :=
  fun x => c / ((L : ℝ) ^ 4) + (1 - c) * (if x = 0 then (1 : ℝ) else 0)

private theorem r340_origin_sum (L : ℕ) [NeZero L] :
    ∑ x : Fin 4 → ZMod L, (if x = 0 then (1 : ℝ) else 0) = 1 := by
  simp

private theorem r340_delta_count {M M' : ℕ} [NeZero M] [NeZero M'] [Fact (M ∣ M')]
    [NeZero (M' / M)] (x : Fin 4 → ZMod M) :
    ∑ d : Fin 4 → ZMod (M'/M),
      (if r336_product_equiv (L := M) (L' := M') (x, d) = 0 then (1 : ℝ) else 0)
      = if x = 0 then (1 : ℝ) else 0 := by
  by_cases hx : x = 0
  · subst hx
    have h00 : r336_product_equiv (L := M) (L' := M')
        ((0 : Fin 4 → ZMod M), (0 : Fin 4 → ZMod (M'/M))) = 0 := by
      funext k
      simp only [r336_product_equiv, Equiv.coe_fn_mk, zmodE, Pi.add_apply, Pi.zero_apply,
        ZMod.val_zero, mul_zero, Nat.cast_zero, add_zero]
    have hker : ∀ d : Fin 4 → ZMod (M'/M),
        r336_product_equiv (L := M) (L' := M') ((0 : Fin 4 → ZMod M), d) = 0 ↔ d = 0 := by
      intro d
      rw [← h00, (r336_product_equiv (L := M) (L' := M')).injective.eq_iff,
        Prod.mk.injEq, eq_self_iff_true, true_and]
    simp [hker]
  · have hz0 : zmodProj (L := M) (L' := M') (0 : Fin 4 → ZMod M') = 0 := by
      funext k
      simp only [zmodProj, Pi.zero_apply, ZMod.cast_zero]
    have hne : ∀ d : Fin 4 → ZMod (M'/M),
        r336_product_equiv (L := M) (L' := M') (x, d) ≠ 0 :=
      fun d h => hx ((r340_proj_fiber x d).symm.trans
        ((congrArg (zmodProj (L := M) (L' := M')) h).trans hz0))
    simp [hx, hne]

/-- THE PINNED WEIGHT IS STRICTLY POSITIVE. -/
theorem r340_pinned_pos {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (L : ℕ) [NeZero L]
    (x : Fin 4 → ZMod L) : 0 < r340_pinnedWeight c L x := by
  have hL4 : (0 : ℝ) < (L : ℝ) ^ 4 := pow_pos (Nat.cast_pos.mpr (Nat.pos_of_neZero L)) 4
  by_cases hx : x = 0
  · simp only [r340_pinnedWeight, hx, ↓reduceIte, mul_one]
    exact add_pos_of_pos_of_nonneg (div_pos hc0 hL4) (sub_nonneg.mpr hc1)
  · simp only [r340_pinnedWeight, hx, ↓reduceIte, mul_zero, add_zero]
    exact div_pos hc0 hL4

/-- THE PINNED PARTITION IS ONE. -/
theorem r340_pinned_partition (c : ℝ) (L : ℕ) [NeZero L] :
    ∑ x : Fin 4 → ZMod L, r340_pinnedWeight c L x = 1 := by
  have hL4 : ((L : ℝ) ^ 4) ≠ 0 :=
    pow_ne_zero 4 (Nat.cast_ne_zero.mpr (NeZero.ne L))
  have h1 : ∑ x : Fin 4 → ZMod L, r340_pinnedWeight c L x
      = ∑ x : Fin 4 → ZMod L,
        (c / ((L : ℝ) ^ 4) + (1 - c) * (if x = 0 then (1 : ℝ) else 0)) :=
    Finset.sum_congr rfl (fun _ _ => rfl)
  rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, r340_origin_sum, mul_one,
    Finset.sum_const, Finset.card_univ, r335_torus_card, nsmul_eq_mul, Nat.cast_pow,
    mul_div_cancel₀ _ hL4]
  ring

/-- THE PINNED MARGINAL IS ITSELF (THE HEART). -/
theorem r340_pinned_marginal (c : ℝ) {M M' : ℕ} [NeZero M] [NeZero M'] [Fact (M ∣ M')]
    (x : Fin 4 → ZMod M) :
    r340_marginal (r340_pinnedWeight c M') x = r340_pinnedWeight c M x := by
  have : NeZero (M' / M) := ⟨Nat.ne_of_gt (r340_quot_pos (Fact.out : M ∣ M'))⟩
  have hq0 : (((M' / M : ℕ) : ℝ) ^ 4) ≠ 0 :=
    pow_ne_zero 4 (Nat.cast_ne_zero.mpr (NeZero.ne (M' / M)))
  have hV : ((M' : ℝ) ^ 4) = ((M : ℝ) ^ 4) * (((M' / M : ℕ) : ℝ) ^ 4) := by
    have h := r336_volume_decomposition (L := M) (L' := M')
    exact_mod_cast h
  unfold r340_marginal
  have hsplit : ∑ d : Fin 4 → ZMod (M'/M),
        r340_pinnedWeight c M' (r336_product_equiv (L := M) (L' := M') (x, d))
      = ∑ d : Fin 4 → ZMod (M'/M),
        (c / ((M' : ℝ) ^ 4)
          + (1 - c) * (if r336_product_equiv (L := M) (L' := M') (x, d) = 0 then (1 : ℝ) else 0)) :=
    Finset.sum_congr rfl (fun _ _ => rfl)
  rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, r340_delta_count,
    Finset.sum_const, Finset.card_univ, r335_torus_card, nsmul_eq_mul, Nat.cast_pow,
    hV, ← mul_div_assoc, mul_comm ((M : ℝ) ^ 4) (((M' / M : ℕ) : ℝ) ^ 4),
    mul_div_mul_left _ _ hq0]
  rfl

/-- THE PINNED FAMILY: the Haar-part-plus-defect-mass is a Gibbs flow family. -/
def r340_pinnedFamily {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) : r340_GibbsFlowFamily where
  w := fun L _ x => r340_pinnedWeight c L x
  wpos := fun L _ x => r340_pinned_pos hc0 hc1 L x
  flow := fun x => by
    rw [r340_pinned_marginal c x, r340_pinned_partition c _, r340_pinned_partition c _]

/-- THE PINNED FAMILY IS NOT UNIFORM. -/
theorem r340_pinned_nonuniform (c : ℝ) (_hc0 : 0 < c) (hc1 : c < 1) (L : ℕ) [NeZero L]
    (hL : 2 ≤ L) : r340_pinnedWeight c L 0 ≠ r340_pinnedWeight c L (fun _ => 1) := by
  have hone : (fun _ : Fin 4 => (1 : ZMod L)) ≠ 0 := by
    intro h
    have hk : (1 : ZMod L) = 0 := congrFun h 0
    have hval : (1 : ZMod L).val = 0 := by rw [hk, ZMod.val_zero]
    have h2 : (1 : ZMod L) = ((1 : ℕ) : ZMod L) := Nat.cast_one.symm
    rw [h2, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hval
    omega
  simp only [r340_pinnedWeight, ↓reduceIte, hone, mul_one, mul_zero, add_zero]
  intro hcontra
  linarith

end CylinderFlow
end
