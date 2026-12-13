/-
  R336 — THE UNIFORM PUSHFORWARD (THE FIFTH INFINITE-VOLUME STONE).

  The card R335 named at its close: "THE FRACTION IS A COUNTING MEASURE.
  The transfer to probability measures (lifts of states, uniform measure
  weights) rides the already-green budget law R333 carries; this card
  counts points." Gemini's relay named the work: "please author the next
  stone of the infinite-volume limit on top of CylinderFraction." This is
  that card, in its most irreducible form: THE UNIFORM PUSHFORWARD — the
  measure half of the cylinder story, the seed of the state-family lift.

  THE IRREDUCIBLE CUT: R335 counted the image (the fraction (L/L')^4)
  and the fibers (each carrying (L'/L)^4 points) but only as CARDS. The
  infinite-volume limit needs those cards to ACT: a state family lives
  on measures, and the first honest question is whether the uniform
  measure on the big torus, pushed through the cylinder projection,
  IS the uniform measure on the small one. Three facts make the
  transfer honest, and every one of them is retraction algebra plus
  the counting R335 already proved:

  1. THE PRODUCT DECOMPOSITION (`r336_product_equiv`). The big torus
     IS the small torus times the quotient torus: every big
     configuration factors UNIQUELY as (its reduction, its quotient
     coordinate) — the section carries the small part, the
     coordinatewise multiples of `L` carry the quotient part.

  2. THE VOLUME DECOMPOSITION (`r336_volume_decomposition`). Through
     the bijection: `L'^4 = L^4 · (L'/L)^4`.

  3. THE FIBER SUM (`r336_fiber_sum`, THE WORKHORSE). Summing any
     function pulled back through the reduction over the WHOLE big
     torus counts every small point exactly its fiber's worth:
     `∑ F (proj x') = (L'/L)^4 · ∑ F x`.

  4. THE UNIFORM PUSHFORWARD (`r336_pushforward`, THE NAMED CARD).
     Normalizing by the volumes: the uniform measure's integral of any
     observable at the big volume EQUALS its integral at the small
     volume — uniform pushes to uniform, exactly.

  5. THE TOWER (`r336_tower_proj`, `r336_tower_pushforward`). The
     composite reduction is the direct reduction, so the tower's
     pushforward is the direct pushforward at every height of the tower.

  Baseline: 117b72b (R335 CylinderFraction green, 150/150, 0 warnings,
  13/13 notary clean). Target 151/151.
-/

import YangMills.DualBook.CylinderFraction

noncomputable section
open scoped Classical
namespace CylinderPushforward
open NonabelianWilson TimeReflection WilsonChannel OSAssembly MixedPlane VolumeUniform
open CylinderConsistency CylinderZMod CylinderFraction

/-! ### 1. The private cores (chains R334/R335 already proved green) -/

/-- THE CAST-VAL CORE: reducing a representative and reading its value
gives reduction modulo `L`. -/
private theorem r336_cast_nat_val {L L' : ℕ} [NeZero L] [NeZero L'] [Fact (L ∣ L')] (n : ℕ) :
    (ZMod.cast ((n : ℕ) : ZMod L') : ZMod L).val = n % L := by
  have h : (ZMod.castHom (Fact.out : L ∣ L') (ZMod L)) (n : ZMod L') = (n : ZMod L) :=
    map_natCast _ n
  rw [ZMod.castHom_apply] at h
  rw [h, ZMod.val_natCast]

/-- The retraction respects addition. -/
private theorem r336_proj_add {L L' : ℕ} [NeZero L] [NeZero L'] [Fact (L ∣ L')]
    (y z : Fin 4 → ZMod L') :
    zmodProj (L := L) (L' := L') (y + z)
      = zmodProj (L := L) (L' := L') y + zmodProj (L := L) (L' := L') z := by
  funext k
  have h : (ZMod.castHom (Fact.out : L ∣ L') (ZMod L)) (y k + z k)
      = (ZMod.castHom (Fact.out : L ∣ L') (ZMod L)) (y k)
        + (ZMod.castHom (Fact.out : L ∣ L') (ZMod L)) (z k) :=
    map_add _ (y k) (z k)
  simpa only [zmodProj, Pi.add_apply, ZMod.castHom_apply] using h

/-- THE QUOTIENT VOLUME IS A VOLUME: `L' / L ≥ 1` whenever `L ∣ L'`. -/
private theorem r336_quot_pos {L L' : ℕ} [NeZero L] [NeZero L'] (h : L ∣ L') : 0 < L' / L :=
  Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_neZero L') h) (Nat.pos_of_neZero L)

/-- THE QUOTIENT BOUND: `L * q < L'` whenever `q < L'/L`. -/
private theorem r336_quot_lt {L L' : ℕ} [NeZero L] [NeZero L'] [Fact (L ∣ L')]
    {q : ℕ} (hq : q < L' / L) : L * q < L' := by
  calc L * q < L * (L' / L) := Nat.mul_lt_mul_of_pos_left hq (Nat.pos_of_neZero L)
    _ = L' := Nat.mul_div_cancel' (Fact.out : L ∣ L')

/-- THE DIVISION BOUND: a representative below `L'` divides below `L' / L`. -/
private theorem r336_div_lt {L L' : ℕ} [NeZero L] [NeZero L'] [Fact (L ∣ L')]
    {a : ℕ} (ha : a < L') : a / L < L' / L :=
  Nat.div_lt_div_of_lt_of_dvd (Fact.out : L ∣ L') ha

/-- THE QUOTIENT VECTOR IS IN THE KERNEL: coordinatewise multiples of `L`
reduce to zero. -/
private theorem r336_mul_ker {L L' : ℕ} [NeZero L] [NeZero L'] [Fact (L ∣ L')]
    (n : Fin 4 → ZMod (L' / L)) :
    zmodProj (L := L) (L' := L') (fun k => ((L * (n k).val : ℕ) : ZMod L')) = 0 := by
  have : NeZero (L' / L) := ⟨Nat.ne_of_gt (r336_quot_pos (Fact.out : L ∣ L'))⟩
  rw [r335_ker_iff]
  intro k
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (r336_quot_lt (ZMod.val_lt (n k)))]
  exact dvd_mul_right L (n k).val

/-! ### 2. The product decomposition (the canonical coordinate system) -/

/-- THE FIRST ROUNDTRIP: the reduction of a factored configuration is
the small part. -/
private theorem r336_phi_proj {L L' : ℕ} [NeZero L] [NeZero L'] [Fact (L ∣ L')]
    (x : Fin 4 → ZMod L) (n : Fin 4 → ZMod (L' / L)) :
    zmodProj (L := L) (L' := L') (zmodE (L' := L') x + fun k => ((L * (n k).val : ℕ) : ZMod L'))
      = x := by
  rw [r336_proj_add, r334_zmod_retraction, r336_mul_ker, add_zero]

/-- THE SECOND ROUNDTRIP, FIRST HALF: a factored configuration's
representative is the sum of its parts. -/
private theorem r336_phi_val {L L' : ℕ} [NeZero L] [NeZero L'] [Fact (L ∣ L')]
    (x : Fin 4 → ZMod L) (n : Fin 4 → ZMod (L' / L)) (k : Fin 4) :
    ((zmodE (L' := L') x + fun k => ((L * (n k).val : ℕ) : ZMod L')) k).val
      = (x k).val + L * (n k).val := by
  have : NeZero (L' / L) := ⟨Nat.ne_of_gt (r336_quot_pos (Fact.out : L ∣ L'))⟩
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

/-- THE SECOND ROUNDTRIP, SECOND HALF: dividing the factored
representative by `L` reads off the quotient coordinate. -/
private theorem r336_phi_quot {L L' : ℕ} [NeZero L] [NeZero L'] [Fact (L ∣ L')]
    (x : Fin 4 → ZMod L) (n : Fin 4 → ZMod (L' / L)) (k : Fin 4) :
    (((zmodE (L' := L') x + fun k => ((L * (n k).val : ℕ) : ZMod L')) k).val / L : ℕ)
      = (n k).val := by
  have hxl : (x k).val < L := ZMod.val_lt (x k)
  rw [r336_phi_val x n k, Nat.add_mul_div_left _ _ (Nat.pos_of_neZero L),
    Nat.div_eq_of_lt hxl, Nat.zero_add]

/-- THE THIRD ROUNDTRIP: rebuilding a big configuration from its own
reduction and quotient coordinate gives it back. -/
private theorem r336_phi_roundtrip {L L' : ℕ} [NeZero L] [NeZero L'] [Fact (L ∣ L')]
    (y' : Fin 4 → ZMod L') (k : Fin 4) :
    (zmodE (L' := L') (zmodProj (L := L) (L' := L') y')
        + fun k => ((L * ((((y' k).val / L : ℕ) : ZMod (L' / L)).val) : ℕ) : ZMod L')) k
      = y' k := by
  have : NeZero (L' / L) := ⟨Nat.ne_of_gt (r336_quot_pos (Fact.out : L ∣ L'))⟩
  have hcv : (ZMod.cast (y' k) : ZMod L).val = (y' k).val % L := by
    calc (ZMod.cast (y' k) : ZMod L).val
        = (ZMod.cast (((y' k).val : ℕ) : ZMod L') : ZMod L).val := by rw [ZMod.natCast_zmod_val]
      _ = (y' k).val % L := r336_cast_nat_val (L := L) (L' := L') (y' k).val
  have h1 : zmodE (L' := L') (zmodProj (L := L) (L' := L') y') k
      = (((y' k).val % L : ℕ) : ZMod L') := by
    simp only [zmodE, zmodProj, hcv]
  have h2 : (((y' k).val / L : ℕ) : ZMod (L' / L)).val = (y' k).val / L := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (r336_div_lt (ZMod.val_lt (y' k)))]
  simp only [Pi.add_apply, h1, h2]
  rw [← Nat.cast_add, Nat.mod_add_div, ZMod.natCast_zmod_val]

/-- THE PRODUCT DECOMPOSITION (THE CANONICAL COORDINATE SYSTEM): the
big torus IS the small torus times the quotient torus. -/
def r336_product_equiv {L L' : ℕ} [NeZero L] [NeZero L'] [Fact (L ∣ L')] :
    ((Fin 4 → ZMod L) × (Fin 4 → ZMod (L' / L))) ≃ (Fin 4 → ZMod L') where
  toFun p := zmodE (L' := L') p.1 + fun k => ((L * (p.2 k).val : ℕ) : ZMod L')
  invFun y' := (zmodProj (L := L) (L' := L') y', fun k => (((y' k).val / L : ℕ) : ZMod (L' / L)))
  left_inv := fun p => Prod.ext (r336_phi_proj p.1 p.2) (funext fun k => by
    have : NeZero (L' / L) := ⟨Nat.ne_of_gt (r336_quot_pos (Fact.out : L ∣ L'))⟩
    dsimp only
    rw [r336_phi_quot p.1 p.2 k, ZMod.natCast_zmod_val])
  right_inv := fun y' => funext fun k => r336_phi_roundtrip y' k

/-! ### 3. The volume decomposition and the fiber sum -/

/-- THE VOLUME DECOMPOSITION: the big volume is the small volume times
the quotient volume — through the bijection, four coordinates deep. -/
theorem r336_volume_decomposition {L L' : ℕ} [NeZero L] [NeZero L'] [Fact (L ∣ L')] :
    L' ^ 4 = L ^ 4 * (L' / L) ^ 4 := by
  have : NeZero (L' / L) := ⟨Nat.ne_of_gt (r336_quot_pos (Fact.out : L ∣ L'))⟩
  rw [← r335_torus_card (M := L'),
    Fintype.card_congr (r336_product_equiv (L := L) (L' := L')).symm,
    Fintype.card_prod, r335_torus_card (M := L), r335_torus_card (M := L' / L)]

/-- THE FIBER SUM (THE WORKHORSE): summing any function pulled back
through the reduction over the WHOLE big torus counts every small
point exactly its fiber's worth — `(L'/L)^4` times each. -/
theorem r336_fiber_sum {L L' : ℕ} [NeZero L] [NeZero L'] [Fact (L ∣ L')]
    {M : Type} [AddCommMonoid M] (F : (Fin 4 → ZMod L) → M) :
    ∑ x' : Fin 4 → ZMod L', F (zmodProj (L := L) (L' := L') x')
      = ((L' / L) ^ 4 : ℕ) • ∑ x : Fin 4 → ZMod L, F x := by
  have : NeZero (L' / L) := ⟨Nat.ne_of_gt (r336_quot_pos (Fact.out : L ∣ L'))⟩
  rw [← Fintype.sum_equiv (r336_product_equiv (L := L) (L' := L'))
      (fun p => F p.1)
      (fun x' => F (zmodProj (L := L) (L' := L') x'))
      (fun p => (congrArg F (r336_phi_proj p.1 p.2)).symm),
    Fintype.sum_prod_type]
  dsimp only
  simp_rw [Finset.sum_const, Finset.card_univ, r335_torus_card (M := L' / L)]
  rw [← Finset.smul_sum]

/-! ### 4. THE NAMED CARD: the uniform family is consistent -/

/-- THE UNIFORM PUSHFORWARD (THE NAMED CARD): the uniform measure's
integral of any observable at the big volume EQUALS its integral at
the small volume. -/
theorem r336_pushforward {L L' : ℕ} [NeZero L] [NeZero L'] [Fact (L ∣ L')]
    (F : (Fin 4 → ZMod L) → ℝ) :
    (∑ x' : Fin 4 → ZMod L', F (zmodProj (L := L) (L' := L') x')) / (L' : ℝ) ^ 4
      = (∑ x : Fin 4 → ZMod L, F x) / (L : ℝ) ^ 4 := by
  have hv : (L' : ℝ) ^ 4 = ((L' / L : ℕ) : ℝ) ^ 4 * (L : ℝ) ^ 4 := by
    have hnat : L' ^ 4 = L ^ 4 * (L' / L) ^ 4 := r336_volume_decomposition (L := L) (L' := L')
    have hreal : ((L' ^ 4 : ℕ) : ℝ) = ((L ^ 4 * (L' / L) ^ 4 : ℕ) : ℝ) := congrArg Nat.cast hnat
    push_cast at hreal
    linarith
  have hL' : (L' : ℝ) ^ 4 ≠ 0 := pow_ne_zero 4 (Nat.cast_ne_zero.mpr (NeZero.ne L'))
  have hL : (L : ℝ) ^ 4 ≠ 0 := pow_ne_zero 4 (Nat.cast_ne_zero.mpr (NeZero.ne L))
  rw [r336_fiber_sum, nsmul_eq_mul, Nat.cast_pow, div_eq_div_iff hL' hL, hv]
  ring

/-! ### 5. The tower (the consistency holds at every height) -/

/-- THE COMPOSITE REDUCTION IS THE DIRECT REDUCTION: a reduction of a
reduction is the reduction. -/
theorem r336_tower_proj {L L' L'' : ℕ} [NeZero L] [NeZero L'] [NeZero L'']
    [Fact (L ∣ L')] [Fact (L' ∣ L'')] (h : L ∣ L'') (y'' : Fin 4 → ZMod L'') :
    (zmodCylinderTower (L := L) (L' := L') (L'' := L'')).proj y''
      = @zmodProj L L'' _ _ (Fact.mk h) y'' := by
  funext k
  change (ZMod.cast (ZMod.cast (y'' k) : ZMod L') : ZMod L) = (ZMod.cast (y'' k) : ZMod L)
  have h1 : (ZMod.cast (y'' k) : ZMod L') = ((y'' k).val : ZMod L') := by
    have ha : (ZMod.castHom (Fact.out : L' ∣ L'') (ZMod L')) ((y'' k).val : ZMod L'')
        = ((y'' k).val : ZMod L') := map_natCast _ _
    rw [ZMod.natCast_zmod_val, ZMod.castHom_apply] at ha
    exact ha
  have h2 : (ZMod.cast ((y'' k).val : ZMod L') : ZMod L) = ((y'' k).val : ZMod L) := by
    have hb : (ZMod.castHom (Fact.out : L ∣ L') (ZMod L)) ((y'' k).val : ZMod L')
        = ((y'' k).val : ZMod L) := map_natCast _ _
    rw [ZMod.castHom_apply] at hb
    exact hb
  have h3 : (ZMod.cast (y'' k) : ZMod L) = ((y'' k).val : ZMod L) := by
    have hc : (ZMod.castHom h (ZMod L)) ((y'' k).val : ZMod L'')
        = ((y'' k).val : ZMod L) := map_natCast _ _
    rw [ZMod.natCast_zmod_val, ZMod.castHom_apply] at hc
    exact hc
  rw [h1, h2, h3]

/-- THE TOWER PUSHFORWARD: the consistency holds at every height of
the tower. -/
theorem r336_tower_pushforward {L L' L'' : ℕ} [NeZero L] [NeZero L'] [NeZero L'']
    [Fact (L ∣ L')] [Fact (L' ∣ L'')] (h : L ∣ L'')
    (F : (Fin 4 → ZMod L) → ℝ) :
    (∑ x'' : Fin 4 → ZMod L'',
        F ((zmodCylinderTower (L := L) (L' := L') (L'' := L'')).proj x'')) / (L'' : ℝ) ^ 4
      = (∑ x : Fin 4 → ZMod L, F x) / (L : ℝ) ^ 4 := by
  simp_rw [r336_tower_proj h]
  exact @r336_pushforward L L'' _ _ (Fact.mk h) F

end CylinderPushforward
end
