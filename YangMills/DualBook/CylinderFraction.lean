/-
  R335 — THE FIBER AND THE FRACTION (THE FOURTH INFINITE-VOLUME STONE).

  The card R334 named at its close: "It does NOT claim the infinite-volume
  limit itself: no fiber counting, no tightness, no OS reconstruction."
  Gemini's relay named the work: "please author the next stone of the
  infinite-volume limit on top of zmodCylinderTower." This is that card,
  in its most irreducible form: THE FIBER AND THE FRACTION — the counting
  half of the cylinder story, the seed of tightness.

  THE IRREDUCIBLE CUT: R334 poured the metal (the concrete cylinder, the
  tower). The infinite-volume limit now needs to know HOW MUCH of the big
  torus the small one occupies, HOW the big torus partitions into fibers
  of the retraction, and WHETHER the occupation fraction compounds along
  the tower. All three are counting facts, and every one of them reduces
  to the retraction R334 already proved:

  1. THE GUARD, MADE COORDINATEWISE (`r335_image_iff`). Every R333/R334
     theorem carries the guard `e (proj y') = y'` inside an `if`. The
     guard is not mysterious: it holds exactly when every coordinate's
     representative already lives in the small torus (`(y' k).val < L`).
     The physical content: the image of the section is the "small" part
     of the big torus, and the guard recognizes it coordinate by
     coordinate, decidable, with no wrapping anywhere.

  2. THE INTERFACE JEWEL (`r335_guard_equiv`). For ANY cylinder —
     concrete, composite, or abstract — the guarded set
     `{y' // e (proj y') = y'}` is a COPY of the small torus: the
     retraction itself is the bijection (its inverse is the section,
     split by the retraction). No ZMod fact enters: the guard-set is
     the image, and the image is the retract. This is the theorem the
     whole stone rests on, and it is six lines of interface algebra.

  3. THE FRACTION (`r335_image_fraction`, THE NAMED CARD). The counting
     measure of the image inside the big torus is EXACTLY the fourth
     power of the volume ratio: `#image / #big = (L / L')^4`. When the
     outer volume strictly grows, the fraction is strictly below one
     (`r335_fraction_lt`): the small torus occupies a vanishing fraction
     of the volumes it lives inside — the concentration statement the
     infinite-volume limit will climb.

  4. THE FIBER (`r335_fiber_equiv`, `r335_fiber_card`). The fibers of
     the retraction are all alike: translate any fiber by the section
     and it becomes the kernel (`r335_fiber_equiv`), the kernel is the
     coordinatewise multiples of `L` (`r335_ker_iff`), and the
     coordinatewise multiples are exactly `ZMod (L'/L)`
     (`r335_ker_equiv`). Every fiber therefore has exactly
     `(L'/L)^4` points (`r335_fiber_card`): the big torus is
     `L^4` copies of the small one, each fiber carrying the quotient
     volume — the partition the infinite-volume limit reindexes along.

  5. THE TOWER (`r335_tower_section`, `r335_tower_image_card`,
     `r335_fraction_multiplicative`). The composite section is the
     direct section again — a representative of a representative never
     wraps, because the first representative already sits below `L`,
     hence below `L''`. The tower's guard-set therefore still has
     `L^4` points no matter how high the tower climbs, and the fraction
     compounds multiplicatively: `(L/L'')^4 = (L/L')^4 · (L'/L'')^4`.
     THE CONCENTRATION IS TOWER-STABLE: climbing adds volume to the
     ambient torus and never adds a single point to the image.

  THE HONEST BORDER (the design's corpses, named):
  - THIS IS THE COUNTING SEED ONLY. It does NOT claim tightness of a
    state family, no OS reconstruction, no Balaban RG, no continuum
    limit: the fraction law is the combinatorial substrate those
    stones will stand on.
  - THE FRACTION IS A COUNTING MEASURE. The transfer to probability
    measures (lifts of states, uniform measure weights) rides the
    already-green budget law R333 carries; this card counts points.
  - THE DIVISIBILITY REMAINS NECESSARY: every theorem consumes
    `Fact (L ∣ L')`; the non-divisible tooth of R334's preflight
    stands unweakened.
  - `ZMod (L'/L)` NEEDS `L' / L ≠ 0`: paid by `Nat.div_pos` from
    `L ≤ L'` (itself from the divisibility) — the quotient volume is
    always a genuine positive volume.

  Baseline: 2932d3a (R334 CylinderZMod green, 149/149, 0 warnings,
  16/16 notary clean). Target 150/150.
-/

import YangMills.DualBook.CylinderZMod

noncomputable section
open scoped Classical
namespace CylinderFraction
open NonabelianWilson TimeReflection WilsonChannel OSAssembly MixedPlane VolumeUniform
open CylinderConsistency CylinderZMod

/-! ### 1. The guard, made coordinatewise (the image is the small part) -/

/-- THE CAST-VAL CORE: reducing a representative and reading its value
gives reduction modulo `L`. -/
private theorem r335_cast_nat_val {L L' : ℕ} [NeZero L] [NeZero L'] [Fact (L ∣ L')] (n : ℕ) :
    (ZMod.cast ((n : ℕ) : ZMod L') : ZMod L).val = n % L := by
  have h : (ZMod.castHom (Fact.out : L ∣ L') (ZMod L)) (n : ZMod L') = (n : ZMod L) :=
    map_natCast _ n
  rw [ZMod.castHom_apply] at h
  rw [h, ZMod.val_natCast]

/-- THE COORDINATE GUARD: the embedded read of a reduced coordinate is
the coordinate itself exactly when the coordinate never wrapped — its
representative already lives in `[0, L)`. -/
private theorem r335_coord_image_iff {L L' : ℕ} [NeZero L] [NeZero L'] [Fact (L ∣ L')]
    (b : ZMod L') :
    (((ZMod.cast b : ZMod L).val : ℕ) : ZMod L') = b ↔ b.val < L := by
  have hLL' : L ≤ L' := Nat.le_of_dvd (Nat.pos_of_neZero L') (Fact.out : L ∣ L')
  have hcv : (ZMod.cast b : ZMod L).val = b.val % L := by
    calc (ZMod.cast b : ZMod L).val
        = (ZMod.cast ((b.val : ℕ) : ZMod L') : ZMod L).val := by rw [ZMod.natCast_zmod_val]
      _ = b.val % L := r335_cast_nat_val (L := L) (L' := L') b.val
  rw [hcv]
  constructor
  · intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt b.val (Nat.pos_of_neZero L)) hLL')] at hv
    rw [← hv]
    exact Nat.mod_lt b.val (Nat.pos_of_neZero L)
  · intro h
    rw [Nat.mod_eq_of_lt h, ZMod.natCast_zmod_val]

/-- THE GUARD, MADE COORDINATEWISE (PUBLIC): the R333 guard
`zmodE (zmodProj y) = y` holds exactly when every coordinate's
representative is already small. -/
theorem r335_image_iff {L L' : ℕ} [NeZero L] [NeZero L'] [Fact (L ∣ L')] (y : Fin 4 → ZMod L') :
    zmodE (L' := L') (zmodProj (L := L) (L' := L') y) = y ↔ ∀ k, (y k).val < L := by
  rw [funext_iff]
  constructor
  · intro h k
    exact (r335_coord_image_iff (y k)).1 (h k)
  · intro h k
    exact (r335_coord_image_iff (y k)).2 (h k)

/-! ### 2. The interface jewel: the guard-set is a copy of the small torus -/

/-- THE INTERFACE JEWEL: for ANY cylinder — the concrete one, the
composite tower, or any abstract witness — the guarded set
`{y' // e (proj y') = y'}` is in bijection with the small torus. -/
def r335_guard_equiv {L L' : ℕ} (C : CylinderMap L L') :
    {y' : Fin 4 → ZMod L' // C.e (C.proj y') = y'} ≃ (Fin 4 → ZMod L) where
  toFun := fun y' => C.proj y'
  invFun := fun x => ⟨C.e x, by rw [C.retraction x]⟩
  left_inv := fun y' => Subtype.ext y'.2
  right_inv := fun x => C.retraction x

/-- THE TORUS CARD: the four-dimensional torus over `ZMod M` has `M^4`
points. -/
theorem r335_torus_card {M : ℕ} [NeZero M] : Fintype.card (Fin 4 → ZMod M) = M ^ 4 := by
  have hZ : Fintype.card (ZMod M) = M := ZMod.card M
  rw [Fintype.card_fun, hZ, Fintype.card_fin]

/-- THE IMAGE CARD: the cylinder's image carries exactly `L^4` points —
the small torus's whole population, embedded whole. -/
theorem r335_image_card {L L' : ℕ} [NeZero L] [NeZero L'] [Fact (L ∣ L')] :
    Fintype.card {y' : Fin 4 → ZMod L' // zmodE (L' := L') (zmodProj (L := L) (L' := L') y') = y'}
      = L ^ 4 := by
  exact (Fintype.card_congr (r335_guard_equiv (zmodCylinderMap (L := L) (L' := L')))).trans
    r335_torus_card

/-- THE FRACTION (THE NAMED CARD): the counting measure of the cylinder's
image inside the big torus is EXACTLY the fourth power of the volume
ratio. -/
theorem r335_image_fraction {L L' : ℕ} [NeZero L] [NeZero L'] [Fact (L ∣ L')] :
    ((Fintype.card {y' : Fin 4 → ZMod L' // zmodE (L' := L') (zmodProj (L := L) (L' := L') y') = y'} : ℝ)
        / (L' : ℝ) ^ 4)
      = ((L : ℝ) / (L' : ℝ)) ^ 4 := by
  rw [r335_image_card, Nat.cast_pow, ← div_pow]

/-- STRICT GROWTH IS STRICT CONCENTRATION: whenever the outer volume
strictly exceeds the inner one, the fraction is strictly below one. -/
theorem r335_fraction_lt {L L' : ℕ} [NeZero L] [NeZero L'] (h : L < L') :
    ((L : ℝ) / (L' : ℝ)) ^ 4 < 1 := by
  have hL' : (0 : ℝ) < (L' : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_neZero L')
  have hpos : (0 : ℝ) ≤ (L : ℝ) / (L' : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h1 : (L : ℝ) / (L' : ℝ) < 1 := by
    rw [div_lt_iff₀ hL', one_mul]
    exact_mod_cast h
  exact pow_lt_one₀ hpos h1 (by norm_num)

/-! ### 3. The fiber (translation invariance and the count) -/

/-- The retraction respects addition. -/
private theorem r335_proj_add {L L' : ℕ} [NeZero L] [NeZero L'] [Fact (L ∣ L')]
    (y z : Fin 4 → ZMod L') :
    zmodProj (L := L) (L' := L') (y + z)
      = zmodProj (L := L) (L' := L') y + zmodProj (L := L) (L' := L') z := by
  funext k
  have h : (ZMod.castHom (Fact.out : L ∣ L') (ZMod L)) (y k + z k)
      = (ZMod.castHom (Fact.out : L ∣ L') (ZMod L)) (y k)
        + (ZMod.castHom (Fact.out : L ∣ L') (ZMod L)) (z k) :=
    map_add _ (y k) (z k)
  simpa only [zmodProj, Pi.add_apply, ZMod.castHom_apply] using h

/-- The retraction respects subtraction. -/
private theorem r335_proj_sub {L L' : ℕ} [NeZero L] [NeZero L'] [Fact (L ∣ L')]
    (y z : Fin 4 → ZMod L') :
    zmodProj (L := L) (L' := L') (y - z)
      = zmodProj (L := L) (L' := L') y - zmodProj (L := L) (L' := L') z := by
  funext k
  have h : (ZMod.castHom (Fact.out : L ∣ L') (ZMod L)) (y k - z k)
      = (ZMod.castHom (Fact.out : L ∣ L') (ZMod L)) (y k)
        - (ZMod.castHom (Fact.out : L ∣ L') (ZMod L)) (z k) :=
    map_sub _ (y k) (z k)
  simpa only [zmodProj, Pi.sub_apply, ZMod.castHom_apply] using h

/-- THE KERNEL, CHARACTERIZED: a configuration reduces to zero exactly
when every coordinate's representative is a multiple of `L`. -/
theorem r335_ker_iff {L L' : ℕ} [NeZero L] [NeZero L'] [Fact (L ∣ L')] (d : Fin 4 → ZMod L') :
    zmodProj (L := L) (L' := L') d = 0 ↔ ∀ k, L ∣ (d k).val := by
  rw [funext_iff]
  constructor
  · intro h k
    have h0 : (ZMod.cast (d k) : ZMod L) = 0 := by
      simpa only [zmodProj, Pi.zero_apply] using h k
    have hv : (ZMod.cast (d k) : ZMod L).val = (d k).val % L := by
      calc (ZMod.cast (d k) : ZMod L).val
          = (ZMod.cast (((d k).val : ℕ) : ZMod L') : ZMod L).val := by rw [ZMod.natCast_zmod_val]
        _ = (d k).val % L := r335_cast_nat_val (L := L) (L' := L') (d k).val
    rw [← ZMod.val_eq_zero, hv, ← Nat.dvd_iff_mod_eq_zero] at h0
    exact h0
  · intro h k
    have hv : (ZMod.cast (d k) : ZMod L).val = (d k).val % L := by
      calc (ZMod.cast (d k) : ZMod L).val
          = (ZMod.cast (((d k).val : ℕ) : ZMod L') : ZMod L).val := by rw [ZMod.natCast_zmod_val]
        _ = (d k).val % L := r335_cast_nat_val (L := L) (L' := L') (d k).val
    have h0 : (ZMod.cast (d k) : ZMod L) = 0 := by
      rw [← ZMod.val_eq_zero, hv, ← Nat.dvd_iff_mod_eq_zero]
      exact h k
    simpa only [zmodProj, Pi.zero_apply] using h0

/-- THE FIBER TRANSLATION: every fiber of the retraction is a translate
of the kernel. -/
def r335_fiber_equiv {L L' : ℕ} [NeZero L] [NeZero L'] [Fact (L ∣ L')]
    (x : Fin 4 → ZMod L) :
    {y' : Fin 4 → ZMod L' // zmodProj (L := L) (L' := L') y' = x}
      ≃ {d : Fin 4 → ZMod L' // zmodProj (L := L) (L' := L') d = 0} where
  toFun := fun y' => ⟨y'.1 - zmodE (L' := L') x, by
    rw [r335_proj_sub, y'.2, r334_zmod_retraction, sub_self]⟩
  invFun := fun d => ⟨zmodE (L' := L') x + d.1, by
    rw [r335_proj_add, r334_zmod_retraction, d.2, add_zero]⟩
  left_inv := fun y' => Subtype.ext (by dsimp only; rw [add_comm, sub_add_cancel])
  right_inv := fun d => Subtype.ext (by dsimp only; rw [add_sub_cancel_left])

/-- THE QUOTIENT VOLUME IS A VOLUME: `L' / L ≥ 1` whenever `L ∣ L'` and
`L' > 0`. -/
private theorem r335_div_pos {L L' : ℕ} [NeZero L] [NeZero L'] (h : L ∣ L') : 0 < L' / L :=
  Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_neZero L') h) (Nat.pos_of_neZero L)

/-- THE KERNEL IS THE QUOTIENT TORUS: the coordinatewise multiples of
`L` inside `ZMod L'` are exactly `ZMod (L'/L)`. -/
def r335_ker_equiv {L L' : ℕ} [NeZero L] [NeZero L'] [Fact (L ∣ L')] :
    {d : Fin 4 → ZMod L' // zmodProj (L := L) (L' := L') d = 0}
      ≃ (Fin 4 → ZMod (L' / L)) where
  toFun := fun d k => ((d.1 k).val / L : ℕ)
  invFun := fun n =>
    ⟨fun k => ((L * (n k).val : ℕ) : ZMod L'), by
      have : NeZero (L' / L) := ⟨Nat.ne_of_gt (r335_div_pos (Fact.out : L ∣ L'))⟩
      rw [r335_ker_iff]
      intro k
      have hlt : L * (n k).val < L' := by
        calc L * (n k).val < L * (L' / L) :=
              Nat.mul_lt_mul_of_pos_left (ZMod.val_lt (n k)) (Nat.pos_of_neZero L)
          _ = L' := Nat.mul_div_cancel' (Fact.out : L ∣ L')
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      exact dvd_mul_right L (n k).val⟩
  left_inv := fun d => by
    have hdvd : ∀ k, L ∣ (d.1 k).val := (r335_ker_iff d.1).1 d.2
    have : NeZero (L' / L) := ⟨Nat.ne_of_gt (r335_div_pos (Fact.out : L ∣ L'))⟩
    apply Subtype.ext
    funext k
    have hqlt : (d.1 k).val / L < L' / L :=
      Nat.div_lt_div_of_lt_of_dvd (Fact.out : L ∣ L') (ZMod.val_lt (d.1 k))
    have hqval : (((d.1 k).val / L : ℕ) : ZMod (L' / L)).val = (d.1 k).val / L := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hqlt]
    dsimp only
    rw [hqval, Nat.mul_div_cancel' (hdvd k), ZMod.natCast_zmod_val]
  right_inv := fun n => by
    have : NeZero (L' / L) := ⟨Nat.ne_of_gt (r335_div_pos (Fact.out : L ∣ L'))⟩
    funext k
    have hlt : L * (n k).val < L' := by
      calc L * (n k).val < L * (L' / L) :=
            Nat.mul_lt_mul_of_pos_left (ZMod.val_lt (n k)) (Nat.pos_of_neZero L)
        _ = L' := Nat.mul_div_cancel' (Fact.out : L ∣ L')
    have hv : ((L * (n k).val : ℕ) : ZMod L').val = L * (n k).val := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    simp only [hv, Nat.mul_div_cancel_left (n k).val (Nat.pos_of_neZero L), ZMod.natCast_zmod_val]

/-- THE FIBER CARD: every fiber of the retraction carries exactly
`(L'/L)^4` points. -/
theorem r335_fiber_card {L L' : ℕ} [NeZero L] [NeZero L'] [Fact (L ∣ L')]
    (x : Fin 4 → ZMod L) :
    Fintype.card {y' : Fin 4 → ZMod L' // zmodProj (L := L) (L' := L') y' = x} = (L' / L) ^ 4 := by
  have : NeZero (L' / L) := ⟨Nat.ne_of_gt (r335_div_pos (Fact.out : L ∣ L'))⟩
  rw [Fintype.card_congr ((r335_fiber_equiv x).trans (r335_ker_equiv (L := L) (L' := L'))),
    r335_torus_card]

/-! ### 4. The tower (the concentration compounds) -/

/-- THE REPRESENTATIVE-OF-A-REPRESENTATIVE LAW: climbing two cylinders
gives the same section as the direct one. -/
theorem r335_tower_section {L L' L'' : ℕ} [NeZero L] [NeZero L'] [NeZero L'']
    [Fact (L ∣ L')] [Fact (L' ∣ L'')] (_h : L ∣ L'') (x : Fin 4 → ZMod L) :
    (zmodCylinderTower (L := L) (L' := L') (L'' := L'')).e x = zmodE (L' := L'') x := by
  have hLL' : L ≤ L' := Nat.le_of_dvd (Nat.pos_of_neZero L') (Fact.out : L ∣ L')
  funext k
  change ((((x k).val : ZMod L').val : ℕ) : ZMod L'') = ((x k).val : ZMod L'')
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (ZMod.val_lt (x k)) hLL')]

/-- THE TOWER CONCENTRATION LAW: the tower's guard-set still carries
exactly `L^4` points. -/
theorem r335_tower_image_card {L L' L'' : ℕ} [NeZero L] [NeZero L'] [NeZero L'']
    [Fact (L ∣ L')] [Fact (L' ∣ L'')] :
    Fintype.card {y'' : Fin 4 → ZMod L'' //
      (zmodCylinderTower (L := L) (L' := L') (L'' := L'')).e
        ((zmodCylinderTower (L := L) (L' := L') (L'' := L'')).proj y'') = y''}
      = L ^ 4 := by
  rw [Fintype.card_congr (r335_guard_equiv (zmodCylinderTower (L := L) (L' := L') (L'' := L''))),
    r335_torus_card]

/-- THE FRACTION COMPOUNDS ALONG THE TOWER: the direct fraction is the
product of the step fractions. -/
theorem r335_fraction_multiplicative {L L' L'' : ℕ} [NeZero L] [NeZero L'] [NeZero L'']
    (_h : L ∣ L'') (_h' : L' ∣ L'') :
    (((L : ℝ) / (L' : ℝ)) ^ 4) * (((L' : ℝ) / (L'' : ℝ)) ^ 4)
      = (((L : ℝ) / (L'' : ℝ)) ^ 4) := by
  have hL' : (L' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L')
  have hL'' : (L'' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L'')
  field_simp [hL', hL'']

end CylinderFraction
end
