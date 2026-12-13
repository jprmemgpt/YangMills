/-
  R338 — THE CONSISTENT STATE FAMILY AND THE INFINITE-VOLUME FUNCTIONAL
  (THE SEVENTH INFINITE-VOLUME STONE).

  The card R337 named at its close: the state axioms are the ARITHMETIC
  substrate, and the stone ahead is the family that carries them. Gemini's
  relay named the work: "Ready for R338 (targeting 153/153 on baseline
  3b5effc): please author the next stone of the infinite-volume limit on
  top of CylinderState!" This is that stone, in its most irreducible form:
  THE CONSISTENT STATE FAMILY and its INFINITE-VOLUME FUNCTIONAL — the
  Kolmogorov extension theorem in its functional half, before any measure
  theory is spent.

  THE IRREDUCIBLE CUT: R337 sealed the state axioms for ONE volume's state.
  The infinite-volume limit does not consume a state — it consumes a FAMILY
  of states, one per volume, agreeing under every cylinder projection; and
  what it needs of that family is exactly one theorem: that an observable
  which can be read at two volumes has ONE value. One structure carrying
  the state law at every volume plus the consistency law, one heart
  theorem, the algebra and order the heart hands down, and the closer:
  the uniform family of R337 as the first inhabitant, its ten axioms
  becoming the family's fields verbatim.

  1. THE FAMILY (`r338_StateFamily`, structure): ω at every volume, the
     state axioms R337 sealed (linearity through neg, constants, one,
     positivity, monotonicity) as FIELDS — the laws any state family must
     share to be a family of probability weights — plus the CONSISTENCY
     law: the state above, pushed through the cylinder projection, IS the
     state below (R337's named card, lifted from a theorem to a field).

  2. THE KOLMOGOROV HEART (`r338_wellDefined`): two observables that AGREE
     at a common refinement have ONE value — the limit functional is
     well-defined on the union of all cylinder observables. This is the
     theorem the whole stone stands on: three lines, the consistency law
     applied twice, and the agreement identifying the middle volume.

  3. THE CROSS-LEVEL ALGEBRA (`r338_limit_add`, `r338_limit_const`): sums
     lift to any common refinement and the volumes' states add — the
     direct-limit vector space structure of cylinder functions, stated as
     one equality; and constants are coherent across volumes (each volume
     reads the same constant, so the constant observable is one observable).

  4. THE ORDER LIFTED (`r338_limit_nonneg_lift`, `r338_limit_mono_lift`,
     `r338_limit_abs`): positivity and order verified at a REFINEMENT push
     down to the coarser volume — the level where tightness will climb —
     and the abs bound is DERIVED through the family's own fields (mono
     plus neg, the R337 proof shape replayed at the family level), not
     assumed: nothing is put in the structure that the structure can prove.

  5. THE TWO-STEP TOWER (`r338_cons_twoStep`): consistency composes — the
     state three volumes apart equals the state below, from the one-step
     law alone, the projective bookkeeping every compound refinement path
     reindexes along.

  6. THE FIRST INHABITANT (`r338_uniformFamily`, `r338_uniform_wellDefined`,
     `r338_uniform_limit_add`): R337's cylinder state at every volume IS a
     consistent state family — the ten sealed axioms become the nine fields
     verbatim, one line each — and therefore THE UNIFORM FAMILY'S
     INFINITE-VOLUME FUNCTIONAL IS WELL-DEFINED: the first existence
     statement of the infinite-volume limit, a one-line application of the
     heart through the instance.

  THE HONEST BORDER (the design's corpses, named):
  - THE FAMILY IS A HYPOTHESIS OBJECT. The interacting state family (Gibbs
    weights through the kernel R329/R332 carry) is NOT claimed and NOT
    constructed; that stone stands ahead, and its obligation is now sharp:
    show the Gibbs weights inhabit `r338_StateFamily` and every theorem
    here applies to them unchanged.
  - THE COMMON REFINEMENT IS A HYPOTHESIS, NOT A CONSTRUCTION. The heart
    carries M'' with both divisibilities as hypotheses; no lcm is built.
    The honest cost, paid in the preflight: at COPRIME volumes the agreeing
    pairs are only the constants (CRT — every pair (z, w) has a common
    lift, so agreement forces one value); at general forks the agreeing
    pairs factor through gcd(M, M'). The relation is what it is.
  - THE LIMIT IS PRESENTED BY REPRESENTATIVES. No quotient, no Setoid, no
    measure: the union of cylinder observables is not constructed as a
    type; the heart IS the compatibility the quotient would need, and the
    OS reconstruction stands ahead to spend it.
  - NO TOPOLOGY, NO TIGHTNESS: nothing here claims compactness of the
    family in any measure topology. The order laws are the arithmetic the
    tightness stone will climb.
  - THE NAME BETS (pre-registered for the Monty run card, each a one-site
    patch): the structure-instance lambdas binding instance-implicit fields
    with `_` (fallback: explicit `fun L [inst : NeZero L] F => ...` binder
    syntax); the defeq closing of the uniform theorems through the def's
    projection (fallback: an `r338_uniformFamily_omega : ... := rfl` helper
    or `unfold r338_uniformFamily`); `funext` + `rw` chains and
    `rw [abs_le]; constructor` (the R337-green shapes, same baseline);
    every field applied at a lambda is carried through a `have` with a
    beta-reduced type FIRST (the rw-beta-redex trap designed out of the
    proofs, not patched after). Nothing here re-proves a sealed stone; the
    uniform family's fields are R337's theorems verbatim.

  Baseline: 3b5effc (R337 CylinderState green, 152/152, 0 warnings, 11/11
  notary clean). Target 153/153. Authoring hygiene carried from
  R333–R337's Monty rulings: [NeZero] wherever Fintype on `Fin 4 → ZMod M`
  must synthesize, `Fact (M ∣ M')` as instance arguments where divisibility
  is consumed, no `if_pos`/`if_neg` (no `ite` at all in this card), and no
  `|·|` on ℂ anywhere (every statement is ℝ-valued).
-/

import YangMills.DualBook.CylinderState

noncomputable section
open scoped Classical
namespace CylinderFamily
open NonabelianWilson TimeReflection WilsonChannel OSAssembly MixedPlane VolumeUniform
open CylinderConsistency CylinderZMod CylinderFraction CylinderPushforward CylinderState

/-! ### 1. The family (the object the infinite-volume limit consumes) -/

/-- THE CONSISTENT STATE FAMILY: a state at every volume, carrying the
state law R337 sealed (linearity through negation, constants, one,
positivity, monotonicity) as FIELDS — plus the CONSISTENCY law: the state
above, pushed through the cylinder projection, IS the state below. This is
the object the infinite-volume limit consumes; the interacting Gibbs
family's obligation is to inhabit it. -/
structure r338_StateFamily where
  /-- The state at every volume: a functional on the volume's observables. -/
  ω : (L : ℕ) → [NeZero L] → ((Fin 4 → ZMod L) → ℝ) → ℝ
  /-- ADDITIVITY at every volume (the first state axiom, a field). -/
  add : ∀ {L : ℕ} [NeZero L] (F G : (Fin 4 → ZMod L) → ℝ),
      ω L (fun x => F x + G x) = ω L F + ω L G
  /-- SCALING at every volume (the second half of linearity, a field). -/
  smul : ∀ {L : ℕ} [NeZero L] (c : ℝ) (F : (Fin 4 → ZMod L) → ℝ),
      ω L (fun x => c * F x) = c * ω L F
  /-- NEGATION at every volume (linearity at minus one, a field). -/
  neg : ∀ {L : ℕ} [NeZero L] (F : (Fin 4 → ZMod L) → ℝ),
      ω L (fun x => -F x) = -ω L F
  /-- CONSTANTS at every volume (a volume averages an unchanging thing to
  itself, a field). -/
  const : ∀ {L : ℕ} [NeZero L] (c : ℝ),
      ω L (fun _ : Fin 4 → ZMod L => c) = c
  /-- ONE at every volume: the family is a family of probability weights
  (the normalization axiom, a field). -/
  one : ∀ {L : ℕ} [NeZero L],
      ω L (fun _ : Fin 4 → ZMod L => 1) = 1
  /-- POSITIVITY at every volume (the positivity axiom, a field). -/
  nonneg : ∀ {L : ℕ} [NeZero L] (F : (Fin 4 → ZMod L) → ℝ), (∀ x, 0 ≤ F x) →
      0 ≤ ω L F
  /-- MONOTONICITY at every volume (the order shadow of positivity, a
  field). -/
  mono : ∀ {L : ℕ} [NeZero L] (F G : (Fin 4 → ZMod L) → ℝ), (∀ x, F x ≤ G x) →
      ω L F ≤ ω L G
  /-- THE CONSISTENCY LAW: the state above, pushed through the cylinder
  projection, IS the state below — R337's named card lifted from a theorem
  of the uniform family to a FIELD of every family. -/
  cons : ∀ {M M' : ℕ} [NeZero M] [NeZero M'] [Fact (M ∣ M')]
      (F : (Fin 4 → ZMod M) → ℝ),
      ω M' (fun x' => F (zmodProj x')) = ω M F

/-! ### 2. The Kolmogorov heart (the limit functional is well-defined) -/

/-- THE KOLMOGOROV HEART: two observables that AGREE at a common refinement
have ONE value. The consistency law is applied once per side, and the
agreement identifies the middle volume — the limit functional on the union
of all cylinder observables is WELL-DEFINED, the functional half of the
Kolmogorov extension theorem, before any measure theory is spent. THE
COMMON REFINEMENT IS A HYPOTHESIS: no lcm is constructed, and the
preflight's honest tooth stands — at coprime volumes the agreeing pairs
are only the constants (CRT). -/
theorem r338_wellDefined (fam : r338_StateFamily)
    (M M' M'' : ℕ) [NeZero M] [NeZero M'] [NeZero M'']
    [Fact (M ∣ M'')] [Fact (M' ∣ M'')]
    (F : (Fin 4 → ZMod M) → ℝ) (F' : (Fin 4 → ZMod M') → ℝ)
    (hagree : ∀ x'' : Fin 4 → ZMod M'', F (zmodProj x'') = F' (zmodProj x'')) :
    fam.ω M F = fam.ω M' F' := by
  have h1 : fam.ω M'' (fun x'' => F (zmodProj x'')) = fam.ω M F := fam.cons F
  have h2 : fam.ω M'' (fun x'' => F' (zmodProj x'')) = fam.ω M' F' := fam.cons F'
  have h3 : (fun x'' => F (zmodProj x'')) = (fun x'' => F' (zmodProj x'')) :=
    funext hagree
  rw [← h2, ← h1, h3]

/-! ### 3. The cross-level algebra (the direct limit of the observables) -/

/-- THE CROSS-LEVEL ADD: sums lift to any common refinement and the
volumes' states ADD — an observable read at M and an observable read at M'
have a sum read at M'', and the family's value on it is the sum of the
values. This is the vector-space structure of the union of cylinder
observables, stated as one equality: the limit functional is LINEAR on the
direct limit. -/
theorem r338_limit_add (fam : r338_StateFamily)
    (M M' M'' : ℕ) [NeZero M] [NeZero M'] [NeZero M'']
    [Fact (M ∣ M'')] [Fact (M' ∣ M'')]
    (F : (Fin 4 → ZMod M) → ℝ) (G : (Fin 4 → ZMod M') → ℝ) :
    fam.ω M'' (fun x'' => F (zmodProj x'') + G (zmodProj x''))
      = fam.ω M F + fam.ω M' G := by
  have h1 : fam.ω M'' (fun x'' => F (zmodProj x'')) = fam.ω M F := fam.cons F
  have h2 : fam.ω M'' (fun x'' => G (zmodProj x'')) = fam.ω M' G := fam.cons G
  have h3 : fam.ω M'' (fun x'' => F (zmodProj x'') + G (zmodProj x''))
      = fam.ω M'' (fun x'' => F (zmodProj x''))
        + fam.ω M'' (fun x'' => G (zmodProj x'')) :=
    fam.add (fun x'' => F (zmodProj x'')) (fun x'' => G (zmodProj x''))
  rw [h3, h1, h2]

/-- THE CONSTANT COHERENCE: a constant observable is ONE observable —
every volume reads the same constant, so the constant's value does not
depend on the volume it is presented at. The limit functional's value on
constants is the constant: the family is coherently normalized. -/
theorem r338_limit_const (fam : r338_StateFamily) (c : ℝ) (M M' : ℕ)
    [NeZero M] [NeZero M'] :
    fam.ω M (fun _ : Fin 4 → ZMod M => c) = fam.ω M' (fun _ : Fin 4 → ZMod M' => c) := by
  have h1 : fam.ω M (fun _ : Fin 4 → ZMod M => c) = c := fam.const c
  have h2 : fam.ω M' (fun _ : Fin 4 → ZMod M' => c) = c := fam.const c
  rw [h1, h2]

/-! ### 4. The order lifted (the arithmetic tightness will climb) -/

/-- THE POSITIVITY LIFT: an observable nonnegative at a REFINEMENT has
nonnegative value at the coarser volume — the hypothesis can be checked
where it is easiest (any refinement), the conclusion holds where the
observable lives. The refinement hypothesis is honest, not vacuous: the
projection is surjective, so it says exactly that the observable is
nonnegative — but it says it at the level the future Gibbs stone will
have it. -/
theorem r338_limit_nonneg_lift (fam : r338_StateFamily)
    (M M'' : ℕ) [NeZero M] [NeZero M''] [Fact (M ∣ M'')]
    (F : (Fin 4 → ZMod M) → ℝ)
    (h : ∀ x'' : Fin 4 → ZMod M'', 0 ≤ F (zmodProj x'')) :
    0 ≤ fam.ω M F := by
  have h1 : 0 ≤ fam.ω M'' (fun x'' => F (zmodProj x'')) :=
    fam.nonneg (fun x'' => F (zmodProj x'')) h
  have hc : fam.ω M'' (fun x'' => F (zmodProj x'')) = fam.ω M F := fam.cons F
  rw [hc] at h1
  exact h1

/-- THE MONOTONICITY LIFT: a pointwise order at a refinement survives to
the coarser volume's states — the order shadow of positivity, verified
where the order is easiest to see. -/
theorem r338_limit_mono_lift (fam : r338_StateFamily)
    (M M'' : ℕ) [NeZero M] [NeZero M''] [Fact (M ∣ M'')]
    (F G : (Fin 4 → ZMod M) → ℝ)
    (h : ∀ x'' : Fin 4 → ZMod M'', F (zmodProj x'') ≤ G (zmodProj x'')) :
    fam.ω M F ≤ fam.ω M G := by
  have h1 : fam.ω M'' (fun x'' => F (zmodProj x''))
      ≤ fam.ω M'' (fun x'' => G (zmodProj x'')) :=
    fam.mono (fun x'' => F (zmodProj x'')) (fun x'' => G (zmodProj x'')) h
  have hcF : fam.ω M'' (fun x'' => F (zmodProj x'')) = fam.ω M F := fam.cons F
  have hcG : fam.ω M'' (fun x'' => G (zmodProj x'')) = fam.ω M G := fam.cons G
  rw [hcF, hcG] at h1
  exact h1

/-- THE ABS BOUND AT THE FAMILY LEVEL: |ω(F)| ≤ ω(|F|) — the triangle
inequality every future norm argument leans on. DERIVED through the
family's own fields (mono plus neg, the R337 proof shape replayed), not
assumed: nothing is put in the structure that the structure can prove. -/
theorem r338_limit_abs (fam : r338_StateFamily) (M : ℕ) [NeZero M]
    (F : (Fin 4 → ZMod M) → ℝ) :
    |fam.ω M F| ≤ fam.ω M (fun x => |F x|) := by
  rw [abs_le]
  constructor
  · have h1 : fam.ω M (fun x => -|F x|) ≤ fam.ω M F :=
      fam.mono (fun x => -|F x|) F (fun x => neg_abs_le (F x))
    have hneg : fam.ω M (fun x => -|F x|) = -fam.ω M (fun x => |F x|) :=
      fam.neg (fun x => |F x|)
    rw [hneg] at h1
    exact h1
  · exact fam.mono F (fun x => |F x|) (fun x => le_abs_self (F x))

/-! ### 5. The two-step tower (consistency composes) -/

/-- THE TWO-STEP TOWER: the state three volumes apart equals the state
below — the one-step consistency law applied twice, the projective
bookkeeping every compound refinement path reindexes along (the R337 tower
card, now a THEOREM of every family rather than a fact of one). -/
theorem r338_cons_twoStep (fam : r338_StateFamily)
    (M M' M'' : ℕ) [NeZero M] [NeZero M'] [NeZero M'']
    [Fact (M ∣ M')] [Fact (M' ∣ M'')]
    (F : (Fin 4 → ZMod M) → ℝ) :
    fam.ω M'' (fun x'' => F (zmodProj (zmodProj (L := M') (L' := M'') x''))) = fam.ω M F := by
  have h1 : fam.ω M'' (fun x'' => F (zmodProj (zmodProj (L := M') (L' := M'') x'')))
      = fam.ω M' (fun x' => F (zmodProj x')) :=
    fam.cons (fun x' => F (zmodProj x'))
  have h2 : fam.ω M' (fun x' => F (zmodProj x')) = fam.ω M F := fam.cons F
  rw [h1, h2]

/-! ### 6. The first inhabitant (the uniform family of R337) -/

/-- THE UNIFORM FAMILY: R337's cylinder state at every volume — the sealed
stone's ten axioms BECOME the family's nine fields, verbatim, one line
each. The structure is a hypothesis object no longer: it has an
inhabitant, and every theorem above now speaks about the uniform state
family's infinite-volume functional. -/
def r338_uniformFamily : r338_StateFamily where
  ω := fun L _ F => r337_cylState (L := L) F
  add := fun F G => r337_state_add F G
  smul := fun c F => r337_state_smul c F
  neg := fun F => r337_state_neg F
  const := fun c => r337_state_const c
  one := r337_state_one
  nonneg := fun F h => r337_state_nonneg F h
  mono := fun F G h => r337_state_mono F G h
  cons := fun F => r337_state_pushforward F

/-- THE UNIFORM FAMILY'S INFINITE-VOLUME FUNCTIONAL IS WELL-DEFINED: the
Kolmogorov heart instantiated on R337's family — the first existence
statement of the infinite-volume limit, a one-line application. -/
theorem r338_uniform_wellDefined
    (M M' M'' : ℕ) [NeZero M] [NeZero M'] [NeZero M'']
    [Fact (M ∣ M'')] [Fact (M' ∣ M'')]
    (F : (Fin 4 → ZMod M) → ℝ) (F' : (Fin 4 → ZMod M') → ℝ)
    (hagree : ∀ x'' : Fin 4 → ZMod M'', F (zmodProj x'') = F' (zmodProj x'')) :
    r337_cylState (L := M) F = r337_cylState (L := M') F' :=
  r338_wellDefined r338_uniformFamily M M' M'' F F' hagree

/-- THE UNIFORM FAMILY'S CROSS-LEVEL ADD: the direct-limit linearity
instantiated on R337's family — observables at different volumes add
through any common refinement, the volumes' states adding on the right. -/
theorem r338_uniform_limit_add
    (M M' M'' : ℕ) [NeZero M] [NeZero M'] [NeZero M'']
    [Fact (M ∣ M'')] [Fact (M' ∣ M'')]
    (F : (Fin 4 → ZMod M) → ℝ) (G : (Fin 4 → ZMod M') → ℝ) :
    r337_cylState (L := M'') (fun x'' => F (zmodProj x'') + G (zmodProj x''))
      = r337_cylState (L := M) F + r337_cylState (L := M') G :=
  r338_limit_add r338_uniformFamily M M' M'' F G

end CylinderFamily
end
