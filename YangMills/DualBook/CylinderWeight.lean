/-
  R339 — THE WEIGHTED STATE AND THE CYLINDER-WEIGHT FAMILY
  (THE EIGHTH INFINITE-VOLUME STONE).

  The card R338 named at its close: the family is a hypothesis object, and
  the stone ahead carries the sharp obligation — show the interacting
  weights inhabit `r338_StateFamily` and every theorem there applies
  unchanged. Gemini's relay named the work: "Ready for R339 (targeting
  154/154 on baseline 4801809): please author the next stone of the
  infinite-volume limit on top of CylinderFamily!" This is that stone, in
  its most irreducible form: THE WEIGHTED STATE and the CYLINDER-WEIGHT
  FAMILY — the interacting half-step's arithmetic, its consistency
  mechanism, and the inhabitant that hands every R338 theorem to it.

  THE IRREDUCIBLE CUT: an interacting state is a weighted average. The
  whole interacting program needs exactly THREE things of the weighted
  states, and this card pays each exactly once:
  1. THE ARITHMETIC (§1): the weighted state ω_w(F) = Σ F·w / Σ w carries
     every state axiom R337 sealed — linearity, constants, one,
     positivity, monotonicity, and the derived abs bound — with each
     theorem carrying exactly the hypotheses it uses (linearity needs no
     positivity: it is pure algebra; normalization and order do).
  2. THE CONSISTENCY MECHANISM (§2): a weight that is itself a CYLINDER
     OBSERVABLE — read at the big volume through the projection — gives
     CONSISTENT states. The proof is R336's fiber-sum workhorse applied
     twice: numerator and denominator scale by the same quotient volume
     and cancel exactly. NO POSITIVITY NEEDED: the identity is pure
     fiber-sum algebra, true for every cylinder weight. This reduces the
     interacting obligation to a checkable WEIGHT-LEVEL condition.
  3. THE INHABITANT (§3, §4): a consistent cylinder-weight family's
     weighted states inhabit `r338_StateFamily` — all nine fields one line
     each, the seven axioms from §1, the consistency from §2 — so the
     Kolmogorov heart, the cross-level algebra, the order lifts, and the
     two-step tower all speak for the weighted family UNCHANGED. The
     Boltzmann lift (§4) carries any consistent cylinder ENERGY family to
     a cylinder-weight family: positivity is free, consistency is
     congruence. THE GIBBS OBLIGATION REDUCED: the stone ahead must show
     the plaquette energies are projectively consistent — the RG/Balaban
     bookkeeping — and nothing else; the state axioms, the normalization,
     and the consistency mechanism are paid here, once.
  The first inhabitant (§5) is the uniform weight: the one-weight family
  is a cylinder-weight family, and its states ARE R337's cylinder states
  — the sealed uniform stone contained in the interacting half-step at
  its base, one line of counting.

  THE HONEST BORDER (the design's corpses, named):
  - THE CYLINDER CONDITION IS A HYPOTHESIS, NOT A CONSTRUCTION. The true
    finite-range interaction on the L-torus — the plaquette energy whose
    link count GROWS with L — is NOT a cylinder observable, and its
    consistency is NOT claimed. The preflight's tooth demonstrates the
    failure numerically: a lifted weight agrees exactly, a link-counting
    weight does not. The RG/Balaban stone (the DLR shape, the
    renormalization that makes the energies projective) stands ahead.
  - THE BOLTZMANN LIFT DOES NOT BUILD THE GIBBS WEIGHTS. No specific
    interaction (plaquette, Wilson channel, the R329 kernel) is
    constructed here; the lift is the pure map exp ∘ (−β·), and the
    interacting stone's entire remaining work lives at the energy level.
  - NO TIGHTNESS, NO TOPOLOGY, NO MEASURE. The order laws and the abs
    bound are the arithmetic the tightness stone will climb; the OS
    reconstruction stands ahead to spend the R338 heart through this
    family.
  - THE HEART HOLDS AT ZERO PARTITIONS. With a zero weight the division
    convention (x/0 = 0) makes both sides vanish; the identity is true
    everywhere, and the theorem carries no positivity hypothesis. The
    axioms that genuinely need positivity carry it explicitly — nothing
    borrows a hypothesis it does not use.

  THE NAME BETS (pre-registered for the Monty run card, each a one-site
  patch):
  - R1 THE HEART'S FINAL CANCEL (`mul_div_mul₀ hc0`): the certified
    R336-style shape. Fallback: `rw [div_eq_div_iff hc0 hc0]; ring`.
  - R2 THE NSMUL UNFOLD (`nsmul_eq_mul`): R336-certified on the same
    baseline; fallback `Nat.smul_one`-chain or `simp` on the two smuls.
  - R3 THE POSITIVITY HELPER (`Finset.sum_pos'` + `Finset.univ_nonempty
    ⟨fun _ => 0⟩`): fallback `Finset.sum_pos' (fun x _ => hw x)` with the
    nonempty witness ascribed, or an explicit `Finset.sum_pos'`-free
    induction; the witness `fun _ => 0` needs the ascription
    `(⟨fun _ => 0⟩ : Nonempty (Fin 4 → ZMod L))`.
  - R4 THE PRIVATE CORE (`Nat.div_pos (Nat.le_of_dvd h
    (Nat.pos_of_neZero M')) (Nat.pos_of_neZero M)`): R336's private core
    restated verbatim, same baseline green.
  - R5 THE CAST NONZERO (`Nat.cast_ne_zero.mpr (pow_ne_zero 4
    (Nat.ne_of_gt hpos))`): fallback `by exact_mod_cast pow_ne_zero 4
    (Nat.ne_of_gt hpos)`.
  - R6 THE FAMILY DEF'S LAMBDAS (`fun L _ F => ...` shapes): the R338
    Gemini hygiene rulings carried — implicit lambdas introduce {L},
    [NeZero L] automatically; if the named-binder shape is refused, drop
    to `fun _ _ F => ...` with the volume inferred from F.
  - R7 THE BOLTZMANN WCONS (`congrArg (fun t => Real.exp (-β * t))
    (E.econs x')`): fallback `by rw [E.econs x']` (the instance-args
    unify in the goal context).
  - R8 THE ONE-WEIGHT REDUCTIONS (the `show` defeq from
    `r339_oneWeightFamily.w L` to `fun _ => 1`, and the `rfl` closes of
    the one-family's fields): fallback `simp only [r339_oneWeightFamily]`
    first, or `change`.
  - R9 THE HAVE-CARRIED SUM REWRITES: every `Finset.sum_congr` is
    carried through a `have` with a hand-stated type FIRST (the
    R338-certified have-carry pattern — the provide is a defeq check,
    the rewrite is syntactic against the stated shape). Fallback:
    `Finset.sum_congr rfl` with an explicit fun-equality lemma.
  - DESIGN NOTE (why no red is expected): no field is applied at a
    lambda anywhere; every sum rewrite is have-carried; no `ite`, no
    `if`, no `sorry` in code (the comment-stripped scan verifies);
    nothing re-proves a sealed stone — the fiber law, the torus card,
    the uniform state, and the family are all consumed by name.

  Baseline: 4801809 (R338 CylinderFamily green, 153/153, 0 warnings,
  11/11 notary clean). Target 154/154. Authoring hygiene carried from
  R333–R338's Monty rulings: [NeZero] wherever Fintype on `Fin 4 → ZMod M`
  must synthesize, `Fact (M ∣ M')` as instance arguments where
  divisibility is consumed, no `if_pos`/`if_neg` (no `ite` at all in this
  card), and no `|·|` on ℂ anywhere (every statement is ℝ-valued).
-/

import YangMills.DualBook.CylinderFamily

noncomputable section
open scoped Classical
namespace CylinderWeight
open NonabelianWilson TimeReflection WilsonChannel OSAssembly MixedPlane VolumeUniform
open CylinderConsistency CylinderZMod CylinderFraction CylinderPushforward CylinderState
open CylinderFamily

variable {L : ℕ} [NeZero L]

/-! ### 0. The private core (chains R336 already proved green) -/

/-- THE QUOTIENT VOLUME IS A VOLUME: `M' / M ≥ 1` whenever `M ∣ M'` —
R336's private core restated (three lines, the same certified name
chain). -/
private theorem r339_quot_pos {M M' : ℕ} [NeZero M] [NeZero M'] (h : M ∣ M') :
    0 < M' / M :=
  Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_neZero M') h) (Nat.pos_of_neZero M)

/-! ### 1. The weighted state (the interacting family's arithmetic half) -/

/-- THE POSITIVE PARTITION: strictly positive weights sum to a strictly
positive partition function — the normalization every state axiom below
divides by. -/
theorem r339_weight_pos (w : (Fin 4 → ZMod L) → ℝ) (hw : ∀ x, 0 < w x) :
    0 < ∑ x : Fin 4 → ZMod L, w x :=
  Finset.sum_pos (fun x _ => hw x) Finset.univ_nonempty

/-- THE WEIGHTED STATE: the interacting family's volume expectation — the
observable averaged against the weight, normalized by the partition
function. The one-weight recovers R337's cylinder state; every other
positive weight is the interacting half-step's density. -/
def r339_weightState (w : (Fin 4 → ZMod L) → ℝ) (F : (Fin 4 → ZMod L) → ℝ) : ℝ :=
  (∑ x : Fin 4 → ZMod L, F x * w x) / (∑ x : Fin 4 → ZMod L, w x)

/-- ADDITIVITY: the weighted state of a pointwise sum is the sum of the
weighted states — the common partition function normalizes both sides.
Pure algebra: no positivity is asked or needed. -/
theorem r339_wstate_add (w : (Fin 4 → ZMod L) → ℝ) (F G : (Fin 4 → ZMod L) → ℝ) :
    r339_weightState w (fun x => F x + G x) = r339_weightState w F + r339_weightState w G := by
  have h1 : ∑ x : Fin 4 → ZMod L, (F x + G x) * w x
      = ∑ x : Fin 4 → ZMod L, (F x * w x + G x * w x) :=
    Finset.sum_congr rfl (fun x _ => add_mul (F x) (G x) (w x))
  simp only [r339_weightState, h1, Finset.sum_add_distrib, add_div]

/-- SCALING: the weighted state of a scaled observable is the scaled
state — homogeneity, the second half of linearity, still pure algebra. -/
theorem r339_wstate_smul (w : (Fin 4 → ZMod L) → ℝ) (c : ℝ) (F : (Fin 4 → ZMod L) → ℝ) :
    r339_weightState w (fun x => c * F x) = c * r339_weightState w F := by
  have h1 : ∑ x : Fin 4 → ZMod L, (c * F x) * w x
      = c * ∑ x : Fin 4 → ZMod L, F x * w x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun x _ => mul_assoc c (F x) (w x))
  simp only [r339_weightState, h1, mul_div_assoc]

/-- NEGATION: linearity at minus one — derived through scaling, the
R337-green route (the functional equality by `funext; ring`, then the
scaling axiom at −1). -/
theorem r339_wstate_neg (w : (Fin 4 → ZMod L) → ℝ) (F : (Fin 4 → ZMod L) → ℝ) :
    r339_weightState w (fun x => -F x) = -r339_weightState w F := by
  have hc : (fun x : Fin 4 → ZMod L => -F x) = fun x => (-1 : ℝ) * F x := by
    funext x; ring
  rw [hc, r339_wstate_smul w (-1 : ℝ) F, neg_one_mul]

/-- CONSTANTS: the weighted state of a constant observable is the
constant — the weight averages an unchanging thing to itself; here
positivity enters, exactly once, as the nonvanishing partition. -/
theorem r339_wstate_const (w : (Fin 4 → ZMod L) → ℝ) (hw : ∀ x, 0 < w x) (c : ℝ) :
    r339_weightState w (fun _ : Fin 4 → ZMod L => c) = c := by
  have hZ : (∑ x : Fin 4 → ZMod L, w x) ≠ 0 := ne_of_gt (r339_weight_pos w hw)
  simp only [r339_weightState, ← Finset.mul_sum, mul_div_assoc, div_self hZ, mul_one]

/-- NORMALIZATION: THE STATE OF ONE IS ONE at every volume — the weighted
family is a family of probability weights, the axiom the tightness stone
will need at every scale it climbs. -/
theorem r339_wstate_one (w : (Fin 4 → ZMod L) → ℝ) (hw : ∀ x, 0 < w x) :
    r339_weightState w (fun _ : Fin 4 → ZMod L => 1) = 1 :=
  r339_wstate_const w hw 1

/-- POSITIVITY: a nonnegative observable has a nonnegative weighted
state. THE HYPOTHESIS IS NECESSARY: a sign-varying observable has a
sign-varying weighted state (the preflight's negative-state tooth), so
the axiom is honest, not free. -/
theorem r339_wstate_nonneg (w : (Fin 4 → ZMod L) → ℝ) (hw : ∀ x, 0 < w x)
    (F : (Fin 4 → ZMod L) → ℝ) (h : ∀ x, 0 ≤ F x) :
    0 ≤ r339_weightState w F :=
  div_nonneg (Finset.sum_nonneg (fun x _ => mul_nonneg (h x) (le_of_lt (hw x))))
    (le_of_lt (r339_weight_pos w hw))

/-- MONOTONICITY: a pointwise order survives the weighted sum and the
division — the order shadow of positivity, stated through it rather
than beside it (the R337-green route: the difference functional is a
weighted state by linearity, and nonnegative by hypothesis; no
div-order name risk). -/
theorem r339_wstate_mono (w : (Fin 4 → ZMod L) → ℝ) (hw : ∀ x, 0 < w x)
    (F G : (Fin 4 → ZMod L) → ℝ) (h : ∀ x, F x ≤ G x) :
    r339_weightState w F ≤ r339_weightState w G := by
  have h0 : 0 ≤ r339_weightState w (fun x => G x - F x) :=
    r339_wstate_nonneg w hw _ (fun x => sub_nonneg.mpr (h x))
  have hsub : r339_weightState w (fun x => G x - F x)
      = r339_weightState w G - r339_weightState w F := by
    have h1 : ∑ x : Fin 4 → ZMod L, (G x - F x) * w x
        = ∑ x : Fin 4 → ZMod L, (G x * w x - F x * w x) :=
      Finset.sum_congr rfl (fun x _ => sub_mul (G x) (F x) (w x))
    simp only [r339_weightState, h1, Finset.sum_sub_distrib, sub_div]
  rw [hsub] at h0
  exact sub_nonneg.mp h0

/-- THE ABS BOUND: |ω_w(F)| ≤ ω_w(|F|) — the triangle inequality every
future norm argument leans on. DERIVED through the axioms (mono plus
neg, the R337/R338 proof shape replayed), not assumed: nothing is put in
the arithmetic that the arithmetic can prove. -/
theorem r339_wstate_abs (w : (Fin 4 → ZMod L) → ℝ) (hw : ∀ x, 0 < w x)
    (F : (Fin 4 → ZMod L) → ℝ) :
    |r339_weightState w F| ≤ r339_weightState w (fun x => |F x|) := by
  rw [abs_le]
  constructor
  · have h1 : r339_weightState w (fun x => -|F x|) ≤ r339_weightState w F :=
      r339_wstate_mono w hw _ _ (fun x => neg_abs_le (F x))
    rwa [r339_wstate_neg w] at h1
  · exact r339_wstate_mono w hw _ _ (fun x => le_abs_self (F x))

/-! ### 2. The consistency heart (the named card) -/

/-- THE WEIGHTED PUSHFORWARD (THE NAMED CARD): a weight that is itself a
CYLINDER OBSERVABLE — read at the big volume through the projection —
gives weighted states that are CONSISTENT: the fiber sums scale numerator
and denominator by the same quotient volume and cancel exactly. This is
R336's uniform pushforward with the constant weight replaced by ANY
cylinder weight: the interacting half-step's consistency, reduced to a
checkable weight-level condition. NO POSITIVITY ASKED: the identity is
pure fiber-sum algebra (at a zero partition both sides vanish by the
division convention), true for every cylinder weight. -/
theorem r339_wstate_pushforward {M M' : ℕ} [NeZero M] [NeZero M'] [Fact (M ∣ M')]
    (w : (Fin 4 → ZMod M) → ℝ) (w' : (Fin 4 → ZMod M') → ℝ)
    (hc : ∀ x' : Fin 4 → ZMod M', w' x' = w (zmodProj x'))
    (F : (Fin 4 → ZMod M) → ℝ) :
    r339_weightState w' (fun x' => F (zmodProj x')) = r339_weightState w F := by
  have hpos : 0 < M' / M := r339_quot_pos (Fact.out : M ∣ M')
  have hc0 : ((M' / M) ^ 4 : ℕ) ≠ 0 := pow_ne_zero 4 (Nat.ne_of_gt hpos)
  have hn : ∑ x' : Fin 4 → ZMod M', F (zmodProj x') * w' x'
      = ((M' / M) ^ 4 : ℕ) • ∑ x : Fin 4 → ZMod M, F x * w x :=
    (Finset.sum_congr rfl (fun x' _ => congrArg (F (zmodProj x') * ·) (hc x'))).trans (r336_fiber_sum (F := fun x => F x * w x))
  have hd : ∑ x' : Fin 4 → ZMod M', w' x'
      = ((M' / M) ^ 4 : ℕ) • ∑ x : Fin 4 → ZMod M, w x :=
    (Finset.sum_congr rfl (fun x' _ => hc x')).trans (r336_fiber_sum (F := w))
  have hc0' : (((M' / M) ^ 4 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc0
  simp only [r339_weightState, hn, hd, nsmul_eq_mul]
  rw [mul_div_mul_left _ _ hc0']

/-! ### 3. The cylinder-weight family (the interacting half-step's object) -/

/-- THE CYLINDER-WEIGHT FAMILY: a strictly positive weight at every
volume, CONSISTENT the way an observable is — the weight at the big
volume, read through the projection, IS the weight at the small volume.
The interacting Gibbs obligation is now SHARP: it must inhabit THIS
structure, and every R338 theorem then applies unchanged. -/
structure r339_CylWeightFamily where
  /-- The weight at every volume (the interacting half-step's density). -/
  w : (L : ℕ) → ((Fin 4 → ZMod L) → ℝ)
  /-- STRICT POSITIVITY at every volume, every point. -/
  wpos : ∀ (L : ℕ) (x : Fin 4 → ZMod L), 0 < w L x
  /-- THE CYLINDER CONSISTENCY: the weight is itself a cylinder
  observable — the big volume's weight read through the projection IS
  the small volume's weight. -/
  wcons : ∀ {M M' : ℕ} [NeZero M] [NeZero M'] [Fact (M ∣ M')]
      (x' : Fin 4 → ZMod M'), w M' x' = w M (zmodProj x')

/-- THE WEIGHTED FAMILY INHABITS THE CONSISTENT STATE FAMILY: the
weighted states of a cylinder-weight family carry every R338 field —
the seven state axioms from §1, the consistency from the heart of §2.
Every theorem of R338 — the Kolmogorov heart, the cross-level algebra,
the order lifts, the two-step tower — now speaks for the weighted family
unchanged. -/
def r339_weightedFamily (W : r339_CylWeightFamily) : r338_StateFamily where
  ω := fun L _ F => r339_weightState (W.w L) F
  add := fun F G => r339_wstate_add (W.w _) F G
  smul := fun c F => r339_wstate_smul (W.w _) c F
  neg := fun F => r339_wstate_neg (W.w _) F
  const := fun c => r339_wstate_const (W.w _) (W.wpos _) c
  one := r339_wstate_one (W.w _) (W.wpos _)
  nonneg := fun F h => r339_wstate_nonneg (W.w _) (W.wpos _) F h
  mono := fun F G h => r339_wstate_mono (W.w _) (W.wpos _) F G h
  cons := fun F =>
    r339_wstate_pushforward (W.w _) (W.w _) W.wcons F

/-- THE KOLMOGOROV HEART FOR EVERY WEIGHTED FAMILY: the infinite-volume
functional of any cylinder-weight family is well-defined — one line
through the R338 heart, the existence statement the interacting stone
spends. -/
theorem r339_weighted_wellDefined (W : r339_CylWeightFamily)
    (M M' M'' : ℕ) [NeZero M] [NeZero M'] [NeZero M'']
    [Fact (M ∣ M'')] [Fact (M' ∣ M'')]
    (F : (Fin 4 → ZMod M) → ℝ) (F' : (Fin 4 → ZMod M') → ℝ)
    (hagree : ∀ x'' : Fin 4 → ZMod M'', F (zmodProj x'') = F' (zmodProj x'')) :
    (r339_weightedFamily W).ω M F = (r339_weightedFamily W).ω M' F' :=
  r338_wellDefined (r339_weightedFamily W) M M' M'' F F' hagree

/-- THE CROSS-LEVEL ADD FOR EVERY WEIGHTED FAMILY: linearity on the
direct limit, one line through R338 — observables at different volumes
add through any common refinement, the weighted states adding on the
right. -/
theorem r339_weighted_limit_add (W : r339_CylWeightFamily)
    (M M' M'' : ℕ) [NeZero M] [NeZero M'] [NeZero M'']
    [Fact (M ∣ M'')] [Fact (M' ∣ M'')]
    (F : (Fin 4 → ZMod M) → ℝ) (G : (Fin 4 → ZMod M') → ℝ) :
    (r339_weightedFamily W).ω M'' (fun x'' => F (zmodProj x'') + G (zmodProj x''))
      = (r339_weightedFamily W).ω M F + (r339_weightedFamily W).ω M' G :=
  r338_limit_add (r339_weightedFamily W) M M' M'' F G

/-! ### 4. The Boltzmann lift (the Gibbs obligation reduced) -/

/-- THE CYLINDER-ENERGY FAMILY: a real observable at every volume,
consistent the way an observable is. NO POSITIVITY ASKED: energies may
be unbounded below; the Boltzmann map restores positivity for free. -/
structure r339_CylEnergyFamily where
  /-- The energy at every volume. -/
  e : (L : ℕ) → ((Fin 4 → ZMod L) → ℝ)
  /-- THE CYLINDER CONSISTENCY of the energy. -/
  econs : ∀ {M M' : ℕ} [NeZero M] [NeZero M'] [Fact (M ∣ M')]
      (x' : Fin 4 → ZMod M'), e M' x' = e M (zmodProj x')

/-- THE BOLTZMANN LIFT: a consistent cylinder energy family maps to a
cylinder-WEIGHT family through the Boltzmann map — positivity is free
(the exponential never vanishes), consistency is congruence. THE GIBBS
OBLIGATION REDUCED: the interacting stone ahead must show the plaquette
energies are projectively consistent (the RG/Balaban bookkeeping); the
state axioms, the normalization, and the consistency mechanism are all
paid here, once. -/
def r339_boltzmann (β : ℝ) (E : r339_CylEnergyFamily) : r339_CylWeightFamily where
  w := fun L x => Real.exp (-β * E.e L x)
  wpos := fun _ _ => Real.exp_pos _
  wcons := fun x' => congrArg (fun t => Real.exp (-β * t)) (E.econs x')

/-! ### 5. The first inhabitants (the uniform weight re-derived) -/

/-- THE ONE-WEIGHT FAMILY: the constant weight — the uniform family's
weight, the first inhabitant of the cylinder-weight structure. -/
def r339_oneWeightFamily : r339_CylWeightFamily where
  w := fun _ _ => 1
  wpos := fun _ _ => one_pos
  wcons := fun _ => rfl

/-- THE ONE-WEIGHT FAMILY'S STATES ARE THE UNIFORM STATES: the weighted
state of the constant weight IS R337's cylinder state — the interacting
half-step contains the sealed uniform stone at its base, one line of
counting. -/
theorem r339_one_states (F : (Fin 4 → ZMod L) → ℝ) :
    r339_weightState (r339_oneWeightFamily.w L) F = r337_cylState F := by
  show r339_weightState (fun _ : Fin 4 → ZMod L => (1 : ℝ)) F = r337_cylState F
  have hnum : ∑ x : Fin 4 → ZMod L, F x * (1 : ℝ)
      = ∑ x : Fin 4 → ZMod L, F x :=
    Finset.sum_congr rfl (fun x _ => mul_one (F x))
  have hden : ∑ x : Fin 4 → ZMod L, (1 : ℝ) = (L : ℝ) ^ 4 := by
    rw [Finset.sum_const, Finset.card_univ, r335_torus_card, nsmul_eq_mul, Nat.cast_pow,
      mul_one]
  simp only [r339_weightState, r337_cylState, hnum, hden]

end CylinderWeight
end
