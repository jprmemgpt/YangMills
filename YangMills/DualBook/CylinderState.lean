/-
  R337 — THE CYLINDER STATE (THE SIXTH INFINITE-VOLUME STONE).

  The card R336 named at its close: the uniform pushforward proved the
  uniform family CONSISTENT and named the seed of the state-family lift.
  Gemini's relay named the work: "Ready for R337 (targeting 152/152 on
  baseline 0006726): please author the next stone of the infinite-volume
  limit on top of CylinderPushforward!" This is that stone, in its most
  irreducible form: THE CYLINDER STATE — the measure R336 pushed through
  the projection is made a STATE, the language the infinite-volume limit
  and the OS reconstruction speak.

  THE IRREDUCIBLE CUT: R336's pushforward is a statement about sums; a
  state is a FUNCTIONAL, and the infinite-volume limit needs the family
  {ω_L} to satisfy the state axioms at every volume so that the
  consistency R336 proved becomes the CONSISTENCY OF STATES. One
  definition and ten axiom-stones, every one a short arithmetic fact
  about sums — but each load-bearing: a family that is consistent but
  not positive, or not normalized, cannot seed a probability theory, and
  the tightness stone would have nothing to climb.

  1. THE STATE (`r337_cylState`, def): the normalized sum, the volume's
     expectation — ω_L(F) = (∑ F) / L^4. R336's pushforward IS this
     functional's consistency, unstated until now.

  2. LINEARITY (`r337_state_add`, `r337_state_smul`, `r337_state_neg`):
     sums distribute and the volume normalizes both sides — the state is
     a linear functional, the first axiom of a state in the C*-sense.

  3. CONSTANTS AND NORMALIZATION (`r337_state_const`, `r337_state_one`):
     the state of a constant is the constant, and THE STATE OF ONE IS ONE
     at every volume — the family is normalized, the probability axiom.

  4. POSITIVITY AND ORDER (`r337_state_nonneg`, `r337_state_mono`): a
     nonnegative observable has nonnegative state; a pointwise order
     survives the sum and the division — the positivity axiom and its
     order shadow.

  5. THE ABS BOUND (`r337_state_abs`): |ω(F)| ≤ ω(|F|) — the triangle
     inequality through the volume normalization, the boundedness every
     future norm argument leans on.

  6. THE NAMED CARD (`r337_state_pushforward`): ω_{L'}(F ∘ proj) = ω_L(F)
     — R336's uniform pushforward RESTATED AS STATE CONSISTENCY, one line
     through `r336_pushforward`; and `r337_state_tower` the same for the
     compound refinement paths. THE STATE FAMILY IS CONSISTENT: the seed
     of the interacting state-family lift, the substrate tightness climbs.

  THE HONEST BORDER (the design's corpses, named):
  - THIS IS THE FREE (UNIFORM) STATE ONLY. The interacting state family
    (Gibbs weights through the kernel R329/R332 carry) is NOT claimed;
    its lift rides the same fiber-sum workhorse but its weights are not
    uniform, and that stone stands ahead.
  - NO TOPOLOGY, NO TIGHTNESS: nothing here claims compactness of the
    state family in any measure topology; the state axioms are the
    ARITHMETIC substrate, and the tightness/OS stones stand ahead on it.
  - NO MULTIPLICATIVITY CLAIM: ω_L(F·G) = ω_L(F)·ω_L(G) holds for the
    uniform state but is NOT needed and NOT stated — the interacting
    family will not be multiplicative, and this card states only the
    axioms the whole family shares.
  - THE DIVISIBILITY REMAINS NECESSARY: the pushforward and tower stones
    consume `Fact (L ∣ L')` exactly as R336 did; the non-divisible tooth
    of the preflights stands unweakened.
  - THE NAME BETS (pre-registered for the Monty run card, each a
    one-site patch): Finset.sum_add_distrib + add_div (additivity),
    ← Finset.mul_sum + mul_div_assoc (scaling), neg_one_mul (negation),
    the R336-green chain Finset.sum_const → Fintype.card_univ →
    r335_torus_card → nsmul_eq_mul → Nat.cast_pow (constants), div_eq_iff
    and div_self under `positivity` (normalization), Finset.sum_nonneg +
    div_nonneg (positivity), Finset.sum_sub_distrib + sub_div +
    sub_nonneg (monotonicity), abs_le + neg_abs_le + le_abs_self (the
    abs bound), r336_pushforward and r336_tower_pushforward (the named
    card). Every proof is at most four lines from chains R335/R336
    already proved green on Monty; nothing here re-proves a sealed stone.

  Baseline: 0006726 (R336 CylinderPushforward green, 151/151, 0 warnings,
  6/6 notary clean). Target 152/152. Authoring hygiene carried from
  R333/R334/R335/R336's Monty rulings: [NeZero] wherever Fintype on
  `Fin 4 → ZMod M` must synthesize, `Fact (L ∣ L')` as instance arguments
  where divisibility is consumed, NO `if_pos`/`if_neg` (no `ite` at all
  in this card), and no `|·|` on ℂ anywhere (every statement is ℝ-sums
  and ℕ-cards).
-/

import YangMills.DualBook.CylinderPushforward

noncomputable section
open scoped Classical
namespace CylinderState
open NonabelianWilson TimeReflection WilsonChannel OSAssembly MixedPlane VolumeUniform
open CylinderConsistency CylinderZMod CylinderFraction CylinderPushforward

variable {L : ℕ} [NeZero L]

/-! ### 1. The state (the volume's expectation) -/

/-- THE CYLINDER STATE (the volume's expectation): the normalized sum.
R336's pushforward is this functional's consistency; this card makes the
consistency a consistency OF STATES by sealing the state axioms the
whole family shares. -/

def r337_cylState (F : (Fin 4 → ZMod L) → ℝ) : ℝ :=
  (∑ x : Fin 4 → ZMod L, F x) / (L : ℝ) ^ 4

/-! ### 2. Linearity (the first state axiom) -/

/-- ADDITIVITY: the state of a pointwise sum is the sum of the states —
sums distribute and the one volume normalizes both sides. -/
theorem r337_state_add (F G : (Fin 4 → ZMod L) → ℝ) :
    r337_cylState (fun x => F x + G x) = r337_cylState F + r337_cylState G := by
  simp only [r337_cylState, Finset.sum_add_distrib, add_div]

/-- SCALING: the state of a scaled observable is the scaled state — the
state is homogeneous, the second half of linearity. -/
theorem r337_state_smul (c : ℝ) (F : (Fin 4 → ZMod L) → ℝ) :
    r337_cylState (fun x => c * F x) = c * r337_cylState F := by
  simp only [r337_cylState, ← Finset.mul_sum, mul_div_assoc]

/-- NEGATION: the state of a pointwise negation is the negated state —
linearity at minus one. -/
theorem r337_state_neg (F : (Fin 4 → ZMod L) → ℝ) :
    r337_cylState (fun x => -F x) = -r337_cylState F := by
  have hc : (fun x => -F x) = fun x => (-1 : ℝ) * F x := by
    funext x; simp
  rw [hc, r337_state_smul, neg_one_mul]

/-! ### 3. Constants and normalization (the probability axiom) -/

/-- CONSTANTS: the state of a constant observable is the constant — the
volume averages an unchanging thing to itself, the R336-green counting
chain in one line. -/
theorem r337_state_const (c : ℝ) :
    r337_cylState (fun _ : Fin 4 → ZMod L => c) = c := by
  have hL : (L : ℝ) ^ 4 ≠ 0 := pow_ne_zero 4 (Nat.cast_ne_zero.mpr (NeZero.ne L))
  simp only [r337_cylState, Finset.sum_const, Finset.card_univ, r335_torus_card,
    nsmul_eq_mul, Nat.cast_pow]
  rw [div_eq_iff hL]
  ring

/-- NORMALIZATION: THE STATE OF ONE IS ONE at every volume — the family
is a family of probability weights, the axiom the tightness stone will
need at every scale it climbs. -/
theorem r337_state_one :
    r337_cylState (fun _ : Fin 4 → ZMod L => 1) = 1 :=
  r337_state_const 1

/-! ### 4. Positivity and order (the positivity axiom and its shadow) -/

/-- POSITIVITY: a nonnegative observable has nonnegative state — the
positivity axiom of a state. THE HYPOTHESIS IS NECESSARY: a sign-varying
observable has a sign-varying state (the preflight's negative-state
tooth), so the axiom is honest, not free. -/
theorem r337_state_nonneg (F : (Fin 4 → ZMod L) → ℝ) (h : ∀ x, 0 ≤ F x) :
    0 ≤ r337_cylState F :=
  div_nonneg (Finset.sum_nonneg (fun x _ => h x)) (by positivity)

/-- MONOTONICITY: a pointwise order survives the sum and the division —
the order shadow of positivity, stated through it rather than beside it
(no div-order name risk: the difference functional is a state by
linearity, and nonnegative by hypothesis). -/
theorem r337_state_mono (F G : (Fin 4 → ZMod L) → ℝ) (h : ∀ x, F x ≤ G x) :
    r337_cylState F ≤ r337_cylState G := by
  have h0 : 0 ≤ r337_cylState (fun x => G x - F x) :=
    r337_state_nonneg _ (fun x => sub_nonneg.mpr (h x))
  have hsub : r337_cylState (fun x => G x - F x)
      = r337_cylState G - r337_cylState F := by
    simp only [r337_cylState, Finset.sum_sub_distrib, sub_div]
  rw [hsub] at h0
  exact sub_nonneg.mp h0

/-! ### 5. The abs bound (boundedness through the volume) -/

/-- THE ABS BOUND: |ω(F)| ≤ ω(|F|) — the triangle inequality through the
volume normalization. Every future norm argument on the state family
leans on this bound; it rides only monotonicity and the two sign facts
`neg_abs_le` and `le_abs_self`. -/
theorem r337_state_abs (F : (Fin 4 → ZMod L) → ℝ) :
    |r337_cylState F| ≤ r337_cylState (fun x => |F x|) := by
  rw [abs_le]
  constructor
  · have h1 : r337_cylState (fun x => -|F x|) ≤ r337_cylState F :=
      r337_state_mono _ _ (fun x => neg_abs_le (F x))
    rwa [r337_state_neg] at h1
  · exact r337_state_mono _ _ (fun x => le_abs_self (F x))

/-! ### 6. THE NAMED CARD: the state family is consistent -/

/-- THE STATE PUSHFORWARD (THE NAMED CARD): ω_{L'}(F ∘ proj) = ω_L(F) —
R336's uniform pushforward restated as STATE CONSISTENCY. The uniform
state on the big volume, pushed through the cylinder projection, IS the
uniform state on the small one: the state family is CONSISTENT under
every embedding, the seed of the interacting state-family lift. One line
through the sealed R336 card — nothing here re-proves a sealed stone. -/
theorem r337_state_pushforward {M M' : ℕ} [NeZero M] [NeZero M'] [Fact (M ∣ M')]
    (F : (Fin 4 → ZMod M) → ℝ) :
    r337_cylState (L := M') (fun x' => F (zmodProj x'))
      = r337_cylState (L := M) F := by
  simp only [r337_cylState]
  exact r336_pushforward F

/-- THE STATE TOWER: the consistency holds at every height — the state on
the biggest volume, pushed through the composite cylinder, IS the state
on the smallest: every compound refinement path agrees at the state
level, the projective bookkeeping the infinite-volume limit reindexes
along. -/
theorem r337_state_tower {M M' M'' : ℕ} [NeZero M] [NeZero M'] [NeZero M'']
    [Fact (M ∣ M')] [Fact (M' ∣ M'')] (h : M ∣ M'')
    (F : (Fin 4 → ZMod M) → ℝ) :
    r337_cylState (L := M'') (fun x'' =>
      F ((zmodCylinderTower (L := M) (L' := M') (L'' := M'')).proj x''))
      = r337_cylState (L := M) F := by
  simp only [r337_cylState]
  exact r336_tower_pushforward h F

end CylinderState
end
