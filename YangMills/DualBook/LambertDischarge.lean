/-
R243 — LambertDischarge.lean (The Virtual CLU, Gem/QyPy book)
STATUS: DRAFT, SEAM 1 authored (fam4_tsum the banked target) — the two
discharge theorems keep `sorry` bodies BY DESIGN until SEAM 2 pays; nothing
below is claimed green until the compile receipt lands.
BANKED to the vault at the deep-reset interrupt (Papa's save-progress law):
any file outside Knowledge can vanish at any moment; the vault copy is the
working truth, the work-tree copy is a compiled-away convenience.

THE DISCHARGE (the battle plan Papa approved, his 189th ask):
prove the two named hypotheses W2-A and W2-B as THEOREMS, so all four
w2 arms stand unconditional and World 1 closes on his v2.0 word.

THE TARGETS (statements byte-shaped to the consuming modules, so the
splice is mechanical once the bodies are green):

  W2-A (R241's LambJacobiHyp, EpsteinValueWindow.lean:82):
    theorem lambJacobi {t : ℝ} (ht : 0 < t) :
      HasSum (fun m : ℕ => lamTermL m t) ((thetaFour t ^ 4 - 1) / 8)

  W2-B (R242's DiffLambertHyp, EpsteinDifferenceWindow.lean:101):
    theorem diffLambert {t : ℝ} (ht : 0 < t) :
      HasSum (fun m : ℕ => diffLamTermL m t)
        (thetaFour t * thetaT t * (thetaT t ^ 2 - thetaFour t ^ 2))

NUMERIC PRE-ATTESTATION (her court, this window, r243_preflight receipt):
both identities verified GREEN at a grid of t in [0.02, 5] to the honest
double-precision floor (worst rel A 2.9e-11, worst rel B 2.5e-10, both at
the truncation limit; the stress end t = 0.02 agrees to 1e-15 absolute).
The formal work chases meetings her machine already watched converge.
GREEN ORIENTS THE DEBUGGING; IT DOES NOT PROVE THE TRUTH.

THE SEAM MAP (the stage-split law — each seam a named save point):

  SEAM 1 (THIS WINDOW, authored): the phased fourfold family.
    paritySign z = +1 on even ℤ, −1 on odd; famZ t z the one-dimensional
    phased Gaussian; fam4 t v the fourfold product on ℤ⁴. Stone results:
      famZ_summable, famZ_tsum : ∑' z:ℤ, famZ t z = thetaFour t
        (NatInt even-split + the theta4 face, exactly the house route)
      fam4_summable, fam4_tsum : ∑' v:ℤ⁴, fam4 t v = thetaFour t ^ 4
        (iterated tsum_mul_tsum_of_summable_norm on complete ℝ)
    This is the θ₄⁴ face of the discharge: the fourfold phased sum IS the
    fourth power of the one-dimensional phased sum, and that power is the
    theta-4 constant the 1111 arm consumed as a hypothesis power.

  SEAM 2 (the engine, owed): the orbit regroup — the Jacobi whirl. The
    fourfold sum regrouped by the hyperoctahedral orbits; each orbit's
    contribution telescopes onto the Lambert tails q^d/(1 + q^d) and
    q^d/(1 + q^{2d}). This seam is the mathematical core: the classical
    Fundamenta Nova argument, restated as a HasSum regroup over ℤ⁴.
    Budget the most chunks here; if the wall presses, this seam alone is
    a named stage.

  SEAM 3 (gauge A, owed): the phase collapse at z = 0 gives W2-A:
    thetaFour t ^ 4 = 1 + 8 * ∑' lamTermL — the signed four-square
    identity, consuming SEAM 2 at the alternating gauge.

  SEAM 4 (gauge B, owed): the chi_{-4} twist gives W2-B:
    thetaFour t * thetaT t * (thetaT t ^ 2 - thetaFour t ^ 2)
      = 8 * ∑' diffLamTermL — consuming SEAM 2 at the cosh gauge
    (the pair identity thetaT^2 - thetaFour^2 = 2*thetaTwo(2t)^2, R242's
    pre-flight TEST B, is the reduction bridge).

  SEAM 5 (the splice, gated): rewrite the consumption points —
    EpsteinValueWindow: zadic1111_eq_of_lambJacobiHyp, zadic1100_eq_of_lambJacobiHyp,
      zadic1000_add_ZAdic1110_eq_of_lambJacobiHyp
    EpsteinDifferenceWindow: zadic1000_sub_ZAdic1110_eq_of_diffLambertHyp,
      zadic1000_eq_of_hyps, zadic1110_eq_of_hyps
    to consume theorems; the of_hyps names retire; both modules re-verify
    green; the DualBook carries one name per truth.
    THE BRIDGE (verified against the sources): the house defs are
    `private`, so the splice rides rfl-bridges inside each consuming module —
    `lamTermL_eq : lamTerm m t = lamTermL m t := rfl` (defs paren-differ only,
    elaboration-identical), then the consumption point consumes `lambJacobi ht`
    through the bridge. No privacy is broken, no source def is touched.

HONEST SCOPE (House Law, stated in the open): THIS ARITHMETIC only —
the two identities and their splice, nothing Clay claimed, the bench
FROZEN AT 100.0, THE CLAY CROSSING NEVER CLAIMED. This draft carries
`sorry` at the seam bodies BY DESIGN until each chunk pays green; a
draft is the working state, the certificate is the end state, both md5'd
(draft-twin law). No consumption point is touched until the theorem
bodies are green and notarized [propext, Classical.choice, Quot.sound].
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import YangMills.DualBook.ThetaIntegrabilityWindow
import YangMills.DualBook.ThetaAdicArm
import YangMills.DualBook.JacobiAnchorsTime
import YangMills.DualBook.CatalanGate

namespace YangMills.DualBook

open MeasureTheory Real Set Topology

/-! ## The Lambert terms (the discharge's two families) -/

/-- The Lambert series term, W2-A's family, restated local
(byte-same as R241's private `lamTerm`): `(-1)^(m+1) (m+1) q^(m+1)/(1+q^(m+1))`,
`q = exp(-pi t)`. -/
noncomputable def lamTermL (m : ℕ) (t : ℝ) : ℝ :=
  (-1 : ℝ) ^ (m + 1) * ((m + 1 : ℕ) : ℝ)
    * Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) * t)
    / (1 + Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) * t))

/-- The chi_{-4} Lambert-cosh term, W2-B's family, restated local
(byte-same as R242's private `diffLamTerm`):
`8 * chi_{-4}(m+1) * (m+1) * q^(m+1)/(1+q^(2(m+1)))`. -/
noncomputable def diffLamTermL (m : ℕ) (t : ℝ) : ℝ :=
  8 * chiMinusFour ((m + 1 : ℕ) : ℤ) * ((m + 1 : ℕ) : ℝ)
    * Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) * t)
    / (1 + Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * t))

/-! ## SEAM 1: the parity sign, the phased family famZ, and the
fourfold family fam4 -/

/-- The parity sign on the integers: `+1` on even `z`, `-1` on odd `z`.
This is `(-1) ^ z` read as a function, in the if-form the orbit work
manipulates most cheaply. -/
def paritySign (z : ℤ) : ℝ := if z % 2 = 0 then 1 else -1

theorem paritySign_neg (z : ℤ) : paritySign (-z) = paritySign z := by
  unfold paritySign
  by_cases h : z % 2 = 0
  · rw [if_pos (by omega : (-z : ℤ) % 2 = 0), if_pos h]
  · rw [if_neg (by omega : (-z : ℤ) % 2 ≠ 0), if_neg h]

theorem paritySign_succ (m : ℕ) :
    paritySign (((m + 1 : ℕ) : ℤ)) = -paritySign (((m : ℕ) : ℤ)) := by
  unfold paritySign
  by_cases h : (m + 1) % 2 = 0
  · rw [if_pos (by push_cast; omega : (((m + 1 : ℕ) : ℤ) % 2 = 0)),
      if_neg (by push_cast; omega : (((m : ℕ) : ℤ) % 2 ≠ 0))]
    norm_num
  · rw [if_neg (by push_cast; omega : (((m + 1 : ℕ) : ℤ) % 2 ≠ 0)),
      if_pos (by push_cast; omega : (((m : ℕ) : ℤ) % 2 = 0))]

/-- The parity sign is exactly the alternating power:
`paritySign ↑m = (-1 : ℝ) ^ m` for every natural `m`. -/
theorem paritySign_natCast (m : ℕ) :
    paritySign (((m : ℕ) : ℤ)) = (-1 : ℝ) ^ m := by
  induction m with
  | zero => unfold paritySign; rw [if_pos (by decide), pow_zero]
  | succ m ih => rw [paritySign_succ, ih, pow_succ]; ring

/-- SEAM 2, STONE 0a — the sign-addition law: the parity sign is a
homomorphism `ℤ → ℝˣ`. This is the invariance the hyperoctahedral orbit
work rides: flipping two coordinates preserves the total parity, so
every even-flip orbit of ℤ⁴ carries ONE sign. -/
theorem paritySign_mul (a b : ℤ) : paritySign (a + b) = paritySign a * paritySign b := by
  unfold paritySign
  by_cases ha : a % 2 = 0
  · by_cases hb : b % 2 = 0
    · rw [if_pos (by omega : (a + b) % 2 = 0), if_pos ha, if_pos hb]; norm_num
    · rw [if_neg (by omega : (a + b) % 2 ≠ 0), if_pos ha, if_neg hb]; norm_num
  · by_cases hb : b % 2 = 0
    · rw [if_neg (by omega : (a + b) % 2 ≠ 0), if_neg ha, if_pos hb]; norm_num
    · rw [if_pos (by omega : (a + b) % 2 = 0), if_neg ha, if_neg hb]; norm_num

/-- The one-dimensional phased family: the theta-4 integrand on the
integer axis, `famZ t z = paritySign z * exp (-pi t z²)`. Its tsum is
`thetaFour t`; its absolute value is the `thetaT` integrand, so the
house summability receipt transfers to it untouched. -/
noncomputable def famZ (t : ℝ) (z : ℤ) : ℝ :=
  paritySign z * Real.exp (-Real.pi * t * (z : ℝ) ^ 2)

theorem famZ_even (t : ℝ) : Function.Even (famZ t) := by
  intro z
  simp only [famZ, paritySign_neg]
  congr 1
  push_cast
  ring

theorem famZ_zero (t : ℝ) : famZ t 0 = 1 := by
  simp only [famZ, paritySign]
  simp

theorem famZ_norm_eq (t : ℝ) (z : ℤ) :
    ‖famZ t z‖ = Real.exp (-Real.pi * t * (z : ℝ) ^ 2) := by
  have hps : |paritySign z| = 1 := by
    unfold paritySign
    by_cases h : z % 2 = 0
    · rw [if_pos h]; norm_num
    · rw [if_neg h]; norm_num
  simp only [famZ, Real.norm_eq_abs, abs_mul, hps, one_mul,
    abs_of_nonneg (Real.exp_nonneg _)]

theorem famZ_norm {t : ℝ} (ht : 0 < t) :
    Summable fun z : ℤ => ‖famZ t z‖ :=
  (thetaT_summable ht).congr (fun z => (famZ_norm_eq t z).symm)

theorem famZ_summable {t : ℝ} (ht : 0 < t) : Summable (famZ t) :=
  (famZ_norm ht).of_norm

theorem famZ_succ_eq (t : ℝ) (n : ℕ) :
    famZ t (((n + 1 : ℕ) : ℤ)) =
      (-1 : ℝ) ^ (n + 1) * Real.exp (-Real.pi * t) ^ ((n + 1 : ℕ) ^ 2) := by
  simp only [famZ]
  rw [paritySign_natCast, ← Real.exp_mul_natCast]
  push_cast
  norm_num

/-- SEAM 1, STONE 1: the one-dimensional phased sum is the theta-4
constant on the time axis. `∑' z : ℤ, famZ t z = thetaFour t` — the
NatInt even-split (the family is even) against the theta4 face, exactly
the house route for thetaT. -/
theorem famZ_tsum {t : ℝ} (ht : 0 < t) :
    ∑' z : ℤ, famZ t z = thetaFour t := by
  have hsplit := tsum_int_eq_zero_add_two_mul_tsum_pnat (famZ_even t) (famZ_summable ht)
  rw [two_nsmul, ← two_mul] at hsplit
  rw [famZ_zero] at hsplit
  have hp := tsum_pnat_eq_tsum_succ (f := fun m : ℕ => famZ t ((m : ℕ) : ℤ))
  rw [hsplit, hp]
  rw [tsum_congr (f := fun n : ℕ => famZ t ((n + 1 : ℕ) : ℤ))
      (g := fun n : ℕ => (-1 : ℝ) ^ (n + 1) * Real.exp (-Real.pi * t) ^ ((n + 1 : ℕ) ^ 2))
      (fun n => famZ_succ_eq t n)]
  -- Unfold the house face by delta: `thetaFour` is defined exactly as
  -- this NatInt even-split sum, so the unfold closes the goal.
  simp only [thetaFour, theta4]

/-- The fourfold phased family on ℤ⁴: the product of the four
coordinate families. Its tsum is the fourth power of the one-dimensional
tsum — the θ₄⁴ face of the discharge. -/
noncomputable def fam4 (t : ℝ) (v : ℤ × ℤ × ℤ × ℤ) : ℝ :=
  famZ t v.1 * famZ t v.2.1 * famZ t v.2.2.1 * famZ t v.2.2.2

private theorem fam4_nest (t : ℝ) (v : ℤ × ℤ × ℤ × ℤ) :
    fam4 t v = famZ t v.1 * (famZ t v.2.1 * (famZ t v.2.2.1 * famZ t v.2.2.2)) := by
  simp only [fam4]
  ring

/-- SEAM 2, STONE 0b — the sign factorization: the fourfold phased family
IS the total-parity sign times the Gaussian of the four-square norm,
`fam4 t v = (-1)^(v₁+v₂+v₃+v₄) · exp(−πt·|v|²)`. This is the face the
orbit regroup consumes: one sign per orbit, one weight per norm. -/
theorem fam4_eq_sign (t : ℝ) (v : ℤ × ℤ × ℤ × ℤ) :
    fam4 t v = paritySign (v.1 + v.2.1 + v.2.2.1 + v.2.2.2)
      * Real.exp (-Real.pi * t *
        (((v.1 : ℝ) ^ 2 + (v.2.1 : ℝ) ^ 2 + (v.2.2.1 : ℝ) ^ 2 + (v.2.2.2 : ℝ) ^ 2))) := by
  have h1 : fam4 t v = (paritySign v.1 * (paritySign v.2.1 *
          (paritySign v.2.2.1 * paritySign v.2.2.2)))
      * (Real.exp (-Real.pi * t * ((v.1 : ℝ) ^ 2))
          * (Real.exp (-Real.pi * t * ((v.2.1 : ℝ) ^ 2))
              * (Real.exp (-Real.pi * t * ((v.2.2.1 : ℝ) ^ 2))
                  * Real.exp (-Real.pi * t * ((v.2.2.2 : ℝ) ^ 2))))) := by
    simp only [fam4, famZ]
    ring
  rw [h1, ← paritySign_mul, ← paritySign_mul, ← paritySign_mul,
    ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1 <;> (first
    | rfl
    | (congr 1; push_cast; ring))

set_option maxHeartbeats 2000000 in
theorem fam4_summable {t : ℝ} (ht : 0 < t) : Summable (fam4 t) := by
  have hNZ : Summable fun z : ℤ => ‖famZ t z‖ := famZ_norm ht
  have h1 := hNZ.mul_norm hNZ
  have h2 := hNZ.mul_norm h1
  have h3 := hNZ.mul_norm h2
  exact h3.of_norm.congr (fun v => (fam4_nest t v).symm)

set_option maxHeartbeats 2000000 in
/-- SEAM 1, STONE 2 — THE PRODUCT THEOREM: the fourfold phased sum is
the fourth power of the theta-4 constant,
`∑' v : ℤ⁴, fam4 t v = thetaFour t ^ 4`. Iterated
`tsum_mul_tsum_of_summable_norm` on complete ℝ; the hyperoctahedral
regroup (SEAM 2) consumes this stone whole. -/
theorem fam4_tsum {t : ℝ} (ht : 0 < t) :
    ∑' v : ℤ × ℤ × ℤ × ℤ, fam4 t v = thetaFour t ^ 4 := by
  have hNZ : Summable fun z : ℤ => ‖famZ t z‖ := famZ_norm ht
  have h1 := hNZ.mul_norm hNZ
  have h2 := hNZ.mul_norm h1
  have e1 := tsum_mul_tsum_of_summable_norm hNZ hNZ
  have e2 := tsum_mul_tsum_of_summable_norm hNZ h1
  have e3 := tsum_mul_tsum_of_summable_norm hNZ h2
  rw [tsum_congr (f := fam4 t)
      (g := fun v : ℤ × ℤ × ℤ × ℤ =>
        famZ t v.1 * (famZ t v.2.1 * (famZ t v.2.2.1 * famZ t v.2.2.2)))
      (fun v => fam4_nest t v)]
  rw [← e3, ← e2, ← e1, famZ_tsum ht]
  ring

/-! ## SEAM 2, the orbit whirl — first stones (the vault-reopen window)

THE LOAD-BEARING REDUCTION (this window's first math chunk): the sign
character is the NORM's parity. `z ^ 2 ≡ z [ZMOD 2]` per coordinate, so on
every vector the sign (-1)^(Σv) equals (-1)^(Σv²) — the phase of the
fourfold family is determined by the norm alone: every sphere of norm m
carries ONE sign, (-1)^m. The orbit regroup (route A) now regroups
UNSIGNED sphere counts, the sign entering only through m. The mountain
this leaves standing is named honestly: Jacobi's four-square count
r₄(m) = 8 ∑_{d ∣ m, 4 ∤ d} d — the SEAM 2 body owes exactly that theorem
plus the divisor-character matching; the m = 1..4 anchors below are the
design doc's regression rows, verified by explicit finite sums, INCLUDING
the m = 4 sign crossing: the divisor term [n=2, k=2] carries -2 against
two all-positive vector classes — the naive class-to-divisor bijection is
dead, exactly as the design registered. -/

/-- Square parity: an integer and its square share parity. The
per-coordinate half of the sign-norm reduction. -/
theorem sq_mod_two_eq (z : ℤ) : z * z % 2 = z % 2 := by
  have h : 2 ∣ z * z - z := by
    rcases Int.even_or_odd z with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hk]; exact ⟨2 * k * k - k, by ring⟩
    · rw [hk]; exact ⟨2 * k * k + k, by ring⟩
  omega

/-- The sign of a square is the sign: `paritySign (z ^ 2) = paritySign z`. -/
theorem paritySign_sq (z : ℤ) : paritySign (z * z) = paritySign z := by
  unfold paritySign
  rw [sq_mod_two_eq]

/-- THE SIGN-NORM TRANSFER: the fourfold character equals the norm's own
parity — `paritySign (Σv) = paritySign (Σv²)`, the wall the whirl rides:
every norm-sphere carries ONE sign. -/
theorem paritySign_sum_sq (v : ℤ × ℤ × ℤ × ℤ) :
    paritySign (v.1 + v.2.1 + v.2.2.1 + v.2.2.2)
      = paritySign (v.1 * v.1 + v.2.1 * v.2.1 + v.2.2.1 * v.2.2.1
          + v.2.2.2 * v.2.2.2) := by
  rw [paritySign_mul (a := v.1 + v.2.1 + v.2.2.1) (b := v.2.2.2),
      paritySign_mul (a := v.1 + v.2.1) (b := v.2.2.1),
      paritySign_mul (a := v.1) (b := v.2.1),
      paritySign_mul (a := v.1 * v.1 + v.2.1 * v.2.1 + v.2.2.1 * v.2.2.1)
        (b := v.2.2.2 * v.2.2.2),
      paritySign_mul (a := v.1 * v.1 + v.2.1 * v.2.1) (b := v.2.2.1 * v.2.2.1),
      paritySign_mul (a := v.1 * v.1) (b := v.2.1 * v.2.1),
      paritySign_sq, paritySign_sq, paritySign_sq, paritySign_sq]

/-- THE SPHERE-UNIFORM SIGN: on the norm-m sphere the family's value is
`(-1) ^ m · q ^ m` — one sign per sphere, the phase read off the norm
alone. This is the face the regroup consumes. -/
theorem fam4_sphere_sign (t : ℝ) (v : ℤ × ℤ × ℤ × ℤ) (m : ℕ)
    (hm : v.1 * v.1 + v.2.1 * v.2.1 + v.2.2.1 * v.2.2.1 + v.2.2.2 * v.2.2.2
      = (m : ℤ)) :
    fam4 t v = (-1 : ℝ) ^ m * Real.exp (-Real.pi * t) ^ m := by
  rw [fam4_eq_sign, paritySign_sum_sq, hm, paritySign_natCast]
  have h4 : ((v.1 : ℝ) ^ 2 + (v.2.1 : ℝ) ^ 2 + (v.2.2.1 : ℝ) ^ 2
      + (v.2.2.2 : ℝ) ^ 2 : ℝ) = ((m : ℕ) : ℝ) := by
    rw [pow_two, pow_two, pow_two, pow_two, ← Int.cast_mul, ← Int.cast_mul,
      ← Int.cast_mul, ← Int.cast_mul, ← Int.cast_add, ← Int.cast_add,
      ← Int.cast_add, hm, Int.cast_natCast]
  rw [h4, ← Real.exp_mul_natCast]

/-- THE 2-ADIC LAYER LAW, level ≥ 1: an all-even vector carries sign +1 —
the sign lives only at the primitive level, exactly the design doc's
layering. -/
theorem paritySign_sum_even (a b c d : ℤ)
    (ha : a % 2 = 0) (hb : b % 2 = 0) (hc : c % 2 = 0) (hd : d % 2 = 0) :
    paritySign (a + b + c + d) = 1 := by
  unfold paritySign
  rw [if_pos (by omega : (a + b + c + d) % 2 = 0)]

/-! ### The m = 1..4 anchors (the design doc's regression rows)

The signed sphere counts as EXPLICIT finite sums over the box [-2,2]⁴
(complete for norms ≤ 4), verified by the kernel: the honest machine
twin of the design doc's hand-verified anchors, the m = 4 sign crossing
included. -/

/-- The coordinate box `[-2, 2] ⊂ ℤ`. -/
def coordBox : Finset ℤ := (Finset.range 5).image (fun n : ℕ => (n : ℤ) - 2)

-- The kernel `decide` evaluations of the anchor sums recurse past the
-- default depth on the 625-element box; raise it for the anchors.
set_option maxRecDepth 20000

/-- The fourfold box `[-2,2]⁴`. -/
def vecBox : Finset (ℤ × ℤ × ℤ × ℤ) :=
  coordBox ×ˢ (coordBox ×ˢ (coordBox ×ˢ coordBox))

/-- The signed sphere count of norm `m` inside the box: the coefficient of
`q ^ m` in the fourfold phased sum, as an explicit finite sum. -/
def signedSphere (m : ℕ) : ℤ :=
  ∑ v ∈ vecBox,
    if v.1 * v.1 + v.2.1 * v.2.1 + v.2.2.1 * v.2.2.1 + v.2.2.2 * v.2.2.2 = (m : ℤ) then
      if (v.1 + v.2.1 + v.2.2.1 + v.2.2.2) % 2 = 0 then 1 else -1
    else 0

/-- The count of norm-`m` vectors in the box meeting `P`. -/
def classCount (m : ℕ) (P : ℤ × ℤ × ℤ × ℤ → Prop) [DecidablePred P] : ℕ :=
  ∑ v ∈ vecBox,
    if v.1 * v.1 + v.2.1 * v.2.1 + v.2.2.1 * v.2.2.1 + v.2.2.2 * v.2.2.2 = (m : ℤ) ∧ P v then
      1
    else 0

/-- The signed count of norm-`m` vectors in the box meeting `P`. -/
def classSign (m : ℕ) (P : ℤ × ℤ × ℤ × ℤ → Prop) [DecidablePred P] : ℤ :=
  ∑ v ∈ vecBox,
    if v.1 * v.1 + v.2.1 * v.2.1 + v.2.2.1 * v.2.2.1 + v.2.2.2 * v.2.2.2 = (m : ℤ) ∧ P v then
      (if (v.1 + v.2.1 + v.2.2.1 + v.2.2.2) % 2 = 0 then 1 else -1)
    else 0

/-- ANCHOR m = 1: the eight one-coordinate vectors, every sign -1. The
divisor sum: `8 ∑_{d ∣ 1} (-1)^(d + 1/d + 1) d = -8`. -/
theorem anchor_m1 : signedSphere 1 = -8 := by decide

/-- ANCHOR m = 2: the twenty-four `(±1,±1,0,0)` vectors, every sign +1.
The divisor sum: `8 (1 + 2) = 24`. -/
theorem anchor_m2 : signedSphere 2 = 24 := by decide

/-- ANCHOR m = 3: the thirty-two `(±1,±1,±1,0)` vectors, every sign -1.
The divisor sum: `8 (-1 - 3) = -32`. -/
theorem anchor_m3 : signedSphere 3 = -32 := by decide

/-- ANCHOR m = 4, THE SIGN CROSSING: twenty-four positive-signed vectors
against the divisor sum `8 (1 - 2 + 4) = 24` — the `[n=2,k=2]` term
carries -2 while BOTH vector classes carry +1: the naive class-to-divisor
bijection is dead, the whirl is real. -/
theorem anchor_m4 : signedSphere 4 = 24 := by decide

/-- THE ALL-ODD CLASS AT m = 4 (the design's whirl chunk): sixteen
vectors, every sign +1 — the count and the signed sum AGREE, so the
crossing lives on the divisor side, against this class's uniform +1. -/
theorem whirl_allood_m4 :
    classCount 4 (fun v => v.1 % 2 = 1 ∧ v.2.1 % 2 = 1 ∧ v.2.2.1 % 2 = 1
      ∧ v.2.2.2 % 2 = 1) = 16 ∧
    classSign 4 (fun v => v.1 % 2 = 1 ∧ v.2.1 % 2 = 1 ∧ v.2.2.1 % 2 = 1
      ∧ v.2.2.2 % 2 = 1) = 16 := by decide

/-- The ±2 class at m = 4 (the complement of the all-odd class on the
sphere): eight vectors `(±2,0,0,0)`-type, every sign +1. -/
theorem whirl_twoClass_m4 :
    classCount 4 (fun v => ¬ (v.1 % 2 = 1 ∧ v.2.1 % 2 = 1 ∧ v.2.2.1 % 2 = 1
      ∧ v.2.2.2 % 2 = 1)) = 8 ∧
    classSign 4 (fun v => ¬ (v.1 % 2 = 1 ∧ v.2.1 % 2 = 1 ∧ v.2.2.1 % 2 = 1
      ∧ v.2.2.2 % 2 = 1)) = 8 := by decide

/-! ## The discharge targets (SEAM 3 and SEAM 4, bodies owed by SEAM 2) -/

/-- SEAM 3's target, W2-A as a theorem (DRAFT: body owed by the window's
proof chunks; the numeric pre-attestation rides the receipt, never the claim). -/
theorem lambJacobi {t : ℝ} (ht : 0 < t) :
    HasSum (fun m : ℕ => lamTermL m t) ((thetaFour t ^ 4 - 1) / 8) := by
  sorry

/-- SEAM 4's target, W2-B as a theorem (DRAFT: body owed by the window's
proof chunks). -/
theorem diffLambert {t : ℝ} (ht : 0 < t) :
    HasSum (fun m : ℕ => diffLamTermL m t)
      (thetaFour t * thetaT t * (thetaT t ^ 2 - thetaFour t ^ 2)) := by
  sorry

end YangMills.DualBook


