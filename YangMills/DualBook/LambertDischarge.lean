/-
R243 — LambertDischarge.lean (The Virtual CLU, Gem/QyPy book)
STATUS: DRAFT, SEAM 1 authored (fam4_tsum the banked target) — the two
discharge theorems keep `sorry` bodies BY DESIGN until SEAM 2 pays; nothing
below is claimed green until the compile receipt lands.

R282 PRE-RUNG (Mon 2026-12-07, Gemini’s word on the fork, baseline a5145c5):
the two DRAFT discharge declarations this file carried at its tail are SWEPT
so the unified FullComposite target is genuinely zero-`sorry`. The debt is
not denied, only named where it lives: `jacobiCountHyp` (the count, the
named mountain) and `DiffLambertHyp` (EpsteinDifferenceWindow) — see the
file-tail note for the full anatomy. Nothing claimed, nothing lost.
BANKED to the vault at the deep-reset interrupt (Papa's save-progress law):
any file outside Knowledge can vanish at any moment; the vault copy is the
working truth, the work-tree copy is a compiled-away convenience.

R245 RECEIPT (this window, the arithmetic core in its most irreducible
form): SEAMS 1–2 and the divisor-swap are GREEN through STONE 7 — the
sphere slice is the signed count (STONE 5, sphereSlice_eq_count), the
product-N fiber is the signed divisor sum (STONE 6, divisorFiberSum_eq),
and GIVEN the one arithmetic input — `jacobiCountHyp`, Jacobi's
four-square count r₄(m+1) = 8·∑_{d|m+1, 4∤d} d, NOT in Mathlib, the named
mountain — `lambJacobi_of_jacobiCount` reduces W2-A's discharge to it and
nothing else (STONE 7). Numeric count pre-attestation GREEN m = 1..300
(r245_count_preflight_receipt.txt): r₄(m) = 8·σ̃(m) AND the exact
jacobiCountHyp shape (-1)^m·r₄(m) = 8·D(m), 300 of 300 exact. The two
discharge bodies keep `sorry` BY DESIGN: W1's remaining debt is EXACTLY
the count theorem (SEAM 3's bridge) and its chi_{-4} mirror (SEAM 4).
Zero errors at the probe; the mountain named, never claimed.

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

/-! ## SEAM 2, STONE 3 — the norm-sphere partition of the fourfold sum

THE SPHERE REGROUP (the R244 window's first proof chunk): the fourfold
phased sum partitions by the four-square norm, the partition licensed by
`HasSum.tsum_fiberwise` on the absolutely summable family, and the m = 0
fiber is the origin alone, so the discharge's four-square face is green:
`thetaFour t ^ 4 = 1 + ∑' n, sphereSlice t (n + 1)`. The sphere-uniform
value (STONE 2's sign-norm transfer) and the fiber finiteness (each
coordinate of a norm-`m` vector is boxed by `m`) are banked for the count
extraction the next chunks ride. The mountain this leaves standing is
named exactly: JACOBI'S FOUR-SQUARE THEOREM — the per-sphere weight is
`(-1) ^ m · r₄ m · q ^ m` with `r₄ m` the unsigned count, and `r₄ m` is
`8` times the divisor coefficient — not in Mathlib; once the divisor
swap lands, the discharge bodies reduce to that count alone. -/

/-- The four-square norm as a natural number:
`|v|² = v₁² + v₂² + v₃² + v₄²`, read through `Int.toNat` (the raw sum
is nonnegative). -/
def vecNorm (v : ℤ × ℤ × ℤ × ℤ) : ℕ :=
  (v.1 * v.1 + v.2.1 * v.2.1 + v.2.2.1 * v.2.2.1 + v.2.2.2 * v.2.2.2).toNat

/-- The norm's ℤ-cast is the raw four-square sum. -/
theorem vecNorm_cast_z (v : ℤ × ℤ × ℤ × ℤ) :
    ((vecNorm v : ℕ) : ℤ)
      = v.1 * v.1 + v.2.1 * v.2.1 + v.2.2.1 * v.2.2.1 + v.2.2.2 * v.2.2.2 := by
  have h1 : 0 ≤ v.1 * v.1 := mul_self_nonneg v.1
  have h2 : 0 ≤ v.2.1 * v.2.1 := mul_self_nonneg v.2.1
  have h3 : 0 ≤ v.2.2.1 * v.2.2.1 := mul_self_nonneg v.2.2.1
  have h4 : 0 ≤ v.2.2.2 * v.2.2.2 := mul_self_nonneg v.2.2.2
  simp only [vecNorm]
  exact Int.toNat_of_nonneg (by omega)

/-- A square that vanishes vanishes on its root. -/
theorem sq_eq_zero {z : ℤ} (h : z * z = 0) : z = 0 := by
  rcases mul_eq_zero.mp h with h' | h' <;> exact h'

/-- The norm-zero vectors are the origin alone. -/
theorem vecNorm_eq_zero_iff (v : ℤ × ℤ × ℤ × ℤ) :
    vecNorm v = 0 ↔ v.1 = 0 ∧ v.2.1 = 0 ∧ v.2.2.1 = 0 ∧ v.2.2.2 = 0 := by
  constructor
  · intro h
    have hz := vecNorm_cast_z v
    rw [h, Int.natCast_zero] at hz
    have hn1 : 0 ≤ v.1 * v.1 := mul_self_nonneg v.1
    have hn2 : 0 ≤ v.2.1 * v.2.1 := mul_self_nonneg v.2.1
    have hn3 : 0 ≤ v.2.2.1 * v.2.2.1 := mul_self_nonneg v.2.2.1
    have hn4 : 0 ≤ v.2.2.2 * v.2.2.2 := mul_self_nonneg v.2.2.2
    have e1 : v.1 * v.1 = 0 := by omega
    have e2 : v.2.1 * v.2.1 = 0 := by omega
    have e3 : v.2.2.1 * v.2.2.1 = 0 := by omega
    have e4 : v.2.2.2 * v.2.2.2 = 0 := by omega
    exact ⟨sq_eq_zero e1, sq_eq_zero e2, sq_eq_zero e3, sq_eq_zero e4⟩
  · intro ⟨h1, h2, h3, h4⟩
    simp only [vecNorm]
    rw [h1, h2, h3, h4]
    simp

/-- The norm's ℝ-cast is the gaussian exponent of the fourfold family. -/
theorem vecNorm_cast_r (v : ℤ × ℤ × ℤ × ℤ) :
    ((vecNorm v : ℕ) : ℝ)
      = (v.1 : ℝ) ^ 2 + (v.2.1 : ℝ) ^ 2 + (v.2.2.1 : ℝ) ^ 2 + (v.2.2.2 : ℝ) ^ 2 := by
  rw [← Int.cast_natCast, vecNorm_cast_z]
  push_cast
  ring

/-- A nonnegative coordinate bounded by `m` in square is bounded by `m`:
the sphere-finiteness input, nonnegative half. -/
theorem sq_le_bound_nonneg {z : ℤ} {m : ℕ} (h0 : 0 ≤ z)
    (h : z * z ≤ ((m : ℕ) : ℤ)) : z ≤ ((m : ℕ) : ℤ) := by
  have hm : (0 : ℤ) ≤ ((m : ℕ) : ℤ) := Nat.cast_nonneg m
  by_cases h1 : 1 ≤ z
  · have h2 : z * 1 ≤ z * z := mul_le_mul_of_nonneg_left h1 h0
    omega
  · have h2 : z * z ≤ 1 * z := mul_le_mul_of_nonneg_right (by omega) h0
    omega

/-- A coordinate bounded by `m` in square lies in the box `[-m, m]`. -/
theorem sq_le_bound {z : ℤ} {m : ℕ} (h : z * z ≤ ((m : ℕ) : ℤ)) :
    (-(m : ℤ)) ≤ z ∧ z ≤ ((m : ℕ) : ℤ) := by
  have hm : (0 : ℤ) ≤ ((m : ℕ) : ℤ) := Nat.cast_nonneg m
  by_cases h0 : 0 ≤ z
  · exact ⟨by omega, sq_le_bound_nonneg h0 h⟩
  · have h0' : 0 ≤ -z := by omega
    have h' : (-z) * (-z) ≤ ((m : ℕ) : ℤ) := by rwa [neg_mul_neg]
    have hz := sq_le_bound_nonneg h0' h'
    constructor <;> omega

/-- Every norm-`m` fiber is finite: the coordinates are boxed by `m`. -/
theorem sphere_finite (m : ℕ) :
    (vecNorm ⁻¹' {m} : Set (ℤ × ℤ × ℤ × ℤ)).Finite := by
  have hbox : (Set.Icc (-(m : ℤ)) ((m : ℤ))).Finite := Set.finite_Icc _ _
  have h1 : (Set.Icc (-(m : ℤ)) ((m : ℤ)) ×ˢ Set.Icc (-(m : ℤ)) ((m : ℤ))).Finite :=
    hbox.prod hbox
  have h2 : (Set.Icc (-(m : ℤ)) ((m : ℤ)) ×ˢ
      (Set.Icc (-(m : ℤ)) ((m : ℤ)) ×ˢ Set.Icc (-(m : ℤ)) ((m : ℤ)))).Finite :=
    hbox.prod h1
  have h3 : (Set.Icc (-(m : ℤ)) ((m : ℤ)) ×ˢ
      (Set.Icc (-(m : ℤ)) ((m : ℤ)) ×ˢ
      (Set.Icc (-(m : ℤ)) ((m : ℤ)) ×ˢ Set.Icc (-(m : ℤ)) ((m : ℤ))))).Finite :=
    hbox.prod h2
  refine h3.subset ?_
  intro v hv
  have hvm : vecNorm v = m := by simpa [Set.mem_singleton_iff] using hv
  have hz := vecNorm_cast_z v
  rw [hvm] at hz
  have hn1 : 0 ≤ v.1 * v.1 := mul_self_nonneg v.1
  have hn2 : 0 ≤ v.2.1 * v.2.1 := mul_self_nonneg v.2.1
  have hn3 : 0 ≤ v.2.2.1 * v.2.2.1 := mul_self_nonneg v.2.2.1
  have hn4 : 0 ≤ v.2.2.2 * v.2.2.2 := mul_self_nonneg v.2.2.2
  have hb1 : v.1 * v.1 ≤ ((m : ℕ) : ℤ) := by omega
  have hb2 : v.2.1 * v.2.1 ≤ ((m : ℕ) : ℤ) := by omega
  have hb3 : v.2.2.1 * v.2.2.1 ≤ ((m : ℕ) : ℤ) := by omega
  have hb4 : v.2.2.2 * v.2.2.2 ≤ ((m : ℕ) : ℤ) := by omega
  simp only [Set.mem_prod]
  exact ⟨Set.mem_Icc.2 (sq_le_bound hb1), Set.mem_Icc.2 (sq_le_bound hb2),
    Set.mem_Icc.2 (sq_le_bound hb3), Set.mem_Icc.2 (sq_le_bound hb4)⟩

/-- The norm-`m` sphere slice of the fourfold family: the fiber's total
weight. -/
noncomputable def sphereSlice (t : ℝ) (m : ℕ) : ℝ :=
  ∑' v : ↥((vecNorm ⁻¹' {m} : Set (ℤ × ℤ × ℤ × ℤ))),
    fam4 t (v : ℤ × ℤ × ℤ × ℤ)

/-- SEAM 2, STONE 3b — the sphere-uniform value on the subtype: on the
norm-`m` fiber every vector carries the single phase `(-1) ^ m · q ^ m`
(the norm's parity, STONE 2's transfer). -/
theorem fam4_fiber_eq {t : ℝ} {m : ℕ}
    (v : ↥((vecNorm ⁻¹' {m} : Set (ℤ × ℤ × ℤ × ℤ)))) (ht : 0 < t) :
    fam4 t (v : ℤ × ℤ × ℤ × ℤ)
      = (-1 : ℝ) ^ m * Real.exp (-Real.pi * t) ^ m := by
  have hvm : vecNorm (v : ℤ × ℤ × ℤ × ℤ) = m :=
    Set.mem_singleton_iff.mp (Set.mem_preimage.mp v.2)
  have hz := vecNorm_cast_z (v : ℤ × ℤ × ℤ × ℤ)
  rw [hvm] at hz
  have hm : (v : ℤ × ℤ × ℤ × ℤ).1 * (v : ℤ × ℤ × ℤ × ℤ).1
      + (v : ℤ × ℤ × ℤ × ℤ).2.1 * (v : ℤ × ℤ × ℤ × ℤ).2.1
      + (v : ℤ × ℤ × ℤ × ℤ).2.2.1 * (v : ℤ × ℤ × ℤ × ℤ).2.2.1
      + (v : ℤ × ℤ × ℤ × ℤ).2.2.2 * (v : ℤ × ℤ × ℤ × ℤ).2.2.2
      = ((m : ℕ) : ℤ) := by omega
  exact fam4_sphere_sign t (v : ℤ × ℤ × ℤ × ℤ) m hm

/-- SEAM 2, STONE 3d — THE SPHERE REGROUP: the fourfold phased sum is
the sum over its norm fibers, `∑' m, sphereSlice t m = thetaFour t ^ 4`,
the license `HasSum.tsum_fiberwise` on the summable family. -/
theorem sphere_slice_hasSum {t : ℝ} (ht : 0 < t) :
    HasSum (fun m : ℕ => sphereSlice t m) (thetaFour t ^ 4) := by
  have hF : HasSum (fam4 t) (thetaFour t ^ 4) := by
    have hs := (fam4_summable ht).hasSum
    rwa [fam4_tsum ht] at hs
  exact HasSum.tsum_fiberwise hF vecNorm

/-- The origin's fourfold weight: the m = 0 fiber's single value. -/
theorem fam4_zero (t : ℝ) : fam4 t 0 = 1 := by
  have h0 : fam4 t 0 = famZ t 0 * famZ t 0 * famZ t 0 * famZ t 0 := rfl
  rw [h0, famZ_zero]
  ring

/-- The m = 0 slice is the constant 1: the norm-zero fiber is the origin
alone, its weight `fam4 t 0 = 1`. -/
theorem sphereSlice_zero (t : ℝ) : sphereSlice t 0 = 1 := by
  unfold sphereSlice
  rw [tsum_subtype]
  rw [tsum_congr (f := fun v : ℤ × ℤ × ℤ × ℤ =>
      (vecNorm ⁻¹' {0}).indicator (fam4 t) v)
      (g := fun v : ℤ × ℤ × ℤ × ℤ =>
        if v = ((0, 0, 0, 0) : ℤ × ℤ × ℤ × ℤ) then fam4 t v else 0)
      (fun v => by
        classical
        rw [Set.indicator_apply]
        by_cases hv : vecNorm v = 0
        · have hvo : v = ((0, 0, 0, 0) : ℤ × ℤ × ℤ × ℤ) := by
            obtain ⟨p1, p2, p3, p4⟩ := (vecNorm_eq_zero_iff v).mp hv
            exact Prod.ext p1 (Prod.ext p2 (Prod.ext p3 p4))
          rw [if_pos (Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr hv)),
            if_pos hvo]
        · rw [if_neg
              (fun hmem => hv (Set.mem_singleton_iff.mp (Set.mem_preimage.mp hmem))),
            if_neg (fun hvo => hv (by rw [hvo]; rfl))])]
  rw [tsum_ite_eq]
  exact fam4_zero t

/-- SEAM 2, STONE 3e — THE FOUR-SQUARE FACE: the discharge's W2-A left
side in partition form, `thetaFour t ^ 4 = 1 + ∑' n, sphereSlice t (n+1)`
— the constant-1 origin fiber plus the positive-norm sphere slices.
Green; the count extraction and the divisor matching ride on it. -/
theorem fam4_tsum_eq_one_add_tsum_succSlices {t : ℝ} (ht : 0 < t) :
    thetaFour t ^ 4 = 1 + ∑' n : ℕ, sphereSlice t (n + 1) := by
  have h3d : HasSum (fun m : ℕ => sphereSlice t m) (thetaFour t ^ 4) :=
    sphere_slice_hasSum ht
  have hsplit := Summable.sum_add_tsum_nat_add 1 h3d.summable
  have hr : ∑ i ∈ Finset.range 1, sphereSlice t i = sphereSlice t 0 := by simp
  rw [hr, sphereSlice_zero] at hsplit
  exact Eq.trans h3d.tsum_eq.symm hsplit.symm

/-! ## SEAM 2, STONE 4a — THE DIVISOR-SWAP MACHINERY (R244, scaffold part 1)

`lamTermL m t` carries an alternating-geometric series in `(-q)` with
q := exp(-π(m+1)t): its k-th atom is `lamInner t m k`. Part 1 banks the
atoms, the house q-bounds, the per-m geometric face (each `lamTermL` is the
HasSum of its atoms), and the atoms' absolute value. Part 2 (next chunk,
designed in the vault notes): the double-family absolute summability via
`A m · B k` domination, the m-face through `Summable.tsum_prod'`, and the
regroup by the product map `p ↦ (p.1+1)·(p.2+1)` into `divisorFiberSum` —
THE SWAP's two banks. -/

/-- The per-`m` geometric atom of `lamTermL` (the divisor-swap's inner term). -/
noncomputable def lamInner (t : ℝ) (m k : ℕ) : ℝ :=
  (-1 : ℝ) ^ (m + 1) * ((m + 1 : ℕ) : ℝ)
    * (Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) * t)
      * (-Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) * t)) ^ k)

/-- The fiber sum over the product map `(p.1+1)·(p.2+1) = N`: the
divisor-swap's right bank (the divisor face `d·(m/d)`, Jacobi's count's
home). -/
noncomputable def divisorFiberSum (t : ℝ) (N : ℕ) : ℝ :=
  ∑' p : ↥((fun p : ℕ × ℕ => (p.1 + 1) * (p.2 + 1)) ⁻¹' {N} :
    Set (ℕ × ℕ)), lamInner t (p : ℕ × ℕ).1 (p : ℕ × ℕ).2

/-- The house q-bound, positive part: `0 < exp (-πt)`. -/
theorem exp_pi_t_pos {t : ℝ} (ht : 0 < t) :
    0 < Real.exp (-Real.pi * t) :=
  Real.exp_pos _

/-- The house q-bound, upper part: `exp (-πt) < 1`. -/
theorem exp_pi_t_lt_one {t : ℝ} (ht : 0 < t) :
    Real.exp (-Real.pi * t) < 1 :=
  Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])

/-- The per-momentum q-bound: `exp (-π(m+1)t) < 1` (the geometric base). -/
theorem exp_pi_t_m_lt_one {t : ℝ} (ht : 0 < t) (m : ℕ) :
    Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) * t) < 1 := by
  have h1 : (0 : ℝ) < Real.pi := Real.pi_pos
  have h2 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  have h3 : (0 : ℝ) < Real.pi * ((m + 1 : ℕ) : ℝ) := mul_pos h1 h2
  have h4 : (0 : ℝ) < Real.pi * ((m + 1 : ℕ) : ℝ) * t := mul_pos h3 ht
  exact Real.exp_lt_one_iff.mpr (by linarith)

/-- The exp-pow identity: the momentum exponential is the base q to the
`m+1` (the divisor-swap's tower bridge). -/
theorem exp_pi_t_m_pow {t : ℝ} (m : ℕ) :
    Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) * t)
      = Real.exp (-Real.pi * t) ^ (m + 1) := by
  rw [← Real.exp_natCast_mul]
  congr 1; ring

/-- SEAM 2, STONE 4a — THE PER-M GEOMETRIC FACE: each `lamTermL` is the
alternating-geometric HasSum of its `lamInner` atoms, the swap's left atom
bank (the alternating-geometric tool on the base `-q`). -/
theorem lamInner_hasSum {t : ℝ} (ht : 0 < t) (m : ℕ) :
    HasSum (fun k => lamInner t m k) (lamTermL m t) := by
  have hqm : 0 < Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) * t) := Real.exp_pos _
  have hq1 : Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) * t) < 1 :=
    exp_pi_t_m_lt_one ht m
  have hn : ‖(-Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) * t))‖ < 1 := by
    rw [Real.norm_eq_abs, abs_neg, abs_of_pos hqm]; exact hq1
  have h1 : HasSum (fun k => (-Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) * t)) ^ k)
      (1 - (-Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) * t)))⁻¹ :=
    hasSum_geometric_of_norm_lt_one hn
  have h2 := (h1.mul_left (Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) * t))).mul_left
    ((-1 : ℝ) ^ (m + 1) * ((m + 1 : ℕ) : ℝ))
  rw [sub_neg_eq_add] at h2
  have hv : lamTermL m t
      = (-1 : ℝ) ^ (m + 1) * ((m + 1 : ℕ) : ℝ)
        * (Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) * t)
          * (1 + Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) * t))⁻¹) := by
    unfold lamTermL
    rw [div_eq_mul_inv]
    ring
  rw [hv]
  exact h2

/-- SEAM 2, STONE 4a — THE ATOM'S ABSOLUTE VALUE: the atom's magnitude is
`(m+1)·q^(k+1)`, the domination lemma's exact form (part 2's `A m · B k`
factorization rides on it). -/
theorem lamInner_abs {t : ℝ} {m : ℕ}
    (hqm : 0 < Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) * t)) (k : ℕ) :
    |lamInner t m k|
      = ((m + 1 : ℕ) : ℝ)
        * (Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) * t)) ^ (k + 1) := by
  unfold lamInner
  have h1 : |(-1 : ℝ) ^ (m + 1)| = 1 := by
    rw [abs_pow]; norm_num
  have h2 : |(-Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) * t)) ^ k|
      = (Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) * t)) ^ k := by
    rw [abs_pow, abs_neg, abs_of_pos hqm]
  rw [abs_mul, abs_mul, abs_mul, h1, h2, abs_of_pos hqm,
    abs_of_nonneg (Nat.cast_nonneg _)]
  rw [pow_succ]
  ring

/-! ## SEAM 2, STONE 4a — THE DIVISOR-SWAP MACHINERY, PART 2 (R244, landed)

The swap's right bank and the license chain: the per-m and A-family
summabilities, the atom's domination by the factorized magnitude
`A m · B k`, the double-family absolute summability, the m-face (each
`lamTermL` row flattened to one series), and THE SWAP itself — the product
map's fiber regroup, `HasSum lamTermL (∑' N, divisorFiberSum t N)`, the
W2-A discharge's divisor face. The divisor extraction and Jacobi's count
remain the NAMED mountains (W2-A, sorry by design). -/

/-- The general tower bridge: `exp (-π·n·t) = exp (-πt) ^ n` for every
natural `n` (the divisor arithmetic's floor). -/
theorem exp_pi_t_n_pow {t : ℝ} (n : ℕ) :
    Real.exp (-Real.pi * ((n : ℕ) : ℝ) * t)
      = Real.exp (-Real.pi * t) ^ n := by
  rw [← Real.exp_natCast_mul]
  congr 1; ring

/-- The A-family: `(m+1)·exp (-π(m+1)t)` is summable — the geometric
domination under the polynomial weight (the swap's comparison family). -/
theorem aFamily_summable {t : ℝ} (ht : 0 < t) :
    Summable fun m : ℕ => ((m + 1 : ℕ) : ℝ)
      * Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) * t) := by
  have hQpos : 0 < Real.exp (-Real.pi * t) := exp_pi_t_pos ht
  have hg0 := summable_pow_mul_geometric_of_norm_lt_one 1
    (by rw [Real.norm_eq_abs, abs_of_pos hQpos]; exact exp_pi_t_lt_one ht)
  have hg1 : Summable fun n : ℕ => ((n : ℕ) : ℝ) * Real.exp (-Real.pi * t) ^ n :=
    hg0.congr (fun n => by rw [pow_one])
  have hg2 : Summable fun n : ℕ => ((n : ℕ) : ℝ)
      * Real.exp (-Real.pi * ((n : ℕ) : ℝ) * t) :=
    hg1.congr (fun n => by rw [exp_pi_t_n_pow])
  exact (summable_nat_add_iff 1).mpr hg2

/-- SEAM 2, STONE 4a — the per-m installment: each momentum's atom row is
summable (its magnitude is a constant times the geometric base). -/
theorem lamInner_summable_k {t : ℝ} (ht : 0 < t) (m : ℕ) :
    Summable (fun k => lamInner t m k) := by
  have hqm : 0 < Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) * t) := Real.exp_pos _
  have hq1 : Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) * t) < 1 :=
    exp_pi_t_m_lt_one ht m
  have hgeom : Summable fun k => ((m + 1 : ℕ) : ℝ)
      * (Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) * t)) ^ k := by
    have h0 := summable_geometric_of_lt_one (le_of_lt hqm) hq1
    exact h0.mul_left _
  refine (Summable.of_nonneg_of_le ?_ ?_ hgeom).of_norm
  · intro k; exact abs_nonneg _
  · intro k
    rw [Real.norm_eq_abs, lamInner_abs hqm]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (le_of_lt hqm) (le_of_lt hq1) (Nat.le_succ k))
      (Nat.cast_nonneg _)

/-- SEAM 2, STONE 4a — the term's magnitude: `|lamTermL m t| ≤ (m+1)·q`
(the A-family's comparison, `q/(1+q) ≤ q` by `div_le_self`). -/
theorem lamTermL_abs_le {t : ℝ} (ht : 0 < t) (m : ℕ) :
    |lamTermL m t| ≤ ((m + 1 : ℕ) : ℝ)
      * Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) * t) := by
  have hqm : 0 < Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) * t) := Real.exp_pos _
  have h1 : |(-1 : ℝ) ^ (m + 1)| = 1 := by
    rw [abs_pow]; norm_num
  unfold lamTermL
  rw [abs_div, abs_mul, abs_mul, h1, abs_of_nonneg (Nat.cast_nonneg _),
    one_mul, abs_of_pos hqm, abs_of_pos (by linarith)]
  exact div_le_self (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hqm)) (by linarith)

/-- SEAM 2, STONE 4a — `lamTermL`'s family is summable (the A-family
dominates the magnitudes row by row). -/
theorem lamTermL_summable {t : ℝ} (ht : 0 < t) :
    Summable (fun m : ℕ => lamTermL m t) := by
  refine (Summable.of_nonneg_of_le ?_ ?_ (aFamily_summable ht)).of_norm
  · intro m; exact abs_nonneg _
  · intro m
    rw [Real.norm_eq_abs]
    exact lamTermL_abs_le ht m

/-- SEAM 2, STONE 4a — THE ATOM'S DOMINATION: the pair atom's magnitude
factors as `A m · B k` — `|lamInner| ≤ (m+1)·Q^(m+1)·Q^k`, the exponent
comparison `(m+1)+k ≤ (m+1)(k+1)` paying the cross-term. -/
theorem lamInner_abs_le {t : ℝ} (ht : 0 < t) (p : ℕ × ℕ) :
    |lamInner t p.1 p.2|
      ≤ ((p.1 + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * t) ^ (p.1 + 1)
        * Real.exp (-Real.pi * t) ^ p.2 := by
  have hqm : 0 < Real.exp (-Real.pi * ((p.1 + 1 : ℕ) : ℝ) * t) :=
    Real.exp_pos _
  have hQpos : 0 < Real.exp (-Real.pi * t) := exp_pi_t_pos ht
  have hQ1 : Real.exp (-Real.pi * t) ≤ 1 := le_of_lt (exp_pi_t_lt_one ht)
  have hexp : (p.1 + 1) + p.2 ≤ (p.1 + 1) * (p.2 + 1) := by
    have e1 : (p.1 + 1) * (p.2 + 1) = (p.1 * p.2 + p.1) + (p.2 + 1) := by
      rw [Nat.succ_mul, Nat.mul_succ]
    omega
  rw [lamInner_abs hqm p.2, exp_pi_t_m_pow, ← pow_mul]
  calc ((p.1 + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * t) ^ ((p.1 + 1) * (p.2 + 1))
      ≤ ((p.1 + 1 : ℕ) : ℝ)
        * Real.exp (-Real.pi * t) ^ ((p.1 + 1) + p.2) :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (le_of_lt hQpos) hQ1 hexp)
          (Nat.cast_nonneg _)
    _ = ((p.1 + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * t) ^ (p.1 + 1)
        * Real.exp (-Real.pi * t) ^ p.2 := by
        rw [pow_add]; ring

/-- SEAM 2, STONE 4a — the double family is absolutely summable (the
factorized domination, `Summable.mul_norm` + `of_nonneg_of_le` + `of_norm`). -/
theorem lamInner_pair_summable {t : ℝ} (ht : 0 < t) :
    Summable (fun p : ℕ × ℕ => lamInner t p.1 p.2) := by
  have hQpos : 0 < Real.exp (-Real.pi * t) := exp_pi_t_pos ht
  have hQle : (0:ℝ) ≤ Real.exp (-Real.pi * t) := le_of_lt hQpos
  have hA' : Summable fun m : ℕ => ((m + 1 : ℕ) : ℝ)
      * Real.exp (-Real.pi * t) ^ (m + 1) :=
    (aFamily_summable ht).congr (fun m => by rw [exp_pi_t_m_pow])
  have hfA : Summable fun m : ℕ => ‖((m + 1 : ℕ) : ℝ)
      * Real.exp (-Real.pi * t) ^ (m + 1)‖ :=
    hA'.congr (fun m => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (pow_nonneg hQle _))])
  have hB : Summable fun k : ℕ => Real.exp (-Real.pi * t) ^ k :=
    summable_geometric_of_lt_one hQle (exp_pi_t_lt_one ht)
  have hfB : Summable fun k : ℕ => ‖Real.exp (-Real.pi * t) ^ k‖ :=
    hB.congr (fun k => by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hQle _)])
  have hprod := Summable.mul_norm (f := fun m : ℕ => ((m + 1 : ℕ) : ℝ)
      * Real.exp (-Real.pi * t) ^ (m + 1)) (g := fun k : ℕ =>
      Real.exp (-Real.pi * t) ^ k) hfA hfB
  refine (Summable.of_nonneg_of_le ?_ ?_ hprod).of_norm
  · intro p; exact norm_nonneg _
  · intro p
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hQle _))
        (pow_nonneg hQle _))]
    exact lamInner_abs_le ht p

/-- SEAM 2, STONE 4a — THE M-FACE: the `lamTermL` series IS the flattened
double family (each row's geometric HasSum, then `Summable.tsum_prod'`). -/
theorem lamTermL_tsum_eq_tsum_lamInner {t : ℝ} (ht : 0 < t) :
    ∑' m : ℕ, lamTermL m t = ∑' p : ℕ × ℕ, lamInner t p.1 p.2 := by
  have h3 := Summable.tsum_prod' (lamInner_pair_summable ht)
    (fun m => lamInner_summable_k ht m)
  rw [h3]
  exact tsum_congr (fun m => (lamInner_hasSum ht m).tsum_eq.symm)

/-- SEAM 2, STONE 4a — THE SWAP: the `lamTermL` family's HasSum is the
product map's fiber book — `HasSum lamTermL (∑' N, divisorFiberSum t N)`,
the analytic-to-arithmetic exchange's left-to-right bank, the license
`HasSum.tsum_fiberwise` on the summable double family. -/
theorem lamTermL_hasSum_divisorFiberSum {t : ℝ} (ht : 0 < t) :
    HasSum (fun m : ℕ => lamTermL m t) (∑' N : ℕ, divisorFiberSum t N) := by
  have h1 : HasSum (fun m : ℕ => lamTermL m t)
      (∑' p : ℕ × ℕ, lamInner t p.1 p.2) := by
    have hs := (lamTermL_summable ht).hasSum
    rwa [lamTermL_tsum_eq_tsum_lamInner ht] at hs
  have hP : HasSum (fun p : ℕ × ℕ => lamInner t p.1 p.2)
      (∑' p : ℕ × ℕ, lamInner t p.1 p.2) :=
    (lamInner_pair_summable ht).hasSum
  have h2 := HasSum.tsum_fiberwise hP
    (fun p : ℕ × ℕ => (p.1 + 1) * (p.2 + 1))
  have h2' : HasSum (fun N : ℕ => divisorFiberSum t N)
      (∑' p : ℕ × ℕ, lamInner t p.1 p.2) := h2
  rw [h2'.tsum_eq]
  exact h1

/-! ## SEAM 3, R245 — THE TWO COEFFICIENT STONES AND THE REDUCTION

THE HONEST MAP (the arithmetic core in its most irreducible form): the
analytic side of the discharge is DONE below this line. The sphere slice is
the SIGNED COUNT (`(-1)^m · r4Count m · q^m`, STONE 5 — the fiber is finite,
so the subtype tsum is a finite sum of the sphere-uniform value); the
divisor fiber is the SIGNED DIVISOR SUM (`signedDivisorSum N · q^N`,
STONE 6 — the atom's tower form is constant on each product fiber); and
the assembly (STONE 7) consumes them coefficient-by-coefficient: GIVEN the
one arithmetic input `jacobiCountHyp` — Jacobi's four-square count, not in
Mathlib, the named mountain — `lambJacobi` follows, so W1's remaining debt
is EXACTLY that count theorem and nothing analytic. -/

/-- R245 — the norm-`m` fiber's `Fintype`, made global: every count and
slice below reads it through TC — one instance, one term, no ambiguity
between a local `haveI` and an explicit pass (`Fintype` is data: two
instances are two atoms, and `ring` cannot reunite them). -/
noncomputable instance (m : ℕ) :
    Fintype ↥((vecNorm ⁻¹' {m} : Set (ℤ × ℤ × ℤ × ℤ))) :=
  (sphere_finite m).fintype

/-- R245 — the unsigned four-square count: the lattice vectors of norm
`m` (the fiber of the norm map, finitely many by STONE 3). -/
noncomputable def r4Count (m : ℕ) : ℕ :=
  Fintype.card ↥((vecNorm ⁻¹' {m} : Set (ℤ × ℤ × ℤ × ℤ)))

/-- R245, STONE 5 — THE COUNT-SIDE COEFFICIENT: the norm-`m` sphere slice
is the signed count, `(-1)^m · r4Count m · q^m`. -/
theorem sphereSlice_eq_count {t : ℝ} {m : ℕ} (ht : 0 < t) :
    sphereSlice t m = (-1 : ℝ) ^ m * ((r4Count m : ℕ) : ℝ)
      * Real.exp (-Real.pi * t) ^ m := by
  unfold sphereSlice r4Count
  rw [tsum_fintype, Finset.sum_congr rfl (fun v _ => fam4_fiber_eq v ht),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-! ## R246, STONE 9 — THE UNPHASED REGROUP (the count-side face)

The same fiberwise license on the SIGN-FREE fourfold Gaussian: the
norm-fiber regroup of `thetaT ^ 4` in the exact currency the count
extraction (M4) consumes — `thetaT t ^ 4 = ∑' m, r4Count m · q^m` with
`q = exp (−πt)` — plus the origin's bookkeeping `r4Count 0 = 1`. Pure
bookkeeping on R245's summability rails (the `famZ`/`fam4` stones with
the phase stripped); no analysis, no sorry. -/

/-- R246, STONE 9 PREP — the unphased one-dimensional Gaussian family,
`exp (−πt·z²)`: the norm-side twin of `famZ`, the phase stripped. -/
noncomputable def gaussZ (t : ℝ) (z : ℤ) : ℝ :=
  Real.exp (-Real.pi * t * (z : ℝ) ^ 2)

theorem gaussZ_summable {t : ℝ} (ht : 0 < t) : Summable (gaussZ t) :=
  (thetaT_summable ht).congr (fun z => rfl)

theorem gaussZ_tsum {t : ℝ} (ht : 0 < t) :
    ∑' z : ℤ, gaussZ t z = thetaT t := by
  unfold thetaT gaussZ
  rfl

/-- R246, STONE 9 PREP — the fourfold unphased family on ℤ⁴ (the `fam4`
twin, the phase stripped). -/
noncomputable def gauss4 (t : ℝ) (v : ℤ × ℤ × ℤ × ℤ) : ℝ :=
  gaussZ t v.1 * gaussZ t v.2.1 * gaussZ t v.2.2.1 * gaussZ t v.2.2.2

private theorem gauss4_nest (t : ℝ) (v : ℤ × ℤ × ℤ × ℤ) :
    gauss4 t v
      = gaussZ t v.1 * (gaussZ t v.2.1 * (gaussZ t v.2.2.1 * gaussZ t v.2.2.2)) := by
  simp only [gauss4]
  ring

theorem gaussZ_norm {t : ℝ} (ht : 0 < t) :
    Summable fun z : ℤ => ‖gaussZ t z‖ := by
  refine (gaussZ_summable ht).congr ?_
  intro z
  simp only [gaussZ, Real.norm_eq_abs]
  exact (abs_of_nonneg (Real.exp_nonneg _)).symm

set_option maxHeartbeats 2000000 in
theorem gauss4_summable {t : ℝ} (ht : 0 < t) : Summable (gauss4 t) := by
  have hNZ : Summable fun z : ℤ => ‖gaussZ t z‖ := gaussZ_norm ht
  have h1 := hNZ.mul_norm hNZ
  have h2 := hNZ.mul_norm h1
  have h3 := hNZ.mul_norm h2
  exact h3.of_norm.congr (fun v => (gauss4_nest t v).symm)

set_option maxHeartbeats 2000000 in
/-- R246, STONE 9 PREP — THE UNPHASED PRODUCT THEOREM: `∑' v : ℤ⁴,
gauss4 t v = thetaT t ^ 4` (`fam4_tsum`'s twin, the phase stripped). -/
theorem gauss4_tsum {t : ℝ} (ht : 0 < t) :
    ∑' v : ℤ × ℤ × ℤ × ℤ, gauss4 t v = thetaT t ^ 4 := by
  have hNZ : Summable fun z : ℤ => ‖gaussZ t z‖ := gaussZ_norm ht
  have h1 := hNZ.mul_norm hNZ
  have h2 := hNZ.mul_norm h1
  have e1 := tsum_mul_tsum_of_summable_norm hNZ hNZ
  have e2 := tsum_mul_tsum_of_summable_norm hNZ h1
  have e3 := tsum_mul_tsum_of_summable_norm hNZ h2
  rw [tsum_congr (f := gauss4 t)
      (g := fun v : ℤ × ℤ × ℤ × ℤ =>
        gaussZ t v.1 * (gaussZ t v.2.1 * (gaussZ t v.2.2.1 * gaussZ t v.2.2.2)))
      (fun v => gauss4_nest t v)]
  rw [← e3, ← e2, ← e1, gaussZ_tsum ht]
  ring

/-- R246, STONE 9 PREP — the unphased fiber value: on the norm-`m` fiber
every vector carries the single weight `q ^ m` (STONE 3b's twin, the
phase stripped). -/
theorem gauss4_fiber_eq {t : ℝ} {m : ℕ}
    (v : ↥((vecNorm ⁻¹' {m} : Set (ℤ × ℤ × ℤ × ℤ)))) :
    gauss4 t (v : ℤ × ℤ × ℤ × ℤ) = Real.exp (-Real.pi * t) ^ m := by
  have hvm : vecNorm (v : ℤ × ℤ × ℤ × ℤ) = m :=
    Set.mem_singleton_iff.mp (Set.mem_preimage.mp v.2)
  have hz := vecNorm_cast_z (v : ℤ × ℤ × ℤ × ℤ)
  rw [hvm] at hz
  have hm : (v : ℤ × ℤ × ℤ × ℤ).1 * (v : ℤ × ℤ × ℤ × ℤ).1
      + (v : ℤ × ℤ × ℤ × ℤ).2.1 * (v : ℤ × ℤ × ℤ × ℤ).2.1
      + (v : ℤ × ℤ × ℤ × ℤ).2.2.1 * (v : ℤ × ℤ × ℤ × ℤ).2.2.1
      + (v : ℤ × ℤ × ℤ × ℤ).2.2.2 * (v : ℤ × ℤ × ℤ × ℤ).2.2.2
      = ((m : ℕ) : ℤ) := hz.symm
  have hexp : gauss4 t (v : ℤ × ℤ × ℤ × ℤ)
      = Real.exp (-Real.pi * t * ((v : ℤ × ℤ × ℤ × ℤ).1 * (v : ℤ × ℤ × ℤ × ℤ).1
      + (v : ℤ × ℤ × ℤ × ℤ).2.1 * (v : ℤ × ℤ × ℤ × ℤ).2.1
      + (v : ℤ × ℤ × ℤ × ℤ).2.2.1 * (v : ℤ × ℤ × ℤ × ℤ).2.2.1
      + (v : ℤ × ℤ × ℤ × ℤ).2.2.2 * (v : ℤ × ℤ × ℤ × ℤ).2.2.2 : ℤ) : ℝ) := by
    simp only [gauss4, gaussZ, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [hexp, hm]
  push_cast
  rw [Real.exp_mul_natCast]

/-- R246, STONE 9 PREP — the unphased norm-`m` slice (the `sphereSlice`
twin, the phase stripped). -/
noncomputable def countSlice (t : ℝ) (m : ℕ) : ℝ :=
  ∑' v : ↥((vecNorm ⁻¹' {m} : Set (ℤ × ℤ × ℤ × ℤ))),
    gauss4 t (v : ℤ × ℤ × ℤ × ℤ)

/-- R246, STONE 9a — THE COUNT-SIDE COEFFICIENT: the unphased norm-`m`
slice is the RAW count, `r4Count m · q^m` (STONE 5's twin, the sign
stripped). -/
theorem countSlice_eq {t : ℝ} {m : ℕ} :
    countSlice t m = ((r4Count m : ℕ) : ℝ) * Real.exp (-Real.pi * t) ^ m := by
  unfold countSlice r4Count
  rw [tsum_fintype, Finset.sum_congr rfl (fun v _ => gauss4_fiber_eq v),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- R246, STONE 9b — THE UNPHASED SPHERE REGROUP: `∑' m, countSlice t m =
thetaT t ^ 4` (STONE 3d's twin, the phase stripped). -/
theorem count_slice_hasSum {t : ℝ} (ht : 0 < t) :
    HasSum (fun m : ℕ => countSlice t m) (thetaT t ^ 4) := by
  have hF : HasSum (gauss4 t) (thetaT t ^ 4) := by
    have hs := (gauss4_summable ht).hasSum
    rwa [gauss4_tsum ht] at hs
  exact HasSum.tsum_fiberwise hF vecNorm

/-- R246, STONE 9 — THE COUNT-SIDE FACE OF THE DISCHARGE: the unphased
fourth power regrouped by norm fibers is the raw four-square count
series, `thetaT t ^ 4 = ∑' m, r4Count m · q^m`. The M4 coefficient
extraction consumes exactly this face; with STONE 5 it pins the signed
book and the count book to the same fibers. -/
theorem thetaT_pow4_eq_countSeries {t : ℝ} (ht : 0 < t) :
    thetaT t ^ 4
      = ∑' m : ℕ, ((r4Count m : ℕ) : ℝ) * Real.exp (-Real.pi * t) ^ m := by
  have h := (count_slice_hasSum ht).tsum_eq
  rw [← h]
  exact tsum_congr (f := countSlice t)
    (g := fun m : ℕ => ((r4Count m : ℕ) : ℝ) * Real.exp (-Real.pi * t) ^ m)
    (fun m => countSlice_eq)

/-- R246, STONE 9c — the origin's bookkeeping: the norm-zero fiber is
the origin alone, so the count book starts `r4Count 0 = 1`. -/
theorem r4Count_zero : r4Count 0 = 1 := by
  have hsub :
      ∀ v : ↥((vecNorm ⁻¹' {0} : Set (ℤ × ℤ × ℤ × ℤ))),
        (v : ℤ × ℤ × ℤ × ℤ) = ((0, 0, 0, 0) : ℤ × ℤ × ℤ × ℤ) := by
    intro v
    have hv : vecNorm (v : ℤ × ℤ × ℤ × ℤ) = 0 :=
      Set.mem_singleton_iff.mp (Set.mem_preimage.mp v.2)
    obtain ⟨p1, p2, p3, p4⟩ :=
      (vecNorm_eq_zero_iff (v : ℤ × ℤ × ℤ × ℤ)).mp hv
    exact Prod.ext p1 (Prod.ext p2 (Prod.ext p3 p4))
  haveI : Unique ↥((vecNorm ⁻¹' {0} : Set (ℤ × ℤ × ℤ × ℤ))) :=
    ⟨⟨⟨((0, 0, 0, 0) : ℤ × ℤ × ℤ × ℤ), by
        simp only [Set.mem_preimage, Set.mem_singleton_iff, vecNorm]
        rfl⟩⟩,
      fun v => Subtype.ext (hsub v)⟩
  unfold r4Count
  exact Fintype.card_unique

/-- R245 — the product map's fibers are finite: the divisor fiber
`{(m,k) : (m+1)(k+1) = N}` sits inside the box `[0,N]²`. -/
theorem prodFiber_finite (N : ℕ) :
    ((fun p : ℕ × ℕ => (p.1 + 1) * (p.2 + 1)) ⁻¹' {N} : Set (ℕ × ℕ)).Finite := by
  have hbox : (Set.Icc (0 : ℕ) N ×ˢ Set.Icc (0 : ℕ) N :
      Set (ℕ × ℕ)).Finite :=
    (Set.finite_Icc (0 : ℕ) N).prod (Set.finite_Icc (0 : ℕ) N)
  refine hbox.subset ?_
  intro p hp
  have he : (p.1 + 1) * (p.2 + 1) = N :=
    Set.mem_singleton_iff.mp (Set.mem_preimage.mp hp)
  have h1 : p.1 + 1 ≤ (p.1 + 1) * (p.2 + 1) :=
    Nat.le_mul_of_pos_right (p.1 + 1) (Nat.succ_pos p.2)
  have h2 : p.2 + 1 ≤ (p.1 + 1) * (p.2 + 1) :=
    Nat.le_mul_of_pos_left (p.2 + 1) (Nat.succ_pos p.1)
  simp only [Set.mem_prod, Set.mem_Icc]
  omega

/-- R245 — the signed divisor sum at `N`: the arithmetic coefficient of
the product-`N` fiber, `∑ (-1)^{m+k+1} (m+1)` over the divisor pairs —
`t`-free (the divisor-side face of Jacobi's count). -/
noncomputable def signedDivisorSum (N : ℕ) : ℝ :=
  ∑' p : ↥(((fun p : ℕ × ℕ => (p.1 + 1) * (p.2 + 1)) ⁻¹' {N} :
      Set (ℕ × ℕ))),
    (-1 : ℝ) ^ ((p : ℕ × ℕ).1 + (p : ℕ × ℕ).2 + 1)
      * (((p : ℕ × ℕ).1 + 1 : ℕ) : ℝ)

/-- R245, STONE 6 PREP — the atom's tower form on a product fiber: when
`(m+1)(k+1) = N` the atom is the single phase `(-1)^{m+k+1}·(m+1)·q^N`
(the exponent tower `q^{m+1}·q^{(m+1)k}` collapsing onto `q^N`). -/
theorem lamInner_fiber_eq {t : ℝ} {m k N : ℕ} (he : (m + 1) * (k + 1) = N) :
    lamInner t m k = (-1 : ℝ) ^ (m + k + 1) * (((m + 1 : ℕ) : ℝ))
      * Real.exp (-Real.pi * t) ^ N := by
  have hneg : (-Real.exp (-Real.pi * t) ^ (m + 1)) ^ k
      = (-1 : ℝ) ^ k * Real.exp (-Real.pi * t) ^ ((m + 1) * k) := by
    rw [← neg_one_mul, mul_pow, pow_mul]
  have hexp : Real.exp (-Real.pi * t) ^ (m + 1)
      * Real.exp (-Real.pi * t) ^ ((m + 1) * k)
      = Real.exp (-Real.pi * t) ^ N := by
    rw [← pow_add, show m + 1 + (m + 1) * k = N by rw [← he]; ring]
  have hsign : (-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ k
      = (-1 : ℝ) ^ (m + k + 1) := by
    rw [← pow_add, show m + 1 + k = m + k + 1 by omega]
  unfold lamInner
  rw [exp_pi_t_m_pow, hneg]
  calc (-1 : ℝ) ^ (m + 1) * (((m + 1 : ℕ) : ℝ))
        * (Real.exp (-Real.pi * t) ^ (m + 1)
          * ((-1 : ℝ) ^ k * Real.exp (-Real.pi * t) ^ ((m + 1) * k)))
      = (-1 : ℝ) ^ (m + 1) * (((m + 1 : ℕ) : ℝ))
        * ((-1 : ℝ) ^ k
          * (Real.exp (-Real.pi * t) ^ (m + 1)
            * Real.exp (-Real.pi * t) ^ ((m + 1) * k))) := by ring
    _ = (-1 : ℝ) ^ (m + 1) * (((m + 1 : ℕ) : ℝ))
        * ((-1 : ℝ) ^ k * Real.exp (-Real.pi * t) ^ N) := by rw [hexp]
    _ = (-1 : ℝ) ^ (m + k + 1) * (((m + 1 : ℕ) : ℝ)
        * Real.exp (-Real.pi * t) ^ N) := by
      rw [show (-1 : ℝ) ^ (m + 1) * (((m + 1 : ℕ) : ℝ))
          * ((-1 : ℝ) ^ k * Real.exp (-Real.pi * t) ^ N)
          = (-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ k
            * (((m + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * t) ^ N) by ring,
        hsign]
    _ = (-1 : ℝ) ^ (m + k + 1) * (((m + 1 : ℕ) : ℝ))
        * Real.exp (-Real.pi * t) ^ N := by ring

/-- R245, STONE 6 — THE DIVISOR-SIDE COEFFICIENT: each product-`N` fiber
of the swap carries the single phase, so the fiber tsum is the signed
divisor sum times `q^N`. -/
theorem divisorFiberSum_eq (t : ℝ) (N : ℕ) :
    divisorFiberSum t N = signedDivisorSum N * Real.exp (-Real.pi * t) ^ N := by
  haveI : Fintype ↥(((fun p : ℕ × ℕ => (p.1 + 1) * (p.2 + 1)) ⁻¹' {N} :
      Set (ℕ × ℕ))) := (prodFiber_finite N).fintype
  unfold divisorFiberSum signedDivisorSum
  rw [tsum_fintype, tsum_fintype]
  have helem : ∀ p : ↥(((fun p : ℕ × ℕ => (p.1 + 1) * (p.2 + 1)) ⁻¹' {N} :
      Set (ℕ × ℕ))), lamInner t (p : ℕ × ℕ).1 (p : ℕ × ℕ).2
      = (-1 : ℝ) ^ ((p : ℕ × ℕ).1 + (p : ℕ × ℕ).2 + 1)
        * (((p : ℕ × ℕ).1 + 1 : ℕ) : ℝ)
        * Real.exp (-Real.pi * t) ^ N := by
    intro p
    exact lamInner_fiber_eq
      (Set.mem_singleton_iff.mp (Set.mem_preimage.mp p.2))
  rw [Finset.sum_congr rfl (fun p _ => helem p), Finset.sum_mul]

/-- R245 — the `N = 0` divisor fiber is empty: no product of positives
is zero. -/
theorem divisorFiberSum_zero (t : ℝ) : divisorFiberSum t 0 = 0 := by
  have hempty : ∀ p : ℕ × ℕ, ((p.1 + 1) * (p.2 + 1)) ≠ 0 := by
    intro p h
    have h1 : 0 < (p.1 + 1) * (p.2 + 1) :=
      Nat.mul_pos (Nat.succ_pos p.1) (Nat.succ_pos p.2)
    omega
  haveI : Fintype ↥(((fun p : ℕ × ℕ => (p.1 + 1) * (p.2 + 1)) ⁻¹' {0} :
      Set (ℕ × ℕ))) := (prodFiber_finite 0).fintype
  haveI : IsEmpty ↥(((fun p : ℕ × ℕ => (p.1 + 1) * (p.2 + 1)) ⁻¹' {0} :
      Set (ℕ × ℕ))) :=
    ⟨fun p => hempty p (Set.mem_singleton_iff.mp (Set.mem_preimage.mp p.2))⟩
  unfold divisorFiberSum
  rw [tsum_fintype]
  simp

/-! ## R246, STONE 8 — THE DIVISOR-FORM BRIDGE (the arithmetic face)

The two books' arithmetic faces meet: the fiber-pair sum
`signedDivisorSum` transfers to the classical divisor book
`∑_{d ∣ N} (−1)^{d + N/d − 1}·d` (STONE 8a, the pair `(d, N/d)` ↔ the
divisor `d` bijection), and its sign collapses mod 4 to the textbook
form `(−1)^N · σ̃(N)` with `σ̃(N) = ∑_{d ∣ N, 4 ∤ d} d` (STONE 8b) —
Jacobi's own currency. STONE 8c restates the named mountain in that
currency. Pure Finset arithmetic; the count theorem itself stays named,
never claimed. -/

/-- R246, STONE 8 PREP — the two-parity sign toolkit: `(−1)^k` by the
parity of `k`. -/
theorem negOne_pow_of_even {k : ℕ} (hk : k % 2 = 0) : (-1 : ℝ) ^ k = 1 := by
  have h : k = 2 * (k / 2) := by omega
  rw [h, pow_mul, neg_one_sq, one_pow]

theorem negOne_pow_of_odd {k : ℕ} (hk : k % 2 = 1) : (-1 : ℝ) ^ k = -1 := by
  have h : k = 2 * (k / 2) + 1 := by omega
  rw [h, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]

/-- R246, STONE 8 PREP — the two-adic product law: a product is even iff
a factor is (2 prime). -/
theorem two_dvd_mul_iff {a b : ℕ} : 2 ∣ a * b ↔ 2 ∣ a ∨ 2 ∣ b :=
  Nat.prime_two.dvd_mul

theorem odd_of_dvd_of_odd {d N : ℕ} (hd : d ∣ N) (hN : ¬ 2 ∣ N) : ¬ 2 ∣ d := by
  intro h
  have hde : d * (N / d) = N := Nat.mul_div_cancel' hd
  have h2 : 2 ∣ N :=
    calc 2 ∣ d * (N / d) := two_dvd_mul_iff.mpr (Or.inl h)
      _ = N := hde
  exact hN h2

/-- R246 — the classical divisor face of Jacobi's count:
`σ̃(N) = ∑_{d ∣ N, 4 ∤ d} d`, the textbook's own book. -/
def sigmaTilde (N : ℕ) : ℕ :=
  ∑ d ∈ Nat.divisors N, if 4 ∣ d then 0 else d

/-- R246, STONE 8a — THE PAIR-DIVISOR TRANSFER: the fiber-pair book
equals the classical divisor book, `signedDivisorSum N =
∑_{d ∣ N} (−1)^{d + N/d − 1}·d` (each pair `(d, N/d)` ↦ its first
coordinate). -/
theorem signedDivisorSum_eq_divisors (hN : 0 < N) :
    signedDivisorSum N = ∑ d ∈ Nat.divisors N,
      (-1 : ℝ) ^ (d + N / d - 1) * ((d : ℕ) : ℝ) := by
  haveI : Fintype ↥(((fun p : ℕ × ℕ => (p.1 + 1) * (p.2 + 1)) ⁻¹' {N} :
      Set (ℕ × ℕ))) := (prodFiber_finite N).fintype
  unfold signedDivisorSum
  rw [tsum_fintype]
  have hpair : ∀ p : ↥(((fun p : ℕ × ℕ => (p.1 + 1) * (p.2 + 1)) ⁻¹' {N} :
      Set (ℕ × ℕ))), ((p : ℕ × ℕ).1 + 1) * ((p : ℕ × ℕ).2 + 1) = N :=
    fun p => Set.mem_singleton_iff.mp (Set.mem_preimage.mp p.2)
  have hdiv : ∀ p : ↥(((fun p : ℕ × ℕ => (p.1 + 1) * (p.2 + 1)) ⁻¹' {N} :
      Set (ℕ × ℕ))), N / ((p : ℕ × ℕ).1 + 1) = (p : ℕ × ℕ).2 + 1 := by
    intro p
    exact Nat.div_eq_of_eq_mul_left (Nat.succ_pos (p : ℕ × ℕ).1)
      ((hpair p).symm.trans (Nat.mul_comm ((p : ℕ × ℕ).1 + 1)
        ((p : ℕ × ℕ).2 + 1)))
  refine Finset.sum_bij (fun p _ => ((p : ℕ × ℕ).1 + 1)) ?_ ?_ ?_ ?_
  · intro p _
    exact Nat.mem_divisors.mpr ⟨⟨(p : ℕ × ℕ).2 + 1, (hpair p).symm⟩, ne_of_gt hN⟩
  · intro p₁ _ p₂ _ hp
    have e1 := hpair p₁
    have e2 := hpair p₂
    rw [← hp] at e2
    have hc : (p₁ : ℕ × ℕ).2 + 1 = (p₂ : ℕ × ℕ).2 + 1 :=
      Nat.eq_of_mul_eq_mul_left (Nat.succ_pos (p₁ : ℕ × ℕ).1) (by rw [e1, e2])
    exact Subtype.ext (Prod.ext (by omega) (by omega))
  · intro d hd
    have hem := Nat.mem_divisors.mp hd
    have hdvd : d ∣ N := hem.1
    have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
    have hdle : d ≤ N := Nat.le_of_dvd hN hdvd
    have hndpos : 0 < N / d := Nat.div_pos hdle hdpos
    have hnd : d * (N / d) = N := Nat.mul_div_cancel' hdvd
    have hpair' : (d - 1 + 1) * (N / d - 1 + 1) = N := by
      have h1 : d - 1 + 1 = d := by omega
      have h2 : N / d - 1 + 1 = N / d := by omega
      rw [h1, h2]
      exact hnd
    refine ⟨⟨(d - 1, N / d - 1),
      Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr hpair')⟩, Finset.mem_univ _, ?_⟩
    show (d - 1) + 1 = d
    omega
  · intro p _
    have h1 := hdiv p
    have h2 : ((p : ℕ × ℕ).1 + 1) + N / ((p : ℕ × ℕ).1 + 1) - 1
        = (p : ℕ × ℕ).1 + (p : ℕ × ℕ).2 + 1 := by
      rw [h1]
      omega
    rw [h2]

/-- R246, STONE 8 PREP — the both-even divisor book: divisors `d` of `N`
with `d` and `N / d` both even are exactly `2·e` for `e ∣ N/4`. -/
theorem bothEvenSum_eq {N : ℕ} (hdvd4 : 4 ∣ N) :
    ∑ d ∈ (Nat.divisors N).filter (fun d => 2 ∣ d ∧ 2 ∣ N / d), ((d : ℕ) : ℝ)
      = 2 * ∑ e ∈ Nat.divisors (N / 4), ((e : ℕ) : ℝ) := by
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun d _ => d / 2) ?_ ?_ ?_ ?_
  · intro d hd
    have hem := Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1
    have hd2 : 2 ∣ d := (Finset.mem_filter.mp hd).2.1
    have hmid : 2 ∣ N / d := (Finset.mem_filter.mp hd).2.2
    have hde : d * (N / d) = N := Nat.mul_div_cancel' hem.1
    have hd' : d = 2 * (d / 2) := by omega
    have hm' : N / d = 2 * ((N / d) / 2) := by omega
    have hN4 : 4 * ((d / 2) * ((N / d) / 2)) = N := by
      have hstep : 4 * ((d / 2) * ((N / d) / 2))
          = (2 * (d / 2)) * (2 * ((N / d) / 2)) := by ring
      rw [hstep, ← hd', ← hm']
      exact hde
    have hdiv4 : N / 4 = (d / 2) * ((N / d) / 2) :=
      Nat.div_eq_of_eq_mul_left (by norm_num)
        ((hN4.symm).trans (Nat.mul_comm 4 ((d / 2) * ((N / d) / 2))))
    have hq : 0 < N / 4 := by omega
    exact Nat.mem_divisors.mpr ⟨⟨(N / d) / 2, hdiv4⟩, ne_of_gt hq⟩
  · intro d₁ hd₁ d₂ hd₂ h
    have ha : 2 ∣ d₁ := (Finset.mem_filter.mp hd₁).2.1
    have hb : 2 ∣ d₂ := (Finset.mem_filter.mp hd₂).2.1
    omega
  · intro e he
    have hem := Nat.mem_divisors.mp he
    have hNne : N ≠ 0 := by omega
    have hm : e * ((N / 4) / e) = N / 4 := Nat.mul_div_cancel' hem.1
    have hN : 4 * (N / 4) = N := Nat.mul_div_cancel' hdvd4
    have hepos : 0 < e := Nat.pos_of_mem_divisors he
    have hfull : (2 * e) * (2 * ((N / 4) / e)) = N := by
      have hstep : (2 * e) * (2 * ((N / 4) / e))
          = 4 * (e * ((N / 4) / e)) := by ring
      rw [hstep, hm]
      exact hN
    have hdvd : (2 * e) ∣ N := ⟨2 * ((N / 4) / e), hfull.symm⟩
    have hnd : N / (2 * e) = 2 * ((N / 4) / e) :=
      Nat.div_eq_of_eq_mul_left (mul_pos (by norm_num) hepos)
        ((hfull.symm).trans (Nat.mul_comm (2 * e) (2 * ((N / 4) / e))))
    refine ⟨2 * e, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hNne⟩,
      ⟨dvd_mul_right 2 e, by rw [hnd]; exact dvd_mul_right 2 _⟩⟩, ?_⟩
    omega
  · intro d hd
    have hd2 : 2 ∣ d := (Finset.mem_filter.mp hd).2.1
    have hd' : d = 2 * (d / 2) := by omega
    exact_mod_cast hd'

/-- R246, STONE 8 PREP — the four-divisor book: divisors `d` of `N` with
`4 ∣ d` are exactly `4·e` for `e ∣ N/4`. -/
theorem fourDvdSum_eq {N : ℕ} (hdvd4 : 4 ∣ N) :
    ∑ d ∈ (Nat.divisors N).filter (fun d => 4 ∣ d), ((d : ℕ) : ℝ)
      = 4 * ∑ e ∈ Nat.divisors (N / 4), ((e : ℕ) : ℝ) := by
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun d _ => d / 4) ?_ ?_ ?_ ?_
  · intro d hd
    have hem := Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1
    have hd4 : 4 ∣ d := (Finset.mem_filter.mp hd).2
    have hde : d * (N / d) = N := Nat.mul_div_cancel' hem.1
    have hd' : d = 4 * (d / 4) := by omega
    have hN4 : 4 * ((d / 4) * (N / d)) = N := by
      have hstep : 4 * ((d / 4) * (N / d))
          = (4 * (d / 4)) * (N / d) := by ring
      rw [hstep, ← hd']
      exact hde
    have hdiv4 : N / 4 = (d / 4) * (N / d) :=
      Nat.div_eq_of_eq_mul_left (by norm_num)
        ((hN4.symm).trans (Nat.mul_comm 4 ((d / 4) * (N / d))))
    have hq : 0 < N / 4 := by omega
    exact Nat.mem_divisors.mpr ⟨⟨N / d, hdiv4⟩, ne_of_gt hq⟩
  · intro d₁ hd₁ d₂ hd₂ h
    have ha : 4 ∣ d₁ := (Finset.mem_filter.mp hd₁).2
    have hb : 4 ∣ d₂ := (Finset.mem_filter.mp hd₂).2
    omega
  · intro e he
    have hem := Nat.mem_divisors.mp he
    have hNne : N ≠ 0 := by omega
    have hm : e * ((N / 4) / e) = N / 4 := Nat.mul_div_cancel' hem.1
    have hN : 4 * (N / 4) = N := Nat.mul_div_cancel' hdvd4
    have hepos : 0 < e := Nat.pos_of_mem_divisors he
    have hfull : (4 * e) * ((N / 4) / e) = N := by
      have hstep : (4 * e) * ((N / 4) / e)
          = 4 * (e * ((N / 4) / e)) := by ring
      rw [hstep, hm]
      exact hN
    have hdvd : (4 * e) ∣ N := ⟨(N / 4) / e, hfull.symm⟩
    have hnd : N / (4 * e) = (N / 4) / e :=
      Nat.div_eq_of_eq_mul_left (mul_pos (by norm_num) hepos)
        ((hfull.symm).trans (Nat.mul_comm (4 * e) ((N / 4) / e)))
    refine ⟨4 * e, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hNne⟩,
      dvd_mul_right 4 e⟩, ?_⟩
    omega
  · intro d hd
    have hd4 : 4 ∣ d := (Finset.mem_filter.mp hd).2
    have hd' : d = 4 * (d / 4) := by omega
    exact_mod_cast hd'

/-- R246, STONE 8 PREP — the survivor book in the open: σ̃(N) as the
whole divisor book minus the four-divisor book. -/
theorem sigmaTilde_eq (N : ℕ) :
    ((sigmaTilde N : ℕ) : ℝ)
      = (∑ d ∈ Nat.divisors N, ((d : ℕ) : ℝ))
        - ∑ d ∈ (Nat.divisors N).filter (fun d => 4 ∣ d), ((d : ℕ) : ℝ) := by
  have key : ∀ d ∈ Nat.divisors N,
      (((if 4 ∣ d then 0 else d : ℕ) : ℝ)
        = ((d : ℕ) : ℝ) - (if 4 ∣ d then ((d : ℕ) : ℝ) else 0)) := by
    intro d _
    by_cases h : 4 ∣ d
    · simp [h]
    · simp [h]
  unfold sigmaTilde
  rw [Nat.cast_sum, Finset.sum_congr rfl (fun d hd => key d hd),
    Finset.sum_sub_distrib, ← Finset.sum_filter]

/-- R246, STONE 8b — THE MOD-4 COLLAPSE: the divisor book's sign is
`N`'s own parity and its survivors are the `4 ∤ d` book:
`signedDivisorSum N = (−1)^N · σ̃(N)` for `N > 0`. -/
theorem signedDivisorSum_eq_signed (hN : 0 < N) :
    signedDivisorSum N = (-1 : ℝ) ^ N * ((sigmaTilde N : ℕ) : ℝ) := by
  rw [signedDivisorSum_eq_divisors hN]
  have hmod : N % 4 = 0 ∨ N % 4 = 1 ∨ N % 4 = 2 ∨ N % 4 = 3 := by omega
  rcases hmod with h | h | h | h
  · -- CASE 0: N ≡ 0 (mod 4)
    have hdvd4 : 4 ∣ N := Nat.dvd_of_mod_eq_zero h
    have key : ∀ d ∈ Nat.divisors N,
        (-1 : ℝ) ^ (d + N / d - 1) * ((d : ℕ) : ℝ)
          = ((d : ℕ) : ℝ)
            - (if (2 ∣ d ∧ 2 ∣ N / d) then (2 * ((d : ℕ) : ℝ)) else 0) := by
      intro d hd
      have hem := Nat.mem_divisors.mp hd
      have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
      have hde : d * (N / d) = N := Nat.mul_div_cancel' hem.1
      have hdle : d ≤ N := Nat.le_of_dvd hN hem.1
      have hdge : 0 < N / d := Nat.div_pos hdle hdpos
      by_cases hd2 : 2 ∣ d
      · by_cases hn2 : 2 ∣ N / d
        · have hdp0 : d % 2 = 0 := Nat.mod_eq_zero_of_dvd hd2
          have hndp0 : (N / d) % 2 = 0 := Nat.mod_eq_zero_of_dvd hn2
          have hsign : (d + N / d - 1) % 2 = 1 := by omega
          rw [negOne_pow_of_odd hsign]
          simp only [hd2, hn2, and_true, ite_true]
          ring
        · have hsign : (d + N / d - 1) % 2 = 0 := by omega
          rw [negOne_pow_of_even hsign]
          simp only [hd2, hn2, and_false, ite_false]
          ring
      · have hn2 : 2 ∣ N / d := by
          have h2N : 2 ∣ N := dvd_trans (show 2 ∣ 4 by norm_num) hdvd4
          rw [← hde] at h2N
          rcases (two_dvd_mul_iff).mp h2N with h' | h'
          · exact absurd h' hd2
          · exact h'
        have hsign : (d + N / d - 1) % 2 = 0 := by omega
        rw [negOne_pow_of_even hsign]
        simp only [hd2, false_and, ite_false]
        ring
    rw [Finset.sum_congr rfl (fun d hd => key d hd), Finset.sum_sub_distrib,
      ← Finset.sum_filter, ← Finset.mul_sum, bothEvenSum_eq hdvd4]
    have hNe : (-1 : ℝ) ^ N = 1 := negOne_pow_of_even (by omega)
    rw [hNe, one_mul, sigmaTilde_eq, fourDvdSum_eq hdvd4]
    linarith
  · -- CASE 1: N odd
    have hoddN : ¬ 2 ∣ N := by omega
    have key : ∀ d ∈ Nat.divisors N,
        (-1 : ℝ) ^ (d + N / d - 1) * ((d : ℕ) : ℝ) = -((d : ℕ) : ℝ) := by
      intro d hd
      have hem := Nat.mem_divisors.mp hd
      have hodd_d : ¬ 2 ∣ d := odd_of_dvd_of_odd hem.1 hoddN
      have hodd_nd : ¬ 2 ∣ N / d := by
        intro hnd
        have hde : d * (N / d) = N := Nat.mul_div_cancel' hem.1
        have h2N : 2 ∣ N := by
          rw [← hde]; exact (two_dvd_mul_iff.mpr (Or.inr hnd))
        exact hoddN h2N
      have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
      have hdle : d ≤ N := Nat.le_of_dvd hN hem.1
      have hdge : 0 < N / d := Nat.div_pos hdle hdpos
      have hdp : d % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one d with h | h
        · exact absurd (Nat.dvd_of_mod_eq_zero h) hodd_d
        · exact h
      have hndp : (N / d) % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one (N / d) with h | h
        · exact absurd (Nat.dvd_of_mod_eq_zero h) hodd_nd
        · exact h
      have hsign : (d + N / d - 1) % 2 = 1 := by omega
      rw [negOne_pow_of_odd hsign, neg_one_mul]
    rw [Finset.sum_congr rfl (fun d hd => key d hd), Finset.sum_neg_distrib]
    have hN4 : ¬ 4 ∣ N := by omega
    have hst : ((sigmaTilde N : ℕ) : ℝ)
        = ∑ d ∈ Nat.divisors N, ((d : ℕ) : ℝ) := by
      rw [sigmaTilde_eq]
      have hempty : (Nat.divisors N).filter (fun d => 4 ∣ d) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro d hd h4d
        exact hN4 (dvd_trans h4d (Nat.mem_divisors.mp hd).1)
      rw [hempty, Finset.sum_empty, sub_zero]
    have hNe : (-1 : ℝ) ^ N = -1 := negOne_pow_of_odd (by omega)
    rw [hNe, hst]
    ring
  · -- CASE 2: N ≡ 2 (mod 4)
    have hN4 : ¬ 4 ∣ N := by omega
    have key : ∀ d ∈ Nat.divisors N,
        (-1 : ℝ) ^ (d + N / d - 1) * ((d : ℕ) : ℝ) = ((d : ℕ) : ℝ) := by
      intro d hd
      have hem := Nat.mem_divisors.mp hd
      have hde : d * (N / d) = N := Nat.mul_div_cancel' hem.1
      by_cases hd2 : 2 ∣ d
      · have hodd_nd : ¬ 2 ∣ N / d := by
          intro hnd
          have hd' : d = 2 * (d / 2) := by omega
          have hnd' : N / d = 2 * ((N / d) / 2) := by omega
          refine hN4 ⟨(d / 2) * ((N / d) / 2), ?_⟩
          have hstep : 4 * ((d / 2) * ((N / d) / 2))
              = (2 * (d / 2)) * (2 * ((N / d) / 2)) := by
            ring
          rw [hstep, ← hd', ← hnd']
          exact hde.symm
        have hsign : (d + N / d - 1) % 2 = 0 := by omega
        rw [negOne_pow_of_even hsign, one_mul]
      · have hnd : 2 ∣ N / d := by
          have h2N : 2 ∣ N := by omega
          rw [← hde] at h2N
          rcases (two_dvd_mul_iff).mp h2N with h' | h'
          · exact absurd h' hd2
          · exact h'
        have hsign : (d + N / d - 1) % 2 = 0 := by omega
        rw [negOne_pow_of_even hsign, one_mul]
    rw [Finset.sum_congr rfl (fun d hd => key d hd)]
    have hst : ((sigmaTilde N : ℕ) : ℝ)
        = ∑ d ∈ Nat.divisors N, ((d : ℕ) : ℝ) := by
      rw [sigmaTilde_eq]
      have hempty : (Nat.divisors N).filter (fun d => 4 ∣ d) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro d hd h4d
        exact hN4 (dvd_trans h4d (Nat.mem_divisors.mp hd).1)
      rw [hempty, Finset.sum_empty, sub_zero]
    have hNe : (-1 : ℝ) ^ N = 1 := negOne_pow_of_even (by omega)
    rw [hNe, hst, one_mul]
  · -- CASE 3: N odd (the mirror of case 1)
    have hoddN : ¬ 2 ∣ N := by omega
    have key : ∀ d ∈ Nat.divisors N,
        (-1 : ℝ) ^ (d + N / d - 1) * ((d : ℕ) : ℝ) = -((d : ℕ) : ℝ) := by
      intro d hd
      have hem := Nat.mem_divisors.mp hd
      have hodd_d : ¬ 2 ∣ d := odd_of_dvd_of_odd hem.1 hoddN
      have hodd_nd : ¬ 2 ∣ N / d := by
        intro hnd
        have hde : d * (N / d) = N := Nat.mul_div_cancel' hem.1
        have h2N : 2 ∣ N := by
          rw [← hde]; exact (two_dvd_mul_iff.mpr (Or.inr hnd))
        exact hoddN h2N
      have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
      have hdle : d ≤ N := Nat.le_of_dvd hN hem.1
      have hdge : 0 < N / d := Nat.div_pos hdle hdpos
      have hdp : d % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one d with h | h
        · exact absurd (Nat.dvd_of_mod_eq_zero h) hodd_d
        · exact h
      have hndp : (N / d) % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one (N / d) with h | h
        · exact absurd (Nat.dvd_of_mod_eq_zero h) hodd_nd
        · exact h
      have hsign : (d + N / d - 1) % 2 = 1 := by omega
      rw [negOne_pow_of_odd hsign, neg_one_mul]
    rw [Finset.sum_congr rfl (fun d hd => key d hd), Finset.sum_neg_distrib]
    have hN4 : ¬ 4 ∣ N := by omega
    have hst : ((sigmaTilde N : ℕ) : ℝ)
        = ∑ d ∈ Nat.divisors N, ((d : ℕ) : ℝ) := by
      rw [sigmaTilde_eq]
      have hempty : (Nat.divisors N).filter (fun d => 4 ∣ d) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro d hd h4d
        exact hN4 (dvd_trans h4d (Nat.mem_divisors.mp hd).1)
      rw [hempty, Finset.sum_empty, sub_zero]
    have hNe : (-1 : ℝ) ^ N = -1 := negOne_pow_of_odd (by omega)
    rw [hNe, hst]
    ring

/-- R245 — THE NAMED MOUNTAIN (the arithmetic core, stated in the two
coefficient stones' exact terms): Jacobi's four-square count — the signed
sphere count at `m+1` equals eight times the signed divisor sum at `m+1`,
for every `m`. CLASSICALLY this is `r₄(m+1) = 8·∑_{d ∣ m+1, 4 ∤ d} d` (the
m = 1..4 anchors of STONE 2's regression rows are its first instances);
NOT IN MATHLIB, the honest remaining mountain — the numeric
pre-attestation watched it converge on the whole grid. -/
def jacobiCountHyp : Prop :=
  ∀ m : ℕ, (-1 : ℝ) ^ (m + 1) * ((r4Count (m + 1) : ℕ) : ℝ)
    = 8 * signedDivisorSum (m + 1)

/-- R246, STONE 8c — THE MOUNTAIN IN ITS CLASSICAL DRESS: the named
hypothesis `jacobiCountHyp` is classically
`r₄(m+1) = 8·σ̃(m+1)` — Jacobi's four-square identity in the
textbook's own currency. -/
theorem jacobiCountHyp_iff_classical :
    jacobiCountHyp
      ↔ ∀ m : ℕ, ((r4Count (m + 1) : ℕ) : ℝ)
        = 8 * ((sigmaTilde (m + 1) : ℕ) : ℝ) := by
  constructor
  · intro hjc m
    have hjc' : ∀ k : ℕ, (-1 : ℝ) ^ (k + 1) * ((r4Count (k + 1) : ℕ) : ℝ)
        = 8 * signedDivisorSum (k + 1) := hjc
    have h := hjc' m
    rw [signedDivisorSum_eq_signed (Nat.succ_pos m)] at h
    have h8 : 8 * ((-1 : ℝ) ^ (m + 1) * ((sigmaTilde (m + 1) : ℕ) : ℝ))
        = (-1 : ℝ) ^ (m + 1) * (8 * ((sigmaTilde (m + 1) : ℕ) : ℝ)) := by
      ring
    rw [h8] at h
    have hp : (-1 : ℝ) ^ (m + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    exact mul_left_cancel₀ hp h
  · intro hcl
    unfold jacobiCountHyp
    intro m
    have h := hcl m
    rw [signedDivisorSum_eq_signed (Nat.succ_pos m)]
    have h8 : 8 * ((-1 : ℝ) ^ (m + 1) * ((sigmaTilde (m + 1) : ℕ) : ℝ))
        = (-1 : ℝ) ^ (m + 1) * (8 * ((sigmaTilde (m + 1) : ℕ) : ℝ)) := by
      ring
    rw [h8, ← h]

/-- R245, STONE 7 — THE REDUCTION (the analytic side closed): GIVEN the
count identity, W2-A's discharge follows — the sphere book and the divisor
book match coefficient-by-coefficient through STONES 5 and 6, the origin's
constant-1 fiber peeled on the sphere side and the empty `N = 0` fiber on
the divisor side. Everything below the count identity is machine-paid;
W1's remaining debt is EXACTLY `jacobiCountHyp`. -/
theorem lambJacobi_of_jacobiCount (hjc : jacobiCountHyp) {t : ℝ} (ht : 0 < t) :
    HasSum (fun m : ℕ => lamTermL m t) ((thetaFour t ^ 4 - 1) / 8) := by
  have h3d : HasSum (fun m : ℕ => sphereSlice t m) (thetaFour t ^ 4) :=
    sphere_slice_hasSum ht
  have hsplit := Summable.sum_add_tsum_nat_add 1 h3d.summable
  have hr : ∑ i ∈ Finset.range 1, sphereSlice t i = sphereSlice t 0 := by simp
  rw [hr, sphereSlice_zero] at hsplit
  have hteq : ∑' n : ℕ, sphereSlice t (n + 1) = thetaFour t ^ 4 - 1 := by
    rw [h3d.tsum_eq] at hsplit
    rw [← hsplit]
    ring
  have hS : HasSum (fun n : ℕ => sphereSlice t (n + 1))
      (thetaFour t ^ 4 - 1) := by
    have hsum : Summable (fun n : ℕ => sphereSlice t (n + 1)) :=
      (summable_nat_add_iff 1).mpr h3d.summable
    have h0 := hsum.hasSum
    rw [hteq] at h0
    exact h0
  have hD1 : HasSum (fun n : ℕ => divisorFiberSum t (n + 1))
      ((thetaFour t ^ 4 - 1) / 8) := by
    have h0 : HasSum (fun n : ℕ => sphereSlice t (n + 1) / 8)
        ((thetaFour t ^ 4 - 1) / 8) := hS.div_const 8
    have heq : (fun n : ℕ => divisorFiberSum t (n + 1))
        = (fun n : ℕ => sphereSlice t (n + 1) / 8) := by
      funext n
      rw [divisorFiberSum_eq, sphereSlice_eq_count ht, hjc n]
      field_simp
    rw [← heq] at h0
    exact h0
  have hsD : Summable (fun N : ℕ => divisorFiberSum t N) :=
    (summable_nat_add_iff 1).mp hD1.summable
  have hsplitD := Summable.sum_add_tsum_nat_add 1 hsD
  have hrD : ∑ i ∈ Finset.range 1, divisorFiberSum t i
      = divisorFiberSum t 0 := by simp
  rw [hrD, divisorFiberSum_zero, zero_add] at hsplitD
  have hDfull : HasSum (fun N : ℕ => divisorFiberSum t N)
      ((thetaFour t ^ 4 - 1) / 8) := by
    have h0 := hsD.hasSum
    rw [← hsplitD, hD1.tsum_eq] at h0
    exact h0
  have hL := lamTermL_hasSum_divisorFiberSum ht
  rw [hDfull.tsum_eq] at hL
  exact hL

/-! ## R246, STONE 10 — M4: THE COEFFICIENT-EXTRACTION MACHINE

THE IRREDUCIBLE REDUCTION (the honest map, completed this window): the
analytic side of W2-A is green end-to-end (SEAMS 1-2, STONES 3-7, and the
R246 count-window STONES 8-9). What remains between the discharge and
Jacobi's raw count is exactly one machine: M4, the coefficient
extraction - a q-series in `exp (-pi*t) ^ (m+1)` that vanishes for EVERY
`t > 0` has zero coefficients, provided the coefficients grow at most
polynomially. With M4 green, `lambJacobi` and `jacobiCountHyp` are
EQUIVALENT (the iff-bridge of STONE 12): W1's remaining W2-A debt is
stated in its most irreducible form, `r4(N) = 8 * sdt(N)` - pure
arithmetic, zero analysis. The proof is elementary and self-contained:
the growth bound `k^4 <= 5^k` turns the vanishing tail into an explicit
geometric comparison; no eps-K machinery is needed. -/

/-- R246, STONE 10 PREP - the geometric-polynomial summability: the
`(m+1)^4 * q^(m+1)` comparison family is summable for every `t > 0`
(Mathlib's polynomial-times-geometric test on the shifted index). -/
theorem powFamily_summable {t : ℝ} (ht : 0 < t) :
    Summable fun m : ℕ => (((m + 1 : ℕ) : ℝ) ^ 4
      * Real.exp (-Real.pi * t) ^ (m + 1)) := by
  have hQpos : 0 < Real.exp (-Real.pi * t) := exp_pi_t_pos ht
  have hQ1 : Real.exp (-Real.pi * t) < 1 := exp_pi_t_lt_one ht
  have h0 := summable_pow_mul_geometric_of_norm_lt_one 4
    (by rw [Real.norm_eq_abs, abs_of_pos hQpos]; exact hQ1)
  exact (summable_nat_add_iff 1).mpr h0

/-- R246, STONE 10 PREP - the polynomial-vs-geometric growth bridge:
`k^4 <= 5^k` for every natural `k` (three base cases, then the exact
certificate `4k^4-4k^3-6k^2-4k-1 = (k-3)(4k^3+8k^2+18k+50)+149` for
`k >= 3`, every piece nonnegative by `mul_nonneg` + `positivity`). -/
theorem pow4_le (k : ℕ) : (((k : ℕ) : ℝ) ^ 4) ≤ (((5 : ℕ) : ℝ) ^ ((k : ℕ))) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      by_cases hk3 : k < 3
      · interval_cases k
        · norm_num
        · norm_num
        · norm_num
      · have hk3' : 3 ≤ k := by omega
        have hx : (3 : ℝ) ≤ ((k : ℕ) : ℝ) := by exact_mod_cast hk3'
        have hCert : 4 * ((k : ℕ) : ℝ) ^ 4 - 4 * ((k : ℕ) : ℝ) ^ 3
            - 6 * ((k : ℕ) : ℝ) ^ 2 - 4 * ((k : ℕ) : ℝ) - 1
            = (((k : ℕ) : ℝ) - 3)
              * (4 * ((k : ℕ) : ℝ) ^ 3 + 8 * ((k : ℕ) : ℝ) ^ 2
                + 18 * ((k : ℕ) : ℝ) + 50) + 149 := by ring
        have hT1 : (0 : ℝ) ≤ ((k : ℕ) : ℝ) - 3 := by linarith
        have hT2 : (0 : ℝ) ≤ 4 * ((k : ℕ) : ℝ) ^ 3
            + 8 * ((k : ℕ) : ℝ) ^ 2 + 18 * ((k : ℕ) : ℝ) + 50 := by positivity
        have hT : (0 : ℝ) ≤ (((k : ℕ) : ℝ) - 3)
            * (4 * ((k : ℕ) : ℝ) ^ 3 + 8 * ((k : ℕ) : ℝ) ^ 2
              + 18 * ((k : ℕ) : ℝ) + 50) + 149 := by
          have hMul := mul_nonneg hT1 hT2
          linarith
        have hPos : (0 : ℝ) ≤ 4 * ((k : ℕ) : ℝ) ^ 4
            - 4 * ((k : ℕ) : ℝ) ^ 3 - 6 * ((k : ℕ) : ℝ) ^ 2
            - 4 * ((k : ℕ) : ℝ) - 1 := by linarith [hT, hCert]
        have hr : (((k + 1 : ℕ) : ℝ) ^ 4) ≤ 5 * (((k : ℕ) : ℝ) ^ 4) := by
          have hE : ((k + 1 : ℕ) : ℝ) ^ 4
              = ((k : ℕ) : ℝ) ^ 4 + 4 * ((k : ℕ) : ℝ) ^ 3
              + 6 * ((k : ℕ) : ℝ) ^ 2 + 4 * ((k : ℕ) : ℝ) + 1 := by
            rw [Nat.cast_succ]
            ring
          rw [hE]
          linarith [hPos]
        have h5 : 5 * (((k : ℕ) : ℝ) ^ 4) ≤ 5 * (((5 : ℕ) : ℝ) ^ ((k : ℕ))) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
        have hEq : ((5 : ℕ) : ℝ) ^ k * ((5 : ℕ) : ℝ)
            = 5 * ((5 : ℕ) : ℝ) ^ k := by
          push_cast
          ring
        rw [show ((5 : ℕ) : ℝ) ^ (k + 1)
            = ((5 : ℕ) : ℝ) ^ k * ((5 : ℕ) : ℝ) from pow_succ _ _,
          hEq]
        linarith

/-- R246, STONE 10 PREP - the small-q witness: for every positive `c`
there is a positive `t` with `exp (-pi*t) < c` (the witness is built
from the logarithm: `exp (log w + log 10) = w * 10 > 1/c`). -/
theorem exists_exp_pi_lt {c : ℝ} (hc : 0 < c) :
    ∃ t : ℝ, 0 < t ∧ Real.exp (-Real.pi * t) < c := by
  have hPos : (0 : ℝ) < 1 / c := div_pos (by norm_num) hc
  have hw1 : (1 : ℝ) < 1 + 1 / c := by linarith
  have hw : (0 : ℝ) < 1 + 1 / c := by linarith
  have hlogw : 0 < Real.log (1 + 1 / c) := Real.log_pos hw1
  have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num : (1 : ℝ) < 10)
  set y : ℝ := Real.log (1 + 1 / c) + Real.log 10 with hy
  have hy0 : 0 < y := add_pos hlogw hlog10
  have hExpY : Real.exp y = (1 + 1 / c) * 10 := by
    rw [hy, Real.exp_add, Real.exp_log hw,
      Real.exp_log (by norm_num : (0 : ℝ) < 10)]
  have hlt : 1 / c < (1 + 1 / c) * 10 := by
    have h1 : (1 : ℝ) * (1 + 1 / c) < 10 * (1 + 1 / c) :=
      mul_lt_mul_of_pos_right (by norm_num : (1 : ℝ) < 10) hw
    have hEq : (1 : ℝ) * (1 + 1 / c) = 1 / c + 1 := by ring
    linarith
  have hStep : ((1 + 1 / c) * 10)⁻¹ < c := by
    have hxc : 0 < (1 + 1 / c) * 10 := by
      have := mul_pos hw (by norm_num : (0 : ℝ) < 10)
      linarith
    have hA : (1 : ℝ) < ((1 + 1 / c) * 10) * c := by
      have hA' := mul_lt_mul_of_pos_right hlt hc
      rwa [div_mul_cancel₀ _ hc.ne'] at hA'
    have hB : ((1 + 1 / c) * 10) * ((1 + 1 / c) * 10)⁻¹
        < ((1 + 1 / c) * 10) * c := by
      rw [mul_inv_cancel₀ hxc.ne']
      exact hA
    exact lt_of_mul_lt_mul_left hB (le_of_lt hxc)
  refine ⟨y / Real.pi, by positivity, ?_⟩
  have hEq : Real.exp (-Real.pi * (y / Real.pi)) = Real.exp (-y) := by
    rw [neg_mul, mul_comm Real.pi, div_mul_cancel₀ _ Real.pi_pos.ne']
  rw [hEq, Real.exp_neg, hExpY]
  exact hStep

/-- R246, STONE 10 PREP - monotone fourth powers by hand (no
`pow_le_pow_right` name risk): `x ≤ y` with `0 ≤ x` gives `x^4 ≤ y^4`.
The goal is rewritten to explicit products first: `mul_le_mul` unifies
its conclusion `?a*?c ≤ ?b*?d` against `x^4` via pow-unfolding into
weird forms unless the products are already explicit. -/
theorem pow4_le_pow4 {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : x ^ 4 ≤ y ^ 4 := by
  have h1 : x * x ≤ y * y := mul_le_mul hxy hxy hx (le_trans hx hxy)
  rw [show x ^ 4 = (x * x) * (x * x) from by ring,
      show y ^ 4 = (y * y) * (y * y) from by ring]
  exact mul_le_mul h1 h1 (mul_nonneg hx hx)
    (mul_nonneg (le_trans hx hxy) (le_trans hx hxy))

/-- R246, STONE 10 PREP - the value-comparison for real tsums: two
summable families ordered term-by-term have ordered totals (built from
`HasSum.sub` and `tsum_nonneg`; the vintage's `tsum_le_tsum` serves
only canonically-ordered monoids). NOTE the tsum-body parens: the sum
body binds at precedence 67, infix `-` at 65 EXITS the body. -/
theorem tsum_le {f g : ℕ → ℝ} (hf : Summable f) (hg : Summable g)
    (h : ∀ k, f k ≤ g k) : ∑' k, f k ≤ ∑' k, g k := by
  have hSub : HasSum (fun k => g k - f k) ((∑' k, g k) - (∑' k, f k)) :=
    hg.hasSum.sub hf.hasSum
  have hnn : ∀ k, 0 ≤ g k - f k := by
    intro k
    have := h k
    linarith
  have h0 : 0 ≤ ∑' k, (g k - f k) := tsum_nonneg hnn
  have hE : ∑' k, (g k - f k) = (∑' k, g k) - (∑' k, f k) := hSub.tsum_eq
  linarith

/-- R246, STONE 10 PREP - the signed lower bound `-|x| ≤ x`. -/
theorem negAbs_le (x : ℝ) : -|x| ≤ x := by
  rcases le_or_gt 0 x with h | h
  · have := abs_nonneg x
    linarith
  · rw [abs_of_neg h, neg_neg]

/-- R246, STONE 10 PREP - the hand-rolled triangle inequality `|x+y| ≤ |x|+|y|`. -/
theorem absAddLe (x y : ℝ) : |x + y| ≤ |x| + |y| := by
  rw [abs_le]
  constructor
  · linarith [negAbs_le x, negAbs_le y]
  · exact add_le_add (le_abs_self x) (le_abs_self y)

set_option maxHeartbeats 2000000 in
/-- R246, STONE 10 - M4, THE COEFFICIENT-EXTRACTION MACHINE: a
polynomially-bounded coefficient family whose q-series vanishes for
every `t > 0` is identically zero. The proof: at the least nonzero
index `m0`, the split at `m0` pins `a m0` against the shifted tail
`sum' k, a (k+m0+1) * q^(k+1)`; the growth bound turns the tail's
absolute value into `10 * D * q(t)` with `q(t) < 1/10`, and `q(t)` is
driven below `eps / (10 * D + 1)` for large `t` - the machine consumes
no eps-K, only the geometric comparison. -/
theorem coeffExtract (a : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ m : ℕ, |a m| ≤ C * (((m + 1 : ℕ) : ℝ) ^ 4))
    (hsum : ∀ t : ℝ, 0 < t →
      ∑' m : ℕ, a m * Real.exp (-Real.pi * t) ^ (m + 1) = 0) :
    ∀ m : ℕ, a m = 0 := by
  by_contra hne
  push_neg at hne
  obtain ⟨M, hM⟩ := hne
  have hleastAux : ∀ M : ℕ, (∃ m : ℕ, m ≤ M ∧ a m ≠ 0) →
      ∃ m₀ : ℕ, m₀ ≤ M ∧ a m₀ ≠ 0 ∧ ∀ k < m₀, a k = 0 := by
    intro M
    induction M with
    | zero =>
        intro hex
        obtain ⟨m, hm, hne⟩ := hex
        have hm0 : m = 0 := Nat.le_zero.mp hm
        refine ⟨0, le_refl 0, hm0 ▸ hne, ?_⟩
        intro k hk
        exact absurd hk (Nat.not_lt_zero k)
    | succ M ih =>
        intro hex
        by_cases hex' : ∃ m : ℕ, m ≤ M ∧ a m ≠ 0
        · obtain ⟨m₀, hm₀, hne, hmin⟩ := ih hex'
          exact ⟨m₀, Nat.le_succ_of_le hm₀, hne, hmin⟩
        · push_neg at hex'
          obtain ⟨m, hm, hne⟩ := hex
          have htop : M + 1 ≤ m := by
            by_contra hcon
            exact hne (hex' m (by omega))
          exact ⟨m, hm, hne, fun k hk => hex' k (by omega)⟩
  obtain ⟨m₀, _, hm₀, hmin⟩ := hleastAux M ⟨M, le_refl M, hM⟩
  -- THE SPLIT IDENTITY: a m0 + sum' k, a(k+m0+1)*q^(k+1) = 0, every t > 0.
  have famSummable : ∀ t : ℝ, 0 < t →
      Summable fun m : ℕ => a m * Real.exp (-Real.pi * t) ^ (m + 1) := by
    intro t ht
    have hq0 : (0 : ℝ) ≤ Real.exp (-Real.pi * t) :=
      le_of_lt (exp_pi_t_pos ht)
    have hPC : Summable fun m : ℕ =>
        C * (((m + 1 : ℕ) : ℝ) ^ 4
        * Real.exp (-Real.pi * t) ^ (m + 1)) :=
      (powFamily_summable ht).mul_left C
    have hDom : ∀ m : ℕ,
        |a m * Real.exp (-Real.pi * t) ^ (m + 1)|
        ≤ C * (((m + 1 : ℕ) : ℝ) ^ 4
        * Real.exp (-Real.pi * t) ^ (m + 1)) := by
      intro m
      rw [abs_mul, abs_of_nonneg (pow_nonneg hq0 (m + 1)), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hbound m) (pow_nonneg hq0 (m + 1))
    exact (Summable.of_nonneg_of_le (fun m => abs_nonneg _) hDom hPC).of_norm
  have hid : ∀ t : ℝ, 0 < t →
      a m₀ + ∑' k : ℕ, a (k + m₀ + 1)
        * Real.exp (-Real.pi * t) ^ (k + 1) = 0 := by
    intro t ht
    have hq : 0 < Real.exp (-Real.pi * t) := exp_pi_t_pos ht
    have hqne : Real.exp (-Real.pi * t) ^ (m₀ + 1) ≠ 0 :=
      pow_ne_zero _ hq.ne'
    have hs := famSummable t ht
    have hsplit := Summable.sum_add_tsum_nat_add (m₀ + 1) hs
    rw [hsum t ht] at hsplit
    have hfin : ∑ i ∈ Finset.range (m₀ + 1),
        a i * Real.exp (-Real.pi * t) ^ (i + 1)
        = a m₀ * Real.exp (-Real.pi * t) ^ (m₀ + 1) :=
      Finset.sum_eq_single m₀
        (fun b hbmem hb => by
          have hbmem' : b < m₀ + 1 := Finset.mem_range.mp hbmem
          have hab : b < m₀ := by omega
          rw [hmin b hab, zero_mul])
        (fun hnotin =>
          absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_refl m₀)))
            hnotin)
    rw [hfin] at hsplit
    have hTailShape : ∑' i : ℕ, a (i + (m₀ + 1))
          * Real.exp (-Real.pi * t) ^ (i + (m₀ + 1) + 1)
        = ∑' i : ℕ, a (i + m₀ + 1)
          * Real.exp (-Real.pi * t) ^ (i + m₀ + 2) :=
      tsum_congr fun i => by
        rw [show i + (m₀ + 1) = i + m₀ + 1 from by omega,
          show i + m₀ + 1 + 1 = i + m₀ + 2 from by omega]
    rw [hTailShape] at hsplit
    have hs2 : Summable fun n : ℕ => a (n + m₀ + 1)
        * Real.exp (-Real.pi * t) ^ (n + m₀ + 2) :=
      (summable_nat_add_iff (m₀ + 1)).mpr hs
    have hs2s := hs2.hasSum
    have hcong : (fun n : ℕ => (Real.exp (-Real.pi * t) ^ (m₀ + 1))⁻¹
          * (a (n + m₀ + 1)
            * Real.exp (-Real.pi * t) ^ (n + m₀ + 2)))
        = (fun n : ℕ => a (n + m₀ + 1)
          * Real.exp (-Real.pi * t) ^ (n + 1)) := by
      funext n
      have hSplitPow : Real.exp (-Real.pi * t) ^ (n + m₀ + 2)
          = Real.exp (-Real.pi * t) ^ (n + 1)
            * Real.exp (-Real.pi * t) ^ (m₀ + 1) := by
        have hexp : (n : ℕ) + m₀ + 2 = (n + 1) + (m₀ + 1) := by omega
        rw [hexp, pow_add]
      have hmul : (Real.exp (-Real.pi * t) ^ (m₀ + 1))⁻¹
          * (a (n + m₀ + 1)
            * (Real.exp (-Real.pi * t) ^ (n + 1)
              * Real.exp (-Real.pi * t) ^ (m₀ + 1)))
          = ((Real.exp (-Real.pi * t) ^ (m₀ + 1))⁻¹
            * Real.exp (-Real.pi * t) ^ (m₀ + 1))
            * (a (n + m₀ + 1)
              * Real.exp (-Real.pi * t) ^ (n + 1)) := by
        ring
      rw [hSplitPow, hmul, inv_mul_cancel₀ hqne, one_mul]
    have hshift := hs2s.mul_left ((Real.exp (-Real.pi * t) ^ (m₀ + 1))⁻¹)
    rw [hcong] at hshift
    have hshiftEq := hshift.tsum_eq
    have key : (Real.exp (-Real.pi * t) ^ (m₀ + 1))⁻¹
        * (a m₀ * Real.exp (-Real.pi * t) ^ (m₀ + 1)
          + ∑' n : ℕ, a (n + m₀ + 1)
            * Real.exp (-Real.pi * t) ^ (n + m₀ + 2)) = 0 := by
      rw [hsplit, mul_zero]
    have hA : (Real.exp (-Real.pi * t) ^ (m₀ + 1))⁻¹
        * (a m₀ * Real.exp (-Real.pi * t) ^ (m₀ + 1)) = a m₀ := by
      rw [show (Real.exp (-Real.pi * t) ^ (m₀ + 1))⁻¹
          * (a m₀ * Real.exp (-Real.pi * t) ^ (m₀ + 1))
          = ((Real.exp (-Real.pi * t) ^ (m₀ + 1))⁻¹
            * Real.exp (-Real.pi * t) ^ (m₀ + 1)) * a m₀ from by ring,
        inv_mul_cancel₀ hqne, one_mul]
    rw [mul_add, hA, ← hshiftEq] at key
    exact key
  -- THE TAIL BOUND: the shifted tail can be made smaller than any eps.
  have htail : ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧
      |∑' k : ℕ, a (k + m₀ + 1)
        * Real.exp (-Real.pi * t) ^ (k + 1)| < ε := by
    intro ε hε
    have hDnn : (0 : ℝ) ≤ C * (((m₀ + 2 : ℕ) : ℝ) ^ 4) :=
      mul_nonneg hC (by positivity)
    have hDen : (0 : ℝ) < 10 * (C * (((m₀ + 2 : ℕ) : ℝ) ^ 4)) + 1 := by
      have hNonneg : (0 : ℝ) ≤ 10 * (C * (((m₀ + 2 : ℕ) : ℝ) ^ 4)) :=
        mul_nonneg (by norm_num) hDnn
      linarith
    have hDbound : ∀ k : ℕ, |a (k + m₀ + 1)|
        ≤ C * (((m₀ + 2 : ℕ) : ℝ) ^ 4) * (((k + 1 : ℕ) : ℝ) ^ 4) := by
      intro k
      have h1 := hbound (k + m₀ + 1)
      have hk0 : (0 : ℝ) ≤ ((k : ℕ) : ℝ) := Nat.cast_nonneg _
      have hm0 : (0 : ℝ) ≤ ((m₀ : ℕ) : ℝ) := Nat.cast_nonneg _
      have hkl : ((k + m₀ + 2 : ℕ) : ℝ)
          ≤ ((m₀ + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
        push_cast
        nlinarith [mul_nonneg hm0 hk0, hk0]
      have hkl4 : ((k + m₀ + 2 : ℕ) : ℝ) ^ 4
          ≤ (((m₀ + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) ^ 4 :=
        pow4_le_pow4 (by positivity) hkl
      have hmul : (((m₀ + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) ^ 4
          = (((m₀ + 2 : ℕ) : ℝ) ^ 4) * (((k + 1 : ℕ) : ℝ) ^ 4) := by
        rw [mul_pow]
      have hK2 : C * (((k + m₀ + 2 : ℕ) : ℝ) ^ 4)
          ≤ C * ((((m₀ + 2 : ℕ) : ℝ) ^ 4) * (((k + 1 : ℕ) : ℝ) ^ 4)) :=
        mul_le_mul_of_nonneg_left (hkl4.trans_eq hmul) hC
      calc |a (k + m₀ + 1)| ≤ C * (((k + m₀ + 2 : ℕ) : ℝ) ^ 4) := h1
        _ ≤ C * ((((m₀ + 2 : ℕ) : ℝ) ^ 4) * (((k + 1 : ℕ) : ℝ) ^ 4)) := hK2
        _ = C * (((m₀ + 2 : ℕ) : ℝ) ^ 4) * (((k + 1 : ℕ) : ℝ) ^ 4) := by ring
    obtain ⟨t, ht0, htq⟩ :=
      exists_exp_pi_lt (c := min (1 / 10)
        (ε / (10 * (C * (((m₀ + 2 : ℕ) : ℝ) ^ 4)) + 1)))
      (lt_min (by norm_num : (0 : ℝ) < 1 / 10) (div_pos hε hDen))
    have hq : 0 < Real.exp (-Real.pi * t) := exp_pi_t_pos ht0
    have hq0 : (0 : ℝ) ≤ Real.exp (-Real.pi * t) := le_of_lt hq
    have hq10 : Real.exp (-Real.pi * t) < 1 / 10 :=
      lt_of_lt_of_le htq (min_le_left _ _)
    have hqε : Real.exp (-Real.pi * t) < ε
        / (10 * (C * (((m₀ + 2 : ℕ) : ℝ) ^ 4)) + 1) :=
      lt_of_lt_of_le htq (min_le_right _ _)
    have hTailSumm : Summable fun k : ℕ => a (k + m₀ + 1)
        * Real.exp (-Real.pi * t) ^ (k + 1) := by
      have hPC : Summable fun k : ℕ =>
          (C * (((m₀ + 2 : ℕ) : ℝ) ^ 4))
          * (((k + 1 : ℕ) : ℝ) ^ 4
          * Real.exp (-Real.pi * t) ^ (k + 1)) :=
        (powFamily_summable ht0).mul_left _
      have hDom : ∀ k : ℕ,
          |a (k + m₀ + 1)
          * Real.exp (-Real.pi * t) ^ (k + 1)|
          ≤ (C * (((m₀ + 2 : ℕ) : ℝ) ^ 4))
          * (((k + 1 : ℕ) : ℝ) ^ 4
          * Real.exp (-Real.pi * t) ^ (k + 1)) := by
        intro k
        rw [abs_mul, abs_of_nonneg (pow_nonneg hq0 (k + 1)), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hDbound k) (pow_nonneg hq0 (k + 1))
      exact (Summable.of_nonneg_of_le (fun k => abs_nonneg _) hDom hPC).of_norm
    have habsDom : ∀ k : ℕ, |a (k + m₀ + 1)
        * Real.exp (-Real.pi * t) ^ (k + 1)|
        ≤ (C * (((m₀ + 2 : ℕ) : ℝ) ^ 4))
          * (((k + 1 : ℕ) : ℝ) ^ 4
          * Real.exp (-Real.pi * t) ^ (k + 1)) := by
      intro k
      rw [abs_mul, abs_of_nonneg (pow_nonneg hq0 (k + 1)), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hDbound k) (pow_nonneg hq0 (k + 1))
    have habsSumm : Summable fun k : ℕ => |a (k + m₀ + 1)
        * Real.exp (-Real.pi * t) ^ (k + 1)| :=
      Summable.of_nonneg_of_le (fun k => abs_nonneg _) habsDom
        ((powFamily_summable ht0).mul_left
          (C * (((m₀ + 2 : ℕ) : ℝ) ^ 4)))
    have habs1 : |∑' k : ℕ, a (k + m₀ + 1)
        * Real.exp (-Real.pi * t) ^ (k + 1)|
        ≤ ∑' k : ℕ, |a (k + m₀ + 1)
          * Real.exp (-Real.pi * t) ^ (k + 1)| := by
      have hU := tsum_le hTailSumm habsSumm (fun k => le_abs_self _)
      have hL : -(∑' k : ℕ, |a (k + m₀ + 1)
          * Real.exp (-Real.pi * t) ^ (k + 1)|)
          ≤ ∑' k : ℕ, a (k + m₀ + 1)
            * Real.exp (-Real.pi * t) ^ (k + 1) := by
        have hNegSumm : Summable fun k : ℕ =>
            -|a (k + m₀ + 1)
            * Real.exp (-Real.pi * t) ^ (k + 1)| := habsSumm.neg
        have hEq : ∑' k : ℕ, (-|a (k + m₀ + 1)
            * Real.exp (-Real.pi * t) ^ (k + 1)|)
            = -(∑' k : ℕ, |a (k + m₀ + 1)
              * Real.exp (-Real.pi * t) ^ (k + 1)|) := tsum_neg
        have hInner := tsum_le hNegSumm hTailSumm (fun k => negAbs_le _)
        rw [hEq] at hInner
        exact hInner
      exact abs_le.mpr ⟨hL, hU⟩
    have habs2 : ∑' k : ℕ, |a (k + m₀ + 1)
        * Real.exp (-Real.pi * t) ^ (k + 1)|
        ≤ ∑' k : ℕ, (C * (((m₀ + 2 : ℕ) : ℝ) ^ 4))
          * (((k + 1 : ℕ) : ℝ) ^ 4
          * Real.exp (-Real.pi * t) ^ (k + 1)) :=
      tsum_le habsSumm
        ((powFamily_summable ht0).mul_left
          (C * (((m₀ + 2 : ℕ) : ℝ) ^ 4))) habsDom
    -- the geometric comparison: (k+1)^4 <= 5^(k+1), so the dominated
    -- tail is bounded by D * sum' (5*q)^(k+1), a geometric series.
    have h5q2 : 5 * Real.exp (-Real.pi * t) < 1 / 2 := by
      have h5q' : 5 * Real.exp (-Real.pi * t) < 5 * (1 / 10) :=
        mul_lt_mul_of_pos_left hq10 (by norm_num)
      have hEq : (5 : ℝ) * (1 / 10) = 1 / 2 := by norm_num
      linarith
    have hGeo : HasSum (fun k : ℕ =>
        (5 * Real.exp (-Real.pi * t)) ^ (k + 1))
        ((5 * Real.exp (-Real.pi * t))
          * (1 - 5 * Real.exp (-Real.pi * t))⁻¹) := by
      have hNorm : ‖(5 * Real.exp (-Real.pi * t))‖ < 1 := by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        linarith
      have h0 := hasSum_geometric_of_norm_lt_one hNorm
      have h1 := h0.mul_left (5 * Real.exp (-Real.pi * t))
      have hCg : (fun n : ℕ => (5 * Real.exp (-Real.pi * t))
          * ((5 * Real.exp (-Real.pi * t)) ^ n))
          = (fun n : ℕ => (5 * Real.exp (-Real.pi * t)) ^ (n + 1)) := by
        funext n
        rw [pow_succ']
      rw [hCg] at h1
      exact h1
    have hGeoSumm : Summable fun k : ℕ =>
        (5 * Real.exp (-Real.pi * t)) ^ (k + 1) := hGeo.summable
    have hDomSumm : Summable fun k : ℕ =>
        (C * (((m₀ + 2 : ℕ) : ℝ) ^ 4))
        * ((5 * Real.exp (-Real.pi * t)) ^ (k + 1)) :=
      hGeoSumm.mul_left _
    have hDomGeo : ∀ k : ℕ,
        (C * (((m₀ + 2 : ℕ) : ℝ) ^ 4))
        * (((k + 1 : ℕ) : ℝ) ^ 4
        * Real.exp (-Real.pi * t) ^ (k + 1))
        ≤ (C * (((m₀ + 2 : ℕ) : ℝ) ^ 4))
          * ((5 * Real.exp (-Real.pi * t)) ^ (k + 1)) := by
      intro k
      have hP4 := pow4_le (k + 1)
      have hInner : (((k + 1 : ℕ) : ℝ) ^ 4
          * Real.exp (-Real.pi * t) ^ (k + 1))
          ≤ (5 * Real.exp (-Real.pi * t)) ^ (k + 1) := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right hP4 (pow_nonneg hq0 (k + 1))
      exact mul_le_mul_of_nonneg_left hInner hDnn
    have habs3 : ∑' k : ℕ, (C * (((m₀ + 2 : ℕ) : ℝ) ^ 4))
        * (((k + 1 : ℕ) : ℝ) ^ 4
        * Real.exp (-Real.pi * t) ^ (k + 1))
        ≤ (C * (((m₀ + 2 : ℕ) : ℝ) ^ 4))
          * ((5 * Real.exp (-Real.pi * t))
            * (1 - 5 * Real.exp (-Real.pi * t))⁻¹) := by
      have hDomT : ∑' k : ℕ, (C * (((m₀ + 2 : ℕ) : ℝ) ^ 4))
          * (((k + 1 : ℕ) : ℝ) ^ 4
          * Real.exp (-Real.pi * t) ^ (k + 1))
          ≤ ∑' k : ℕ, (C * (((m₀ + 2 : ℕ) : ℝ) ^ 4))
          * ((5 * Real.exp (-Real.pi * t)) ^ (k + 1)) :=
        tsum_le
          ((powFamily_summable ht0).mul_left
            (C * (((m₀ + 2 : ℕ) : ℝ) ^ 4))) hDomSumm hDomGeo
      have hVal : ∑' k : ℕ, (C * (((m₀ + 2 : ℕ) : ℝ) ^ 4))
          * ((5 * Real.exp (-Real.pi * t)) ^ (k + 1))
          = (C * (((m₀ + 2 : ℕ) : ℝ) ^ 4))
            * ((5 * Real.exp (-Real.pi * t))
              * (1 - 5 * Real.exp (-Real.pi * t))⁻¹) :=
        (hGeo.mul_left (C * (((m₀ + 2 : ℕ) : ℝ) ^ 4))).tsum_eq
      rw [hVal] at hDomT
      exact hDomT
    -- the numeric close: (1-5q)⁻¹ ≤ 2 gives tail ≤ 10*D*q < eps
    have hpos5 : (0 : ℝ) < 1 - 5 * Real.exp (-Real.pi * t) := by linarith
    have hinv : (1 - 5 * Real.exp (-Real.pi * t))⁻¹ ≤ 2 := by
      rw [inv_eq_one_div, div_le_iff₀ hpos5]
      linarith
    have hPos1 : (0 : ℝ) < 10 * (C * (((m₀ + 2 : ℕ) : ℝ) ^ 4)) + 1 := hDen
    have hFrac : 10 * (C * (((m₀ + 2 : ℕ) : ℝ) ^ 4))
        / (10 * (C * (((m₀ + 2 : ℕ) : ℝ) ^ 4)) + 1) < 1 := by
      rw [div_lt_iff₀ hPos1]
      linarith
    have hDiv : 10 * (C * (((m₀ + 2 : ℕ) : ℝ) ^ 4))
        * (ε / (10 * (C * (((m₀ + 2 : ℕ) : ℝ) ^ 4)) + 1)) < ε := by
      have hEq : 10 * (C * (((m₀ + 2 : ℕ) : ℝ) ^ 4))
          * (ε / (10 * (C * (((m₀ + 2 : ℕ) : ℝ) ^ 4)) + 1))
          = (10 * (C * (((m₀ + 2 : ℕ) : ℝ) ^ 4))
            / (10 * (C * (((m₀ + 2 : ℕ) : ℝ) ^ 4)) + 1)) * ε := by
        rw [div_mul_eq_mul_div, mul_div_assoc]
      rw [hEq]
      have hlt := mul_lt_mul_of_pos_right hFrac hε
      rwa [one_mul] at hlt
    refine ⟨t, ht0, ?_⟩
    have hChain1 : |∑' k : ℕ, a (k + m₀ + 1)
        * Real.exp (-Real.pi * t) ^ (k + 1)|
        ≤ (C * (((m₀ + 2 : ℕ) : ℝ) ^ 4))
          * ((5 * Real.exp (-Real.pi * t))
            * (1 - 5 * Real.exp (-Real.pi * t))⁻¹) :=
      le_trans (le_trans habs1 habs2) habs3
    have hChain2 : (C * (((m₀ + 2 : ℕ) : ℝ) ^ 4))
        * ((5 * Real.exp (-Real.pi * t))
          * (1 - 5 * Real.exp (-Real.pi * t))⁻¹)
        ≤ 10 * (C * (((m₀ + 2 : ℕ) : ℝ) ^ 4))
          * Real.exp (-Real.pi * t) := by
      have hM : (5 * Real.exp (-Real.pi * t))
          * (1 - 5 * Real.exp (-Real.pi * t))⁻¹
          ≤ 10 * Real.exp (-Real.pi * t) := by
        have hM' : (5 * Real.exp (-Real.pi * t))
            * (1 - 5 * Real.exp (-Real.pi * t))⁻¹
            ≤ (5 * Real.exp (-Real.pi * t)) * 2 :=
            mul_le_mul_of_nonneg_left hinv (by positivity)
        have hEq : (5 * Real.exp (-Real.pi * t)) * 2
            = 10 * Real.exp (-Real.pi * t) := by ring
        linarith [hM', hEq]
      have hStep : (C * (((m₀ + 2 : ℕ) : ℝ) ^ 4))
          * ((5 * Real.exp (-Real.pi * t))
            * (1 - 5 * Real.exp (-Real.pi * t))⁻¹)
          ≤ (C * (((m₀ + 2 : ℕ) : ℝ) ^ 4))
            * (10 * Real.exp (-Real.pi * t)) :=
        mul_le_mul_of_nonneg_left hM hDnn
      exact le_trans hStep (le_of_eq (by ring))
    have hChain3 : 10 * (C * (((m₀ + 2 : ℕ) : ℝ) ^ 4))
        * Real.exp (-Real.pi * t) < ε := by
      have hXnn : (0 : ℝ) ≤ 10 * (C * (((m₀ + 2 : ℕ) : ℝ) ^ 4)) :=
        mul_nonneg (by norm_num) hDnn
      have hMulLe : 10 * (C * (((m₀ + 2 : ℕ) : ℝ) ^ 4))
          * Real.exp (-Real.pi * t)
          ≤ 10 * (C * (((m₀ + 2 : ℕ) : ℝ) ^ 4))
            * (ε / (10 * (C * (((m₀ + 2 : ℕ) : ℝ) ^ 4)) + 1)) :=
          mul_le_mul_of_nonneg_left hqε.le hXnn
      exact lt_of_le_of_lt hMulLe hDiv
    exact lt_of_le_of_lt (le_trans hChain1 hChain2) hChain3
  obtain ⟨t, ht0, hlt⟩ := htail |a m₀| (abs_pos.mpr hm₀)
  have hEq2 : |a m₀| = |∑' k : ℕ, a (k + m₀ + 1)
      * Real.exp (-Real.pi * t) ^ (k + 1)| := by
    have h := hid t ht0
    have hneg : a m₀ = -(∑' k : ℕ, a (k + m₀ + 1)
        * Real.exp (-Real.pi * t) ^ (k + 1)) := by linarith
    rw [hneg, abs_neg]
  linarith

/-! ## R246, STONES 11-12 — THE IFF-BRIDGE: W2-A's debt, machine-verified
EQUIVALENT to the raw count

The discharge's remaining W2-A body (`lambJacobi`) and Jacobi's raw
four-square count (`jacobiCountHyp`, `r₄(N) = 8σ̃(N)`) are TWO FACES OF
ONE DEBT. STONE 11 runs the coefficient-extraction machine (STONE 10's
`coeffExtract`) on the difference family `8·sd(m+1) − (−1)^{m+1}·r₄(m+1)`:
if the W2-A series identity holds for every `t > 0`, then the sphere
coefficient and the divisor coefficient match at every index, which IS
`jacobiCountHyp`. STONE 12 closes the ring: the equivalence is
machine-verified BOTH WAYS, so the debt's irreducible name is
`r₄(N) = 8σ̃(N)` and nothing smaller. -/


/-! ### STONE 11 PREP — the two growth bounds the extraction machine eats. -/

/-- R246, STONE 11 PREP — the raw count grows at most box-rate: every
norm-`m` lattice vector lives in the box `[-m, m]^4`, so
`r4Count m ≤ (2m+1)^4`. -/

theorem r4Count_le_nat (m : ℕ) : r4Count m ≤ (2 * m + 1) ^ 4 := by
  have hBzcard : ((Finset.range (2 * m + 1)).image
      (fun (i : ℕ) => ((i : ℤ) - m))).card ≤ 2 * m + 1 :=
    Finset.card_image_le.trans_eq (Finset.card_range _)
  have hmemB : ∀ z : ℤ, -(m : ℤ) ≤ z → z ≤ ((m : ℕ) : ℤ) →
      z ∈ (Finset.range (2 * m + 1)).image (fun (i : ℕ) => ((i : ℤ) - m)) := by
    intro z h1 h2
    refine Finset.mem_image.mpr ⟨(z + m).toNat, Finset.mem_range.mpr ?_, ?_⟩
    · omega
    · rw [Int.toNat_of_nonneg (by omega)]
      omega
  have hzin : ∀ z : ℤ, z * z ≤ ((m : ℕ) : ℤ) →
      z ∈ (Finset.range (2 * m + 1)).image (fun (i : ℕ) => ((i : ℤ) - m)) := by
    intro z hz
    have hbox := sq_le_bound hz
    exact hmemB z hbox.1 hbox.2
  have hcoord : ∀ v : ℤ × ℤ × ℤ × ℤ, vecNorm v = m →
      v.1 * v.1 ≤ ((m : ℕ) : ℤ) ∧ v.2.1 * v.2.1 ≤ ((m : ℕ) : ℤ) ∧
      v.2.2.1 * v.2.2.1 ≤ ((m : ℕ) : ℤ) ∧
      v.2.2.2 * v.2.2.2 ≤ ((m : ℕ) : ℤ) := by
    intro v hv
    have hc := vecNorm_cast_z v
    rw [hv] at hc
    refine ⟨?_, ?_, ?_, ?_⟩
    · nlinarith [hc, mul_self_nonneg v.2.1, mul_self_nonneg v.2.2.1,
        mul_self_nonneg v.2.2.2]
    · nlinarith [hc, mul_self_nonneg v.1, mul_self_nonneg v.2.2.1,
        mul_self_nonneg v.2.2.2]
    · nlinarith [hc, mul_self_nonneg v.1, mul_self_nonneg v.2.1,
        mul_self_nonneg v.2.2.2]
    · nlinarith [hc, mul_self_nonneg v.1, mul_self_nonneg v.2.1,
        mul_self_nonneg v.2.2.1]
  have hsub : ((vecNorm ⁻¹' {m} : Set (ℤ × ℤ × ℤ × ℤ))).toFinset
      ⊆ (Finset.range (2 * m + 1)).image (fun (i : ℕ) => ((i : ℤ) - m)) ×ˢ
        ((Finset.range (2 * m + 1)).image (fun (i : ℕ) => ((i : ℤ) - m)) ×ˢ
          ((Finset.range (2 * m + 1)).image (fun (i : ℕ) => ((i : ℤ) - m)) ×ˢ
            (Finset.range (2 * m + 1)).image (fun (i : ℕ) => ((i : ℤ) - m)))) := by
    rw [Finset.subset_iff]
    intro v hv
    have hvS : v ∈ (vecNorm ⁻¹' {m} : Set (ℤ × ℤ × ℤ × ℤ)) :=
      Set.mem_toFinset.mp hv
    have hvm : vecNorm v = m :=
      Set.mem_singleton_iff.mp (Set.mem_preimage.mp hvS)
    have hc := hcoord v hvm
    rw [Finset.mem_product, Finset.mem_product, Finset.mem_product]
    exact ⟨hzin v.1 hc.1, hzin v.2.1 hc.2.1, hzin v.2.2.1 hc.2.2.1,
      hzin v.2.2.2 hc.2.2.2⟩
  have hcardS : ((vecNorm ⁻¹' {m} : Set (ℤ × ℤ × ℤ × ℤ))).toFinset.card
      = r4Count m := by
    unfold r4Count
    exact Set.toFinset_card _
  have hcardB : ((Finset.range (2 * m + 1)).image (fun (i : ℕ) => ((i : ℤ) - m)) ×ˢ
        ((Finset.range (2 * m + 1)).image (fun (i : ℕ) => ((i : ℤ) - m)) ×ˢ
          ((Finset.range (2 * m + 1)).image (fun (i : ℕ) => ((i : ℤ) - m)) ×ˢ
            (Finset.range (2 * m + 1)).image (fun (i : ℕ) => ((i : ℤ) - m))))).card
      = ((Finset.range (2 * m + 1)).image (fun (i : ℕ) => ((i : ℤ) - m))).card
        * (((Finset.range (2 * m + 1)).image (fun (i : ℕ) => ((i : ℤ) - m))).card
          * (((Finset.range (2 * m + 1)).image (fun (i : ℕ) => ((i : ℤ) - m))).card
            * ((Finset.range (2 * m + 1)).image (fun (i : ℕ) => ((i : ℤ) - m))).card)) := by
    rw [Finset.card_product, Finset.card_product, Finset.card_product]
  have h4 : ∀ b : ℕ, b ≤ 2 * m + 1 →
      b * (b * (b * b)) ≤ (2 * m + 1) ^ 4 := by
    intro b hb
    have h1 : b * b ≤ (2 * m + 1) * (2 * m + 1) := Nat.mul_le_mul hb hb
    have h2 : b * (b * b)
        ≤ (2 * m + 1) * ((2 * m + 1) * (2 * m + 1)) :=
      Nat.mul_le_mul hb h1
    have h3 : b * (b * (b * b))
        ≤ (2 * m + 1) * ((2 * m + 1)
          * ((2 * m + 1) * (2 * m + 1))) :=
      Nat.mul_le_mul hb h2
    have hEq : (2 * m + 1) * ((2 * m + 1)
        * ((2 * m + 1) * (2 * m + 1))) = (2 * m + 1) ^ 4 := by ring
    exact le_trans h3 (le_of_eq hEq)
  calc r4Count m
      = ((vecNorm ⁻¹' {m} : Set (ℤ × ℤ × ℤ × ℤ))).toFinset.card :=
        hcardS.symm
    _ ≤ ((Finset.range (2 * m + 1)).image (fun (i : ℕ) => ((i : ℤ) - m)) ×ˢ
        ((Finset.range (2 * m + 1)).image (fun (i : ℕ) => ((i : ℤ) - m)) ×ˢ
          ((Finset.range (2 * m + 1)).image (fun (i : ℕ) => ((i : ℤ) - m)) ×ˢ
            (Finset.range (2 * m + 1)).image (fun (i : ℕ) => ((i : ℤ) - m))))).card :=
        Finset.card_le_card hsub
    _ = ((Finset.range (2 * m + 1)).image (fun (i : ℕ) => ((i : ℤ) - m))).card
        * (((Finset.range (2 * m + 1)).image (fun (i : ℕ) => ((i : ℤ) - m))).card
          * (((Finset.range (2 * m + 1)).image (fun (i : ℕ) => ((i : ℤ) - m))).card
            * ((Finset.range (2 * m + 1)).image
              (fun (i : ℕ) => ((i : ℤ) - m))).card)) :=
        hcardB
    _ ≤ (2 * m + 1) ^ 4 := h4 _ hBzcard

/-- R246, STONE 11 PREP — the signed divisor sum grows at most
quadratically: `|sd N| ≤ N·(N+1)`, each divisor-pair atom is dominated
by the divisor count. -/

theorem signedDivisorSum_le (N : ℕ) (hN : 0 < N) :
    |signedDivisorSum N| ≤ ((N : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) := by
  rw [signedDivisorSum_eq_divisors hN]
  have hterm : ∀ d ∈ Nat.divisors N,
      |(-1 : ℝ) ^ (d + N / d - 1) * ((d : ℕ) : ℝ)| = ((d : ℕ) : ℝ) := by
    intro d _
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Nat.cast_nonneg _)]
  have htri : |∑ d ∈ Nat.divisors N, (-1 : ℝ) ^ (d + N / d - 1)
      * ((d : ℕ) : ℝ)| ≤ ∑ d ∈ Nat.divisors N, ((d : ℕ) : ℝ) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    exact le_of_eq (Finset.sum_congr rfl (fun d hd => hterm d hd))
  have hle : ∑ d ∈ Nat.divisors N, ((d : ℕ) : ℝ)
      ≤ ((N + 1 : ℕ) : ℝ) * ((N : ℕ) : ℝ) := by
    have hdvd : ∀ d ∈ Nat.divisors N, ((d : ℕ) : ℝ) ≤ ((N : ℕ) : ℝ) := by
      intro d hd
      exact_mod_cast Nat.le_of_dvd hN (Nat.mem_divisors.mp hd).1
    calc ∑ d ∈ Nat.divisors N, ((d : ℕ) : ℝ)
        ≤ ∑ d ∈ Nat.divisors N, ((N : ℕ) : ℝ) :=
          Finset.sum_le_sum hdvd
      _ = (Nat.divisors N).card • ((N : ℕ) : ℝ) := Finset.sum_const _
      _ = (((Nat.divisors N).card : ℕ) : ℝ) * ((N : ℕ) : ℝ) := nsmul_eq_mul _ _
      _ ≤ ((N + 1 : ℕ) : ℝ) * ((N : ℕ) : ℝ) := by
          have hsub : Nat.divisors N ⊆ Finset.range (N + 1) := by
            intro d hd
            exact Finset.mem_range.mpr (Nat.lt_succ_of_le
              (Nat.le_of_dvd hN (Nat.mem_divisors.mp hd).1))
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_range] at hcard
          refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg N)
          exact_mod_cast hcard
  exact le_trans htri (le_trans hle (le_of_eq (by ring)))

/-- R246, STONE 11 PREP — the box-vs-quartic comparison:
`(m+2)^2 ≤ 4·(m+1)^4` (the pair-divisor face's growth feeds the
extraction machine's fourth-power budget). -/

theorem pow_two_le (m : ℕ) : (m + 2) * (m + 2) ≤ 4 * (m + 1) ^ 4 := by
  have h2 : m + 2 ≤ 2 * (m + 1) ^ 2 := by
    nlinarith [sq_nonneg (m : ℕ), Nat.zero_le m]
  have h3 : 2 * (m + 1) ^ 2 * (2 * (m + 1) ^ 2) = 4 * (m + 1) ^ 4 := by
    ring
  exact le_trans (Nat.mul_le_mul h2 h2) (le_of_eq h3)


/-! ### STONE 11 — THE FORWARD BRIDGE: the W2-A debt IMPLIES the count. -/

/-- R246, STONE 11 — THE COEFFICIENT FAMILY: the sphere coefficient minus
the divisor coefficient at index `m+1`, the difference the extraction
machine zeroes out. -/

private noncomputable def bridgeCoeff (m : ℕ) : ℝ :=
  8 * signedDivisorSum (m + 1)
    - (-1 : ℝ) ^ (m + 1) * ((r4Count (m + 1) : ℕ) : ℝ)

/-- R246, STONE 11 — THE FORWARD BRIDGE: if W2-A's series identity holds
for every `t > 0`, then Jacobi's raw four-square count holds at every
index. The sphere book and the divisor book are both geometric-fiber
coefficient books of one series; equal totals force equal coefficients
(STONE 10's machine); the count is the coefficient statement. -/

theorem jacobiCount_of_lambJacobi
    (hW2A : ∀ {t : ℝ}, 0 < t →
      HasSum (fun m : ℕ => lamTermL m t) ((thetaFour t ^ 4 - 1) / 8)) :
    jacobiCountHyp := by
  -- THE GROWTH BOUND: |bridgeCoeff m| ≤ 113·(m+1)^4.
  have hbound : ∀ m : ℕ, |bridgeCoeff m|
      ≤ 113 * (((m + 1 : ℕ) : ℝ) ^ 4) := by
    intro m
    have hsd : |signedDivisorSum (m + 1)|
        ≤ ((m + 2 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) := by
      have h := signedDivisorSum_le (m + 1) (Nat.succ_pos m)
      exact le_trans h (mul_le_mul
        (by exact_mod_cast (Nat.le_succ _)) (le_refl _)
        (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    have hL : |8 * signedDivisorSum (m + 1)|
        ≤ 8 * ((m + 2 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8)]
      have hL' : 8 * |signedDivisorSum (m + 1)|
          ≤ 8 * (((m + 2 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hsd (by norm_num)
      linarith
    have hR : |(-1 : ℝ) ^ (m + 1) * ((r4Count (m + 1) : ℕ) : ℝ)|
        ≤ ((2 * m + 3 : ℕ) : ℝ) ^ 4 := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (Nat.cast_nonneg _)]
      have h := r4Count_le_nat (m + 1)
      rw [show 2 * (m + 1) + 1 = 2 * m + 3 from by omega] at h
      exact_mod_cast h
    have h8 : 8 * ((m + 2 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)
        ≤ 32 * (((m + 1 : ℕ) : ℝ) ^ 4) := by
      have h2 : ((m + 2 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)
          ≤ 4 * (((m + 1 : ℕ) : ℝ) ^ 4) := by
        exact_mod_cast pow_two_le m
      have h8' : 8 * (((m + 2 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ))
          ≤ 8 * (4 * (((m + 1 : ℕ) : ℝ) ^ 4)) :=
        mul_le_mul_of_nonneg_left h2 (by norm_num)
      linarith
    have h81 : ((2 * m + 3 : ℕ) : ℝ) ^ 4
        ≤ 81 * (((m + 1 : ℕ) : ℝ) ^ 4) := by
      have hle : (2 * m + 3) ≤ 3 * (m + 1) := by omega
      have h1 : (2 * m + 3) ^ 4 ≤ (3 * (m + 1)) ^ 4 :=
        Nat.pow_le_pow_left hle 4
      have h2 : ((3 * (m + 1) : ℕ) : ℝ) ^ 4
          = 81 * (((m + 1 : ℕ) : ℝ) ^ 4) := by
        push_cast
        ring
      have h1' : ((2 * m + 3 : ℕ) : ℝ) ^ 4
          ≤ ((3 * (m + 1) : ℕ) : ℝ) ^ 4 := by
        exact_mod_cast h1
      exact h1'.trans_eq h2
    have habs : |bridgeCoeff m|
        ≤ 8 * ((m + 2 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)
          + ((2 * m + 3 : ℕ) : ℝ) ^ 4 := by
      have htri := absAddLe (8 * signedDivisorSum (m + 1))
        (-((-1 : ℝ) ^ (m + 1) * ((r4Count (m + 1) : ℕ) : ℝ)))
      rw [abs_neg] at htri
      unfold bridgeCoeff
      rw [sub_eq_add_neg]
      exact le_trans htri (add_le_add hL hR)
    exact le_trans habs
      (le_trans (add_le_add h8 h81) (le_of_eq (by ring)))
  -- THE VANISHING FACE: the difference series is zero for every t > 0.
  have hsum : ∀ t : ℝ, 0 < t →
      ∑' m : ℕ, bridgeCoeff m * Real.exp (-Real.pi * t) ^ (m + 1) = 0 := by
    intro t ht
    -- the sphere coefficient book (STONE 7's pattern, verbatim shape)
    have h3d : HasSum (fun m : ℕ => sphereSlice t m) (thetaFour t ^ 4) :=
      sphere_slice_hasSum ht
    have hsplit := Summable.sum_add_tsum_nat_add 1 h3d.summable
    have hr : ∑ i ∈ Finset.range 1, sphereSlice t i = sphereSlice t 0 := by
      simp
    rw [hr, sphereSlice_zero] at hsplit
    rw [h3d.tsum_eq] at hsplit
    have hteq : ∑' n : ℕ, sphereSlice t (n + 1)
        = thetaFour t ^ 4 - 1 := by
      rw [← hsplit]
      ring
    have hS : HasSum (fun n : ℕ => sphereSlice t (n + 1))
        (thetaFour t ^ 4 - 1) := by
      have hsum' : Summable (fun n : ℕ => sphereSlice t (n + 1)) :=
        (summable_nat_add_iff 1).mpr h3d.summable
      have h0 := hsum'.hasSum
      rw [hteq] at h0
      exact h0
    -- the divisor coefficient book (the fiberwise license, no count used)
    have hP : HasSum (fun p : ℕ × ℕ => lamInner t p.1 p.2)
        (∑' p : ℕ × ℕ, lamInner t p.1 p.2) :=
      (lamInner_pair_summable ht).hasSum
    have h2 := HasSum.tsum_fiberwise hP
      (fun p : ℕ × ℕ => (p.1 + 1) * (p.2 + 1))
    have hDfull : HasSum (fun N : ℕ => divisorFiberSum t N)
        (∑' p : ℕ × ℕ, lamInner t p.1 p.2) := h2
    have hsD : Summable (fun N : ℕ => divisorFiberSum t N) :=
      hDfull.summable
    have hEqInner : ∑' N : ℕ, divisorFiberSum t N
        = (thetaFour t ^ 4 - 1) / 8 := by
      rw [← (lamTermL_hasSum_divisorFiberSum ht).tsum_eq, (hW2A ht).tsum_eq]
    have hsplitD := Summable.sum_add_tsum_nat_add 1 hsD
    have hrD : ∑ i ∈ Finset.range 1, divisorFiberSum t i
        = divisorFiberSum t 0 := by simp
    rw [hrD, divisorFiberSum_zero, zero_add] at hsplitD
    rw [hEqInner] at hsplitD
    have hD1 : HasSum (fun n : ℕ => divisorFiberSum t (n + 1))
        ((thetaFour t ^ 4 - 1) / 8) := by
      have hsum' : Summable (fun n : ℕ => divisorFiberSum t (n + 1)) :=
        (summable_nat_add_iff 1).mpr hsD
      have h0 := hsum'.hasSum
      rw [hsplitD] at h0
      exact h0
    -- the difference of the two books, coefficient by coefficient
    have h8 : HasSum (fun n : ℕ => 8 * divisorFiberSum t (n + 1))
        (8 * ((thetaFour t ^ 4 - 1) / 8)) := hD1.mul_left 8
    have hface : HasSum
        (fun n : ℕ => bridgeCoeff n * Real.exp (-Real.pi * t) ^ (n + 1)) 0 := by
      have hsub' := h8.sub hS
      have hval : 8 * ((thetaFour t ^ 4 - 1) / 8)
          - (thetaFour t ^ 4 - 1) = 0 := by
        field_simp
        ring
      rw [hval] at hsub'
      have hcongr : (fun n : ℕ =>
            bridgeCoeff n * Real.exp (-Real.pi * t) ^ (n + 1))
          = (fun n : ℕ =>
            8 * divisorFiberSum t (n + 1) - sphereSlice t (n + 1)) := by
        funext n
        have h1 := divisorFiberSum_eq t (n + 1)
        have h2n := sphereSlice_eq_count (m := n + 1) ht
        unfold bridgeCoeff
        rw [h1, h2n]
        ring
      rw [← hcongr] at hsub'
      exact hsub'
    exact hface.tsum_eq
  -- THE MACHINE FIRES: every coefficient of the difference is zero.
  have hextr := coeffExtract bridgeCoeff (by norm_num : (0 : ℝ) ≤ 113)
    hbound hsum
  intro m
  have h0 := hextr m
  unfold bridgeCoeff at h0
  linarith [h0]


/-! ### STONE 12 — THE RING CLOSES: the debt's two faces are ONE. -/

/-- R246, STONE 12 — THE IFF: W2-A's discharge debt is machine-verified
EQUIVALENT to Jacobi's raw four-square count. Forward is STONE 11 (the
coefficient machine); backward is STONE 7 (`lambJacobi_of_jacobiCount`).
The remaining debt's irreducible name is `r₄(N) = 8σ̃(N)`. -/

theorem lambJacobi_iff_jacobiCount :
    (∀ {t : ℝ}, 0 < t →
      HasSum (fun m : ℕ => lamTermL m t) ((thetaFour t ^ 4 - 1) / 8))
    ↔ jacobiCountHyp := by
  constructor
  · exact jacobiCount_of_lambJacobi
  · intro hjc t ht
    exact lambJacobi_of_jacobiCount hjc ht

/-- R246, STONE 12 COROLLARY — the draft W2-A theorem's body is exactly
the count: `lambJacobi` follows from `jacobiCountHyp` through the
verified bridge (and conversely by STONE 11), so SEAM 3's `sorry` body
and the count are one debt. -/

theorem lambJacobi_of_count (hjc : jacobiCountHyp) {t : ℝ} (ht : 0 < t) :
    HasSum (fun m : ℕ => lamTermL m t) ((thetaFour t ^ 4 - 1) / 8) :=
  lambJacobi_of_jacobiCount hjc ht

/-! ## The discharge debt (SEAM 3 and SEAM 4) — swept Mon 2026-12-07, the
R282 pre-rung at Gemini’s word, so the unified FullComposite target is
genuinely zero-`sorry`.

The two DRAFT declarations this section carried (`lambJacobi`, `diffLambert`)
held `sorry` bodies BY DESIGN from R243/R245 until the count pays; they are
REMOVED here, and nothing mathematical is claimed or lost by the removal:

- W2-A’s discharge debt lives on in its irreducible name `jacobiCountHyp`
  (Jacobi’s four-square count `r₄(N) = 8·σ̃(N)`, NOT in Mathlib — the named
  mountain, M3’s certified conditional close). The reduction theorem
  `lambJacobi_of_jacobiCount` (STONE 7), the converse machine
  `jacobiCount_of_lambJacobi` (STONE 11) and the ring-closing equivalence
  `lambJacobi_iff_jacobiCount` (STONE 12) all stand above; the moment the
  count lands, the unconditional theorem returns to this file with a real
  body, spliced against the consuming modules exactly as the header’s
  TARGETS block records.
- W2-B’s discharge debt stays named where it is consumed: R242’s
  `DiffLambertHyp` in EpsteinDifferenceWindow — no unconditional claim
  exists here or is made.
- Every downstream consumption is Hyp-conditional by construction; no
  deployed module references the removed names. -/

end YangMills.DualBook
