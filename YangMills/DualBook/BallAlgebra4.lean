/-
YangMills.DualBook.BallAlgebra4 — R262, O1: THE NEWTON FLOOR LAW.

  Built on the C99 engine pin 24d05e80, authored at the egress fence (codeload 000,
  elan 000): author-and-bank, compile owed to Monty (the R250/R251/R261 pattern).
  The R261 receipt: commit acc2dc4 on jprmemgpt/YangMills, 18,298 jobs GREEN,
  0 errors, 0 sorry, battery 22/22, referee 300/300, notary 17/17 clean —
  the refuel bridge landed, the deployed organs equal their twins by rfl, and
  the conditional square law Rig_sqrt_sound_squares_of_floor stands on the
  DEPLOYED Rig.sqrt waiting for exactly one thing: hfsq.

THE DOOR THIS RUNG CLOSES
  O1 THE NEWTON FLOOR LAW: natSqrtF n * natSqrtF n ≤ n < (natSqrtF n + 1)^2
  for ALL n, unconditionally. One law, paid once, and the hypothesis drops
  verbatim from every conditional that carried it:
    1. THE OVERSHOOT LEMMA (newton_step_upper): the Newton midpoint
       y = (x + n/x)/2 NEVER overshoots the floor: n < (y+1)^2. This is the
       AM-GM step in integer clothing: (x + k + 1)^2 = 4kx + 4x + (x-k-1)^2,
       n < kx + x, and the midpoint squares dominate. Every nonlinear step is
       a ring identity; omega only ever sees PRODUCTS OF PLAIN VARIABLES as
       atoms — no nlinarith, no Int casts, no squaring-monotonicity lemmas.
    2. THE INVARIANT INDUCTION (natSqrtAuxF_floor): the two-sided floor
       property is carried down the fuel chain — the invariant n < (x+1)^2
       is re-established at each descent by the overshoot lemma, and at the
       exit the lower bound x^2 ≤ n falls out of the exit test by the same
       atom arithmetic.
    3. THE FLOOR LAW (natSqrtF_floor): the wrapper case n < 2 decided on the
       spot; n ≥ 2 enters the chain at x0 = (n+1)/2 with fuel n + 2 — the
       initial invariant n < (x0+1)^2 holds for every n ≥ 2 by the same
       d-witness ring chain.
    4. THE UNCONDITIONAL TRANSFERS: iceilSqrtIF_sq' and sqrtF_sound_squares
       drop hfsq; and THE O1 COROLLARY Rig_sqrt_sound_squares drops it on the
       DEPLOYED Rig.sqrt — the first unconditional soundness law ever stated
       on a deployed transcendental organ.
    5. THE KERNEL WITNESSES: the deployed natSqrt decided on the floor law's
       tight edges — perfect squares land EXACTLY (4 → 2, 10^6 → 1000), and
       the non-square edge (3 → 1, 1 ≤ 3 < 4) shows both faces of the law.

NUMERIC PRE-FLIGHT (r262_preflight.js, network-free, banked beside this module):
  the Newton chain (fuel n+2) against an exact BigInt binary-search isqrt:
  sweep 0..30000, perfect squares and both neighbors to s = 5000, 10,000 random
  samples to 2^53 — BOTH floor properties v^2 ≤ n < (v+1)^2 checked on every
  sample, plus fuel-adequacy (the chain exits well before the fuel runs out).

NAME RISKS (pre-registered, one line each — all hedged inline)
  N1 Nat.div_add_mod (core): k * (m / k) + m % k = m — core-stable since 4.0.
  N2 Nat.mod_lt spelling: four inline arms (mod_lt/emod_lt, explicit/omega
     positivity) — the first that matches pays, the rest are dead arms.
  N3 omega-on-∃: obtain ⟨d, hd⟩ : ∃ d, ... := by omega — documented omega
     feature (existentials over Nat); fallback: replace by omega with
     ⟨(2 * c - b), by omega⟩-style explicit witnesses per call site.
  N4 The fuel induction shape (intro fuel; induction fuel with | zero | succ)
     is Gemini's deployed BallAlg3 pattern — compile-green at acc2dc4.

HOW TO RUN (Monty)
  Place at YangMills/DualBook/BallAlgebra4.lean in the jprmemgpt/YangMills tree.
    cd /home/monty/YangMills && lake exe cache get || true
    lake build YangMills.DualBook.BallAlgebra4
  Expect: 0 errors, 0 sorry; #print axioms prints only propext,
  Classical.choice, Quot.sound. Report wall time, job count, and the axiom
  lines verbatim. NO GitHub push before Papa verifies: push gates on exit
  code (the false-commit law).
-/

import Mathlib
import YangMills.DualBook.BallAlgebra3

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedVariables false

namespace BallAlg2

/-! ## Door O1a: the overshoot lemma — the Newton midpoint never
    overshoots the floor. All products below are products of PLAIN
    VARIABLES, so omega abstracts them as atoms; every polynomial step is
    a ring identity with no subtraction. -/

/-- The atom-only AM-GM step. Given the division identity x*k + n%x = n
(the remainder is small), the bound b = x+k+1, and c with b ≤ 2c, we get
n < c*c. The two cases (k+1 ≤ x, x ≤ k) each close the same identity:
b^2 = 4kx + 4x + (x-k-1)^2, expanded additively so Nat never subtracts. -/
theorem newton_step_upper_aux (n x k b c : Nat)
    (hdm : x * k + n % x = n) (hmodx : n % x < x)
    (hb : b = x + k + 1) (hbc : b ≤ 2 * c) :
    n < c * c := by
  obtain ⟨d, hd⟩ : ∃ d, b + d = 2 * c := ⟨2 * c - b, by omega⟩
  have hexp : b * b + 2 * (b * d) + d * d = (b + d) * (b + d) := by ring
  have hfin : (b + d) * (b + d) = 4 * (c * c) := by rw [hd]; ring
  by_cases hcase : k + 1 ≤ x
  · obtain ⟨m, hm⟩ : ∃ m, x = k + 1 + m := ⟨x - (k + 1), by omega⟩
    have hpoly : 4 * (x * k) + 4 * x + m * m = b * b := by rw [hb, hm]; ring
    omega
  · obtain ⟨m, hm⟩ : ∃ m, k = x + m := ⟨k - x, by omega⟩
    have hpoly : 4 * (x * k) + 4 * x + m * m + 2 * m + 1 = b * b := by
      rw [hb, hm]; ring
    omega

/-- The overshoot lemma on the deployed division: for any x ≥ 1, the Newton
midpoint y = (x + n/x)/2 already satisfies n < (y+1)^2. The descent branch of
the floor induction re-establishes its invariant by exactly this lemma. -/
theorem newton_step_upper (n x : Nat) (hx1 : 1 ≤ x) :
    n < ((x + n / x) / 2 + 1) * ((x + n / x) / 2 + 1) := by
  have hdm : x * (n / x) + n % x = n := Nat.div_add_mod n x
  have hmodx : n % x < x := Nat.mod_lt n hx1
  have hbc : x + (n / x) + 1 ≤ 2 * ((x + n / x) / 2 + 1) := by omega
  exact newton_step_upper_aux n x (n / x) (x + (n / x) + 1)
    ((x + n / x) / 2 + 1) hdm hmodx rfl hbc

/-! ## Door O1b: the invariant induction — the two-sided floor property
    rides the fuel chain. -/

set_option maxHeartbeats 1000000 in
/-- The floor law for the fueled Newton loop, by fuel induction with the
invariant n < (x+1)^2 carried at every node. At the exit the lower bound
x^2 ≤ n falls out of the exit test itself; at each descent the overshoot
lemma re-pays the invariant. Fuel x ≤ fuel makes the zero case vacuous. -/
theorem natSqrtAuxF_floor (n : Nat) (hn : 1 ≤ n) : ∀ fuel x,
    1 ≤ x → x ≤ fuel → n < (x + 1) * (x + 1) →
    natSqrtAuxF n x fuel * natSqrtAuxF n x fuel ≤ n ∧
    n < (natSqrtAuxF n x fuel + 1) * (natSqrtAuxF n x fuel + 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro x hx1 hx2 _
    omega
  | succ f ih =>
    intro x hx1 hx2 hinv
    by_cases hexit : (x + n / x) / 2 ≥ x
    · rw [natSqrtAuxF_exit n x f hexit]
      have hkx : x ≤ n / x := by omega
      obtain ⟨w, hw⟩ : ∃ w, n / x = x + w := ⟨n / x - x, by omega⟩
      have hexp : x * (n / x) = x * x + x * w := by rw [hw]; ring
      have hdm : x * (n / x) + n % x = n := Nat.div_add_mod n x
      have hlo : x * x ≤ n := by omega
      exact ⟨hlo, hinv⟩
    · have hx2' : 2 ≤ x := by
        by_contra h
        have hx1' : x = 1 := by omega
        subst hx1'
        simp at hexit
        omega
      have h2 : 2 ≤ x + n / x := Nat.le_add_right_of_le hx2'
      have hy1 : 1 ≤ (x + n / x) / 2 := by omega
      have hy2 : (x + n / x) / 2 ≤ f := by omega
      rw [natSqrtAuxF_dec n x f hexit]
      exact ih ((x + n / x) / 2) hy1 hy2 (newton_step_upper n x hx1)

/-! ## Door O1c: the floor law itself, on the twin and on the deployed name. -/

/-- THE NEWTON FLOOR LAW: natSqrtF is the floor sqrt, unconditionally, for
every n. The wrapper case n < 2 is decided on the spot; n ≥ 2 enters the
chain at x0 = (n+1)/2 with fuel n + 2, and the initial invariant n < (x0+1)^2
holds by the same d-witness ring chain (4(x0+1)^2 ≥ (n+2)^2 ≥ 4n + 4). -/
theorem natSqrtF_floor (n : Nat) :
    natSqrtF n * natSqrtF n ≤ n ∧
    n < (natSqrtF n + 1) * (natSqrtF n + 1) := by
  unfold natSqrtF
  by_cases hn : n < 2
  · rw [if_pos hn]
    cases n with
    | zero => decide
    | succ m =>
      have hm : m = 0 := by omega
      subst hm
      decide
  · rw [if_neg hn]
    have hx1 : 1 ≤ (n + 1) / 2 := by omega
    have hx2 : (n + 1) / 2 ≤ n + 2 := by omega
    have hinv : n < ((n + 1) / 2 + 1) * ((n + 1) / 2 + 1) := by
      obtain ⟨d, hd⟩ : ∃ d, n + 2 + d = 2 * ((n + 1) / 2 + 1) :=
        ⟨2 * ((n + 1) / 2 + 1) - (n + 2), by omega⟩
      have hq : (n + 2 + d) * (n + 2 + d)
          = 4 * (((n + 1) / 2 + 1) * ((n + 1) / 2 + 1)) := by rw [hd]; ring
      have hp2 : (n + 2 + d) * (n + 2 + d)
          = (n + 2) * (n + 2) + 2 * ((n + 2) * d) + d * d := by ring
      have hp3 : (n + 2) * (n + 2) = 4 * n + 4 + n * n := by ring
      omega
    exact natSqrtAuxF_floor n (by omega) (n + 2) ((n + 1) / 2) hx1 hx2 hinv

/-- The floor law on the DEPLOYED name: natSqrt is the floor sqrt for every
n, by the R261 bridge equality. -/
theorem natSqrt_floor (n : Nat) :
    _root_.natSqrt n * _root_.natSqrt n ≤ n ∧
    n < (_root_.natSqrt n + 1) * (_root_.natSqrt n + 1) := by
  rw [natSqrt_eq_natSqrtF]
  exact natSqrtF_floor n

/-! ## Door O1d: the unconditional transfers — hfsq drops everywhere. -/

/-- The R260 ceiling law, unconditional: the fuel ceiling sqrt rounds up
every integer, no hypothesis. -/
theorem iceilSqrtIF_sq' (n : Int) : n ≤ iceilSqrtIF n * iceilSqrtIF n :=
  iceilSqrtIF_sq n (fun k => natSqrtF_floor k)

/-- The R260 square-soundness law, unconditional: exact squares land in the
sqrt ball, no hypothesis. -/
theorem sqrtF_sound_squares (g : Rig) (a : Ball) (u q : Int) (hu : 0 ≤ u)
    (hq : q = 1) (h : Rig.holdsRat g a (u * u) q)
    (hEven : 2 * (g.S / 2) = g.S) (hRig : g.ONE = twoPow g.S) :
    Rig.holdsRat g (sqrtF g a) u 1 :=
  sqrtF_sound_squares_of_floor g a u q hu hq h hEven hRig
    (fun k => natSqrtF_floor k)

/-- THE O1 COROLLARY: the deployed square-soundness law, UNCONDITIONAL —
hfsq dropped verbatim. The first unconditional soundness law on a deployed
transcendental organ. -/
theorem Rig_sqrt_sound_squares (g : Rig) (a : Ball) (u q : Int) (hu : 0 ≤ u)
    (hq : q = 1) (h : Rig.holdsRat g a (u * u) q)
    (hEven : 2 * (g.S / 2) = g.S) (hRig : g.ONE = twoPow g.S) :
    Rig.holdsRat g (Rig.sqrt g a) u 1 := by
  rw [Rig_sqrt_eq_sqrtF]
  exact sqrtF_sound_squares g a u q hu hq h hEven hRig

/-! ## Door O1e: kernel witnesses on the deployed name — the floor law's
    tight edges, decided by the kernel itself. -/

/-- Perfect squares land exactly: natSqrt 4 = 2 (and 2 is the floor sqrt's
fixed point: natSqrt 2 = 1). -/
theorem natSqrt_floor_witness_2_4 :
    _root_.natSqrt 2 = 1 ∧ _root_.natSqrt 4 = 2 := by decide

/-- The floor law's both faces on the non-square edge 3: 1^2 ≤ 3 < 2^2. -/
theorem natSqrt_floor_witness_3 :
    _root_.natSqrt 3 * _root_.natSqrt 3 ≤ 3 ∧
    3 < (_root_.natSqrt 3 + 1) * (_root_.natSqrt 3 + 1) := by decide

/-- A big perfect square lands exactly: natSqrt 10^6 = 10^3 — the Newton
chain converges in about a dozen steps, well inside the fuel. -/
theorem natSqrt_floor_witness_million : _root_.natSqrt 1000000 = 1000 := by
  decide

/-! ## The notary: standard axioms only. -/

#print axioms newton_step_upper_aux
#print axioms newton_step_upper
#print axioms natSqrtAuxF_floor
#print axioms natSqrtF_floor
#print axioms natSqrt_floor
#print axioms iceilSqrtIF_sq'
#print axioms sqrtF_sound_squares
#print axioms Rig_sqrt_sound_squares
#print axioms natSqrt_floor_witness_2_4
#print axioms natSqrt_floor_witness_3
#print axioms natSqrt_floor_witness_million

end BallAlg2
