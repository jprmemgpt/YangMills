/-
  YangMills / DualBook / R280 — THE PI FRONT PRIME (irreducible form)
  Target path: YangMills/DualBook/BallAlgebra22.lean

  Provenance (Gen, the 241st ask, Sun 2026-12-06, CT):
  - Baseline: C99 snapshot pin 24d05e80ad0353e01fbb5fe7c06d3bc1.
  - Egress fence standing this window (codeload/elan both refused,
    ONE-PROBE EXIT taken): no local compile available; compile is owed to
    Monty, per the standing author-and-bank pattern. NOTHING is pushed to
    GitHub until Papa's word.
  - Green layer underneath: R279 at 461dae3 (BallAlgebra21, FullComposite
    18,482 jobs, 0 errors, 0 unsolved, notary 7/7 clean, zero drift on the
    six back-files). This module imports that layer and adds exactly one
    rung.

  THE RUNG (irreducible):
  With log primed (R277), exp primed (R278), and sin/cos primed (R279),
  the front door left standing is THE PI DOOR: the deployed door
  Rig_piMachin_real' (B13, green at the f4baedf chain) takes eight
  premises — hRig, hremmA, hatnA, hguardA, hremmB, hatnB, hguardB.
  R280 derives THE FOUR ANALYSIS ROWS on deployed-green links alone:
  hremmA/hremmB (the atanRemB midpoint signs at 1/5 and 1/239) by the
  R277 walk-term/mul/div chain from the ofRat midpoints; hatnA/hatnB
  (the 96-term atan partial-sum hulls) by the alternating-series laws —
  the B15 private twins re-derived per the PRIVATE-DOES-NOT-EXPORT
  clause, the pairing bound born in the house. The two mag guards stay
  on the face by design — fuel-class scale rows, the R278 hdom
  precedent: they fail at S = 0 and hold for S ≥ 1, and the bonus rows
  r280_guardA_of_fuel / r280_guardB_of_fuel discharge both from
  (1 : ℕ) ≤ g.S alone. The prime's face carries hRig, hguardA, hguardB —
  hremmA, hatnA, hremmB, hatnB gone. The composition twins
  Rig_sin_front_prime' / Rig_cos_front_prime' then kill hpi at
  piB := Rig.pi g: with R280 ALL FIVE FRONT DOORS (log, exp, sin, cos,
  pi) ARE PRIMED.

  Notary (I): 9 theorems, expected [propext, Classical.choice, Quot.sound].
-/

import Mathlib
import YangMills.DualBook.BallAlgebra21

set_option maxHeartbeats 1000000

namespace BallAlg2

/-! ## Section A: the house faces — the walk's value twins and the
parity stones (the B15 private twins re-derived here per the
PRIVATE-DOES-NOT-EXPORT clause; the proofs are the deployed ones). -/

/-- The value twin of the term component (carried from R272/R273):
genTermVal κ τ0 n = τ0 · κ^n, one equation per step. -/

private theorem genTermVal_eq_pow (κ τ0 : ℝ) : ∀ n,
    genTermVal κ τ0 n = τ0 * κ ^ n := by
  intro n
  induction n with
  | zero => simp [genTermVal]
  | succ n ih => simp only [genTermVal]; rw [ih, pow_succ]; ring

/-- The even-parity power fact: (-1)^(2k) = 1, by the pow_mul route. -/

private theorem neg_one_pow_two_mul (k : ℕ) : (-1:ℝ) ^ (2 * k) = 1 := by
  rw [pow_mul]; norm_num

/-- The odd-parity power fact: (-1)^(2k+1) = -1, one pow_succ down. -/

private theorem neg_one_pow_two_mul_succ (k : ℕ) :
    (-1:ℝ) ^ (2 * k + 1) = (-1:ℝ) := by
  rw [pow_succ, neg_one_pow_two_mul]; norm_num

/-- THE SIGN CONVERSION: the walk's alternation flag reads
(if k % 2 == 0 then -1 else 1); the series' sign is (-1)^(k+1).
The two agree — the parity split by omega on n/2, both faces by the
pow_mul/pow_succ parity facts above. -/

private theorem sign_of_mod_two (n : ℕ) :
    (if n % 2 == 0 then (-1:ℝ) else (1:ℝ)) = (-1:ℝ) ^ (n + 1) := by
  rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with h | h
  · have hn2 : n = 2 * (n / 2) := by omega
    rw [if_pos (by rw [h]; rfl), hn2]
    exact (neg_one_pow_two_mul_succ (n / 2)).symm
  · have hn2 : n = 2 * (n / 2) + 1 := by omega
    rw [if_neg (by rw [h]; decide), hn2]
    have hrw : 2 * (n / 2) + 1 + 1 = 2 * ((n / 2) + 1) := by ring
    rw [hrw]
    exact (neg_one_pow_two_mul ((n / 2) + 1)).symm

/-! ## Section B: the walked atan partial sum — the deployed 96-step
loop IS the 97-term atan front, then the finset bridge to Mathlib's
indexing. -/

/-- THE WALKED ATAN PARTIAL SUM: the deployed 96-step atan loop
(initial q, denominators 2(k+1)+1, alternation k%2==0) equals
q plus the accumulated signed summands — one genSumVal equation per
step, the deployed unfold idiom, the alternation carried through. -/

private theorem r280_genSumVal_atan_partial (q : ℝ) : ∀ n,
    genSumVal (q * q) q q (fun k => 2 * (k + 1) + 1)
        (fun k => k % 2 == 0) n
      = q + ∑ k ∈ Finset.range n,
          (if k % 2 == 0 then (-1:ℝ) else (1:ℝ))
            * q ^ (2 * k + 3) / ((2 * k + 3 : Int) : ℝ) := by
  intro n
  induction n with
  | zero =>
    first
    | rfl
    | (simp only [genSumVal, Finset.range_zero, Finset.sum_empty, add_zero])
  | succ n ih =>
    have eS : genSumVal (q * q) q q (fun k => 2 * (k + 1) + 1)
          (fun k => k % 2 == 0) (n + 1)
        = genSumVal (q * q) q q (fun k => 2 * (k + 1) + 1)
            (fun k => k % 2 == 0) n
          + (if n % 2 == 0 then (-1:ℝ) else (1:ℝ))
            * (genTermVal (q * q) q n * (q * q)
              / ((2 * (n + 1) + 1 : Int) : ℝ)) := by
      simp only [genSumVal]
      by_cases hn : n % 2 == 0
      · rw [if_pos hn, if_pos hn]; ring
      · rw [if_neg hn, if_neg hn]; ring
    have hidx : ((2 : Int) * (n + 1) + 1) = ((2 : Int) * n + 3) := by omega
    have hp : q * (q * q) ^ n * (q * q) = q ^ (2 * n + 3) := by
      rw [← pow_two, ← pow_mul, pow_add]
      ring
    have hte : genTermVal (q * q) q n * (q * q)
          / ((2 * (n + 1) + 1 : Int) : ℝ)
        = q ^ (2 * n + 3) / ((2 * n + 3 : Int) : ℝ) := by
      rw [genTermVal_eq_pow, hidx, hp]
    rw [eS, ih, Finset.sum_range_succ, hte]
    ring

/-- The cast bridge: the walk's Int-literal denominator IS the Nat
denator the master series uses. -/

private theorem r280_int_cast_nat (k : ℕ) :
    ((2 * k + 3 : Int) : ℝ) = ((2 * k + 3 : ℕ) : ℝ) := by
  push_cast; rfl

/-- THE ATAN FINITE BRIDGE: the walked 96-step atan sum IS
∑_{m<97} (-1)^m·q^(2m+1)/(2m+1) — the sign converted once by
sign_of_mod_two, the denominators by the cast bridge, the indexing by
a two-peel induction (sum_range_succ both sides). -/

private theorem r280_atan_finset_bridge (q : ℝ) :
    q + ∑ k ∈ Finset.range 96,
        (if k % 2 == 0 then (-1:ℝ) else (1:ℝ))
          * q ^ (2 * k + 3) / ((2 * k + 3 : Int) : ℝ)
      = ∑ m ∈ Finset.range 97,
          (-1:ℝ) ^ m * q ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ) := by
  have key : ∀ N : ℕ,
      q + ∑ k ∈ Finset.range N,
          (if k % 2 == 0 then (-1:ℝ) else (1:ℝ))
            * q ^ (2 * k + 3) / ((2 * k + 3 : Int) : ℝ)
        = ∑ m ∈ Finset.range (N + 1),
            (-1:ℝ) ^ m * q ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ) := by
    intro N
    induction N with
    | zero =>
      first
      | simp
      | (simp [Nat.cast_one])
      | norm_num
    | succ n ih =>
      have hF :
          (if n % 2 == 0 then (-1:ℝ) else (1:ℝ))
            * q ^ (2 * n + 3) / ((2 * n + 3 : Int) : ℝ)
          = (-1:ℝ) ^ (n + 1) * q ^ (2 * (n + 1) + 1)
              / ((2 * (n + 1) + 1 : ℕ) : ℝ) := by
        rw [sign_of_mod_two n, r280_int_cast_nat n,
          show 2 * n + 3 = 2 * (n + 1) + 1 from by omega]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, hF]
      linarith
  exact key 96

/-! ## Section C: the pairing instruments — the alternating-series
laws (the B15 private twins re-derived here per the
PRIVATE-DOES-NOT-EXPORT clause; the proofs are the deployed ones). -/

/-- THE PAIRING INSTRUMENT: an alternating series with nonnegative
adjacent-decreasing magnitudes has NONNEGATIVE sum — every even-odd
pair cancels to a nonnegative stone, and the whole sum is the sum of
the pairs. -/

private theorem alt_sum_nonneg {d : ℕ → ℝ} {M : ℝ}
    (hT : HasSum (fun n => (-1:ℝ) ^ n * d n) M)
    (hdd : ∀ n, d (n + 1) ≤ d n) :
    (0:ℝ) ≤ M := by
  have hz : ∀ (g : ZMod 2 → ℝ), ∑ j : ZMod 2, g j = g 0 + g 1 := by
    intro g
    exact Fin.sum_univ_two g
  have hE : HasSum ((fun n => (-1:ℝ) ^ n * d n)
      ∘ ((Nat.divModEquiv 2).symm : ℕ × ZMod 2 → ℕ)) M :=
    ((Nat.divModEquiv 2).symm.hasSum_iff).mpr hT
  have hF : HasSum (fun x : ℕ => ∑ j : ZMod 2,
      ((fun n => (-1:ℝ) ^ n * d n)
        ∘ ((Nat.divModEquiv 2).symm : ℕ × ZMod 2 → ℕ)) (x, j)) M :=
    hE.prod_fiberwise (fun k => hasSum_fintype _)
  have hpt : ∀ x : ℕ, ∑ j : ZMod 2,
      ((fun n => (-1:ℝ) ^ n * d n)
        ∘ ((Nat.divModEquiv 2).symm : ℕ × ZMod 2 → ℕ)) (x, j)
      = d (2 * x) - d (2 * x + 1) := by
    intro x
    have e0 : ((Nat.divModEquiv 2).symm : ℕ × ZMod 2 → ℕ) (x, (0:ZMod 2))
        = 2 * x := by simp [Nat.divModEquiv]; change x * 2 + 0 = 2 * x; omega
    have e1 : ((Nat.divModEquiv 2).symm : ℕ × ZMod 2 → ℕ) (x, (1:ZMod 2))
        = 2 * x + 1 := by simp [Nat.divModEquiv]; change x * 2 + 1 = 2 * x + 1; omega
    simp only [Function.comp_def, hz]
    rw [e0, e1, neg_one_pow_two_mul x, neg_one_pow_two_mul_succ x]
    ring
  have hFeq : (fun x : ℕ => ∑ j : ZMod 2,
      ((fun n => (-1:ℝ) ^ n * d n)
        ∘ ((Nat.divModEquiv 2).symm : ℕ × ZMod 2 → ℕ)) (x, j))
      = fun x => d (2 * x) - d (2 * x + 1) := funext hpt
  rw [hFeq] at hF
  rw [← hF.tsum_eq]
  exact tsum_nonneg (fun x => sub_nonneg.2 (hdd (2 * x)))

/-- THE ALTERNATING-TAIL BOUND: |L| ≤ d 0 — the first omitted term
caps the whole infinite swing. The lower face by the pairing, the
upper face by the SAME pairing on the shift-by-one series
(hasSum_nat_add_iff', deployed-green), the absolute value falls
between. THE SIGN MAY BE EITHER OF TWO; THE SIZE IS ONE. -/

private theorem alt_tail_abs_le {d : ℕ → ℝ} {L : ℝ}
    (hT : HasSum (fun n => (-1:ℝ) ^ n * d n) L)
    (hd0 : ∀ n, (0:ℝ) ≤ d n) (hdd : ∀ n, d (n + 1) ≤ d n) :
    |L| ≤ d 0 := by
  have h1 : (0:ℝ) ≤ L := alt_sum_nonneg hT hdd
  have hv : ∑ i ∈ Finset.range 1, (-1:ℝ) ^ i * d i = d 0 := by
    simp [Finset.sum_range_succ]
  have HS := (hasSum_nat_add_iff' 1).mpr hT
  rw [hv] at HS
  have HS2 := HS.neg
  rw [show -(L - d 0) = d 0 - L from by ring] at HS2
  have HS3 : HasSum (fun n => (-1:ℝ) ^ n * d (n + 1)) (d 0 - L) := by
    convert HS2 using 1
    funext n
    rw [pow_succ]; ring
  have h2 : (0:ℝ) ≤ d 0 - L :=
    alt_sum_nonneg (d := fun n => d (n + 1)) HS3 (fun n => hdd (n + 1))
  exact abs_le.2 ⟨by linarith [h1, hd0 0], by linarith⟩

/-! ## Section D: the decrease row — the atan magnitudes fall
pairwise on 0 < q ≤ 1. -/

/-- THE ATAN ADJACENT-DECREASE STONE: for 0 < q ≤ 1 the atan terms
decrease — q^(2n+197)/(2n+197) ≤ q^(2n+195)/(2n+195) — because the
square cannot outrun the denominators: q²·(2n+195) ≤ 2n+197,
cross-multiplied through div_le_div_iff₀ (the deployed R273 route),
the split power by pow_add/pow_two. -/

private theorem r280_atan_pair_dec (q : ℝ) (hq0 : (0:ℝ) ≤ q)
    (hq1 : q ≤ 1) (n : ℕ) :
    q ^ (2 * n + 197) / ((2 * n + 197 : ℕ) : ℝ)
      ≤ q ^ (2 * n + 195) / ((2 * n + 195 : ℕ) : ℝ) := by
  have hd1 : (0:ℝ) < ((2 * n + 195 : ℕ) : ℝ) :=
    by exact_mod_cast (by omega : (0:ℕ) < 2 * n + 195)
  have hd2 : (0:ℝ) < ((2 * n + 197 : ℕ) : ℝ) :=
    by exact_mod_cast (by omega : (0:ℕ) < 2 * n + 197)
  have hsq : q * q ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hq1 hq0
    rw [mul_one] at h
    linarith
  have hkey : (q * q) * ((2 * n + 195 : ℕ) : ℝ)
      ≤ ((2 * n + 197 : ℕ) : ℝ) := by
    have hD1 : (0:ℝ) ≤ ((2 * n + 195 : ℕ) : ℝ) := hd1.le
    have hA : (q * q) * ((2 * n + 195 : ℕ) : ℝ)
        ≤ 1 * ((2 * n + 195 : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hsq hD1
    have hB : 1 * ((2 * n + 195 : ℕ) : ℝ)
        ≤ ((2 * n + 197 : ℕ) : ℝ) := by exact_mod_cast (by omega)
    linarith
  have hP : (0:ℝ) ≤ q ^ (2 * n + 195) := pow_nonneg hq0 _
  have hp2 : q ^ (2 * n + 197) = q ^ (2 * n + 195) * (q * q) := by
    rw [show 2 * n + 197 = (2 * n + 195) + 2 from by omega, pow_add, pow_two]
  rw [div_le_div_iff₀ hd2 hd1, hp2]
  calc (q ^ (2 * n + 195) * (q * q)) * ((2 * n + 195 : ℕ) : ℝ)
      = q ^ (2 * n + 195) * ((q * q) * ((2 * n + 195 : ℕ) : ℝ)) := by ring
    _ ≤ q ^ (2 * n + 195) * ((2 * n + 197 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hkey hP

/-! ## Section E: the atan hull — the 96-step walked sum is within the
first omitted term of Real.arctan on 0 < q < 1. -/

/-- THE ATAN HULL: |arctan q - the walked 96-step sum| ≤ term97 · q²/195.
The master sum is Real.hasSum_arctan (R1, named risk), hasSum_nat_add_iff'
peels 97 terms, the sign flip (-1)^(n+97) factors by the house parity
stones, alt_tail_abs_le caps the swing at the first omitted term, and
the endgame reconciles the first omitted term with the genTermVal face
the B13 door asks for. -/

private theorem r280_atan_fin_hull (q : ℝ) (h0 : (0:ℝ) < q) (h1 : q < 1) :
    |Real.arctan q
      - genSumVal (q * q) q q (fun k => 2 * (k + 1) + 1)
          (fun k => k % 2 == 0) 96|
      ≤ genTermVal (q * q) q 96 * (q * q) / 195 := by
  have hq0 : (0:ℝ) ≤ q := h0.le
  have hq1 : q ≤ 1 := h1.le
  have hhs : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hq0]; exact h1
  have H : HasSum
      (fun m => (-1:ℝ) ^ m * q ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ))
      (Real.arctan q) :=
    Real.hasSum_arctan hhs
  have HT := (hasSum_nat_add_iff' 97).mpr H
  have hEq1 : ∀ n : ℕ,
      (-1:ℝ) ^ (n + 97)
        * q ^ (2 * (n + 97) + 1) / ((2 * (n + 97) + 1 : ℕ) : ℝ)
      = -((-1:ℝ) ^ n
          * (q ^ (2 * n + 195) / ((2 * n + 195 : ℕ) : ℝ))) := by
    intro n
    have hA : (-1:ℝ) ^ (n + 97) = (-1:ℝ) ^ n * (-1:ℝ) ^ 97 :=
      pow_add (-1:ℝ) n 97
    have hB : (-1:ℝ) ^ 97 = (-1:ℝ) := by
      rw [show (97:ℕ) = 2 * 48 + 1 from by norm_num]
      exact neg_one_pow_two_mul_succ 48
    have hC : 2 * (n + 97) + 1 = 2 * n + 195 := by omega
    rw [hA, hB, hC]
    ring
  have H1 : HasSum
      (fun n => -((-1:ℝ) ^ n * (q ^ (2 * n + 195) / ((2 * n + 195 : ℕ) : ℝ))))
      (Real.arctan q
        - ∑ m ∈ Finset.range 97,
            (-1:ℝ) ^ m * q ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ)) := by
    convert HT using 1
    funext n
    exact (hEq1 n).symm
  have H2 := H1.neg
  have HA : HasSum
      (fun n => (-1:ℝ) ^ n * (q ^ (2 * n + 195) / ((2 * n + 195 : ℕ) : ℝ)))
      ((∑ m ∈ Finset.range 97,
          (-1:ℝ) ^ m * q ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ))
        - Real.arctan q) := by
    convert H2 using 1
    · funext n; ring
    · ring
  have hd0 : ∀ n : ℕ,
      (0:ℝ) ≤ q ^ (2 * n + 195) / ((2 * n + 195 : ℕ) : ℝ) := by
    intro n
    exact div_nonneg (pow_nonneg hq0 (2 * n + 195))
      (by exact_mod_cast (by omega : (0:ℕ) ≤ 2 * n + 195))
  have hdd : ∀ n : ℕ,
      q ^ (2 * (n + 1) + 195) / ((2 * (n + 1) + 195 : ℕ) : ℝ)
        ≤ q ^ (2 * n + 195) / ((2 * n + 195 : ℕ) : ℝ) := by
    intro n
    have h := r280_atan_pair_dec q hq0 hq1 n
    rw [show 2 * n + 197 = 2 * (n + 1) + 195 from by omega] at h
    exact h
  have hLe := alt_tail_abs_le HA hd0 hdd
  have hd0v : q ^ (2 * 0 + 195) / ((2 * 0 + 195 : ℕ) : ℝ)
      = q ^ 195 / 195 := by
    rw [show 2 * 0 + 195 = 195 from by norm_num]
    push_cast; rfl
  have hG : genTermVal (q * q) q 96 * (q * q) = q ^ 195 := by
    rw [genTermVal_eq_pow]
    have hp : q * (q * q) ^ 96 * (q * q) = q ^ (2 * 96 + 3) := by
      rw [← pow_two, ← pow_mul, pow_add]
      ring
    rw [hp, show 2 * 96 + 3 = 195 from by norm_num]
  rw [hd0v, ← hG] at hLe
  have hS : genSumVal (q * q) q q (fun k => 2 * (k + 1) + 1)
      (fun k => k % 2 == 0) 96
      = ∑ m ∈ Finset.range 97,
          (-1:ℝ) ^ m * q ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ) := by
    rw [r280_genSumVal_atan_partial q 96]
    exact r280_atan_finset_bridge q
  rw [hS, abs_sub_comm]
  exact hLe

/-! ## Section F: the machine rows — the ofRat midpoints and the
atanRemB midpoint sign. -/

/-- THE OFRAT MIDPOINT HELPER: the ball at 1/q with nonnegative floor
and ceil components has nonnegative midpoint and radius — the midpoint
by the deployed tdiv2 stone, the radius by the same stone over the
nonnegative ceil-floor width. -/

private theorem r280_ofRat_pos_of (g : Rig) (q : Int)
    (hF : (0 : Int) ≤ floorDiv (1 * g.ONE) q)
    (hC : (0 : Int) ≤ ceilDiv (1 * g.ONE) q)
    (hge : floorDiv (1 * g.ONE) q ≤ ceilDiv (1 * g.ONE) q) :
    (0 : Int) ≤ (Rig.ofRat g 1 q).m ∧ (0 : Int) ≤ (Rig.ofRat g 1 q).r := by
  have hm : (Rig.ofRat g 1 q).m
      = tdiv2 (floorDiv (1 * g.ONE) q + ceilDiv (1 * g.ONE) q) := rfl
  have hr : (Rig.ofRat g 1 q).r
      = tdiv2 (ceilDiv (1 * g.ONE) q - floorDiv (1 * g.ONE) q) + 1 := rfl
  refine ⟨?_, ?_⟩
  · rw [hm]
    exact r277_tdiv2_nonneg _ (by omega)
  · rw [hr]
    have h := r277_tdiv2_nonneg
      (ceilDiv (1 * g.ONE) q - floorDiv (1 * g.ONE) q) (by omega)
    omega

/-- THE 1/5 MIDPOINT ROW: the ball at 1/5 has nonneg midpoint and
radius — the floor/ceil nonneg pair by the R277 deployed rows, the
width order by the specs at the numeral 5. -/

theorem r280_ofRat_5_pos (g : Rig) (hRig : g.ONE = twoPow g.S) :
    (0 : Int) ≤ (Rig.ofRat g 1 5).m ∧ (0 : Int) ≤ (Rig.ofRat g 1 5).r := by
  have hOne : (0 : Int) < g.ONE := by rw [hRig]; exact twoPow_pos g.S
  have hq : (0 : Int) < 5 := by norm_num
  have hF0 := r277_floorDiv_nonneg (1 * g.ONE) 5 hq (by omega)
  have hC0 := r277_ceilDiv_nonneg (1 * g.ONE) 5 hq (by omega)
  have hge : floorDiv (1 * g.ONE) 5 ≤ ceilDiv (1 * g.ONE) 5 := by
    have h1 := floorDiv_pos_spec (1 * g.ONE) 5 hq
    have h2 := ceilDiv_pos_spec (1 * g.ONE) 5 hq
    omega
  exact r280_ofRat_pos_of g 5 hF0 hC0 hge

/-- THE 1/239 MIDPOINT ROW: the same stone at Machin's far address. -/

theorem r280_ofRat_239_pos (g : Rig) (hRig : g.ONE = twoPow g.S) :
    (0 : Int) ≤ (Rig.ofRat g 1 239).m
      ∧ (0 : Int) ≤ (Rig.ofRat g 1 239).r := by
  have hOne : (0 : Int) < g.ONE := by rw [hRig]; exact twoPow_pos g.S
  have hq : (0 : Int) < 239 := by norm_num
  have hF0 := r277_floorDiv_nonneg (1 * g.ONE) 239 hq (by omega)
  have hC0 := r277_ceilDiv_nonneg (1 * g.ONE) 239 hq (by omega)
  have hge : floorDiv (1 * g.ONE) 239 ≤ ceilDiv (1 * g.ONE) 239 := by
    have h1 := floorDiv_pos_spec (1 * g.ONE) 239 hq
    have h2 := ceilDiv_pos_spec (1 * g.ONE) 239 hq
    omega
  exact r280_ofRat_pos_of g 239 hF0 hC0 hge

/-- THE ATANREM MACHINE ROW: the deployed rem ball term96·x²/195 keeps
a nonneg midpoint whenever x does — the walk-term sign by the R277
deployed pair at n = 96, the two muls by the R277 mid/radius pairs,
the division by the 195-guard (195·ONE > 0 by mul_pos). -/

theorem r280_atanRemB_mid_nonneg (g : Rig) (x : Ball)
    (hRig : g.ONE = twoPow g.S)
    (hxm : (0 : Int) ≤ x.m) (hxr : (0 : Int) ≤ x.r) :
    (0 : Int) ≤ (atanRemB g x).m := by
  have hOne : (0 : Int) < g.ONE := by rw [hRig]; exact twoPow_pos g.S
  have hxxm : (0 : Int) ≤ (Rig.mul g x x).m :=
    r277_mul_mid_nonneg g x x hRig hxm hxm
  have hxxr : (2 : Int) ≤ (Rig.mul g x x).r :=
    r277_mul_r_pos g x x hRig hxr hxr
  unfold atanRemB atanWalk
  set T := (walk (genStep g (Rig.mul g x x)
      (fun k => 2 * (k + 1) + 1) (fun k => k % 2 == 0))
      (List.range 96) (x, x)).1 with hT
  have htm : (0 : Int) ≤ T.m :=
    r277_walk_term_mid_nonneg g (Rig.mul g x x)
      (fun k => 2 * (k + 1) + 1) (fun k => k % 2 == 0) (x, x)
      hRig hxxm hxm 96
  have htr : (0 : Int) ≤ T.r :=
    r277_walk_term_r_nonneg g (Rig.mul g x x)
      (fun k => 2 * (k + 1) + 1) (fun k => k % 2 == 0) (x, x)
      hRig (by omega) hxr 96
  have hNm : (0 : Int) ≤ (Rig.mul g T (Rig.mul g x x)).m :=
    r277_mul_mid_nonneg g T (Rig.mul g x x) hRig htm hxxm
  have hNr : (2 : Int) ≤ (Rig.mul g T (Rig.mul g x x)).r :=
    r277_mul_r_pos g T (Rig.mul g x x) hRig htr (by omega)
  have hNr0 : (0 : Int) ≤ (Rig.mul g T (Rig.mul g x x)).r := by omega
  have hd0 : (0 : Int) ≤ (Rig.ofInt g 195).r := by
    rw [r277_ofInt_r]
  have hguard : (Rig.ofInt g 195).m > (Rig.ofInt g 195).r := by
    rw [r277_ofInt_m, r277_ofInt_r]
    exact mul_pos (by norm_num : (0 : Int) < 195) hOne
  exact r277_div_mid_nonneg g
    (Rig.mul g T (Rig.mul g x x)) (Rig.ofInt g 195) hRig hNm hNr0 hd0 hguard

/-! ## Section G: the fuel bonus — the mag guards hold from S ≥ 1. -/

/-- THE A-GUARD FUEL ROW: at S ≥ 1 the 1/5 ball's mag never passes
the deployed guard floor shrI ONE 1 + shrI ONE 10. The S = 1 rim is
all-numeral (decide); at S ≥ 2 the specs at the numeral 5 pin the
floor/ceil pair, the radius dies by the ceil-floor parity decide (the
R277 radius dance), and omega owns the whole linear floor. -/

theorem r280_guardA_of_fuel (g : Rig) (hRig : g.ONE = twoPow g.S)
    (hS : (1 : Nat) ≤ g.S) :
    ¬ (Rig.mag g (Rig.ofRat g 1 5)
      > shrI g.ONE 1 + shrI g.ONE 10) := by
  have hOne : (0 : Int) < g.ONE := by rw [hRig]; exact twoPow_pos g.S
  have hT1 : twoPow 1 = 2 := by unfold twoPow; rfl
  have hT10 : twoPow 10 = 1024 := by unfold twoPow; rfl
  by_cases hS1 : g.S = 1
  · have hE : g.ONE = 2 := by rw [hRig, hS1, hT1]
    unfold Rig.ofRat Rig.mag
    rw [hE]
    first
    | decide
    | (norm_num; decide)
    | (simp only [Nat.cast_ofNat]; decide)
  · have hS2 : (2 : Nat) ≤ g.S := by omega
    have h4 : (4 : Int) ≤ g.ONE := by
      have h1 : (2 : ℕ) ^ 2 ≤ (2 : ℕ) ^ g.S :=
        Nat.pow_le_pow_right (by omega : 0 < 2) hS2
      rw [hRig]; unfold twoPow; exact_mod_cast h1
    have hq : (0 : Int) < 5 := by norm_num
    have hF := floorDiv_pos_spec (1 * g.ONE) 5 hq
    have hC := ceilDiv_pos_spec (1 * g.ONE) 5 hq
    have hF0 := r277_floorDiv_nonneg (1 * g.ONE) 5 hq (by omega)
    have hC0 := r277_ceilDiv_nonneg (1 * g.ONE) 5 hq (by omega)
    have hShr1 : shrI g.ONE 1 = floorDiv g.ONE 2 := by rw [shrI, hT1]
    have hShr10 : shrI g.ONE 10 = floorDiv g.ONE 1024 := by rw [shrI, hT10]
    have hB1 := floorDiv_pos_spec g.ONE 2 (by norm_num)
    have hB10 := floorDiv_pos_spec g.ONE 1024 (by norm_num)
    have hm : (Rig.ofRat g 1 5).m
        = tdiv2 (floorDiv (1 * g.ONE) 5 + ceilDiv (1 * g.ONE) 5) := rfl
    have hr : (Rig.ofRat g 1 5).r
        = tdiv2 (ceilDiv (1 * g.ONE) 5 - floorDiv (1 * g.ONE) 5) + 1 := rfl
    have hrv : tdiv2 (ceilDiv (1 * g.ONE) 5 - floorDiv (1 * g.ONE) 5)
        = 0 := by
      rcases (by omega : ceilDiv (1 * g.ONE) 5 - floorDiv (1 * g.ONE) 5 = 0
          ∨ ceilDiv (1 * g.ONE) 5 - floorDiv (1 * g.ONE) 5 = 1) with h | h
      · rw [h, show tdiv2 0 = 0 from by decide]
      · rw [h, show tdiv2 1 = 0 from by decide]
    push_neg
    unfold Rig.mag
    rw [hm, hr, hrv, iabs_eq_abs]
    rw [hShr1, hShr10]
    have hM := tdiv2_bounds (floorDiv (1 * g.ONE) 5
      + ceilDiv (1 * g.ONE) 5)
    have hM0 : (0 : Int) ≤ tdiv2 (floorDiv (1 * g.ONE) 5
      + ceilDiv (1 * g.ONE) 5) := by omega
    rw [abs_of_nonneg hM0]
    omega

/-- THE B-GUARD FUEL ROW: the same stone at Machin's far address —
the S = 1 rim numeral, the S ≥ 2 rim owned by omega over the specs at
the numeral 239. -/

theorem r280_guardB_of_fuel (g : Rig) (hRig : g.ONE = twoPow g.S)
    (hS : (1 : Nat) ≤ g.S) :
    ¬ (Rig.mag g (Rig.ofRat g 1 239)
      > shrI g.ONE 1 + shrI g.ONE 10) := by
  have hOne : (0 : Int) < g.ONE := by rw [hRig]; exact twoPow_pos g.S
  have hT1 : twoPow 1 = 2 := by unfold twoPow; rfl
  have hT10 : twoPow 10 = 1024 := by unfold twoPow; rfl
  by_cases hS1 : g.S = 1
  · have hE : g.ONE = 2 := by rw [hRig, hS1, hT1]
    unfold Rig.ofRat Rig.mag
    rw [hE]
    first
    | decide
    | (norm_num; decide)
    | (simp only [Nat.cast_ofNat]; decide)
  · have hS2 : (2 : Nat) ≤ g.S := by omega
    have h4 : (4 : Int) ≤ g.ONE := by
      have h1 : (2 : ℕ) ^ 2 ≤ (2 : ℕ) ^ g.S :=
        Nat.pow_le_pow_right (by omega : 0 < 2) hS2
      rw [hRig]; unfold twoPow; exact_mod_cast h1
    have hq : (0 : Int) < 239 := by norm_num
    have hF := floorDiv_pos_spec (1 * g.ONE) 239 hq
    have hC := ceilDiv_pos_spec (1 * g.ONE) 239 hq
    have hF0 := r277_floorDiv_nonneg (1 * g.ONE) 239 hq (by omega)
    have hC0 := r277_ceilDiv_nonneg (1 * g.ONE) 239 hq (by omega)
    have hShr1 : shrI g.ONE 1 = floorDiv g.ONE 2 := by rw [shrI, hT1]
    have hShr10 : shrI g.ONE 10 = floorDiv g.ONE 1024 := by rw [shrI, hT10]
    have hB1 := floorDiv_pos_spec g.ONE 2 (by norm_num)
    have hB10 := floorDiv_pos_spec g.ONE 1024 (by norm_num)
    have hm : (Rig.ofRat g 1 239).m
        = tdiv2 (floorDiv (1 * g.ONE) 239 + ceilDiv (1 * g.ONE) 239) := rfl
    have hr : (Rig.ofRat g 1 239).r
        = tdiv2 (ceilDiv (1 * g.ONE) 239 - floorDiv (1 * g.ONE) 239) + 1 := rfl
    have hrv : tdiv2 (ceilDiv (1 * g.ONE) 239 - floorDiv (1 * g.ONE) 239)
        = 0 := by
      rcases (by omega : ceilDiv (1 * g.ONE) 239
          - floorDiv (1 * g.ONE) 239 = 0
          ∨ ceilDiv (1 * g.ONE) 239 - floorDiv (1 * g.ONE) 239 = 1) with h | h
      · rw [h, show tdiv2 0 = 0 from by decide]
      · rw [h, show tdiv2 1 = 0 from by decide]
    push_neg
    unfold Rig.mag
    rw [hm, hr, hrv, iabs_eq_abs]
    rw [hShr1, hShr10]
    have hM := tdiv2_bounds (floorDiv (1 * g.ONE) 239
      + ceilDiv (1 * g.ONE) 239)
    have hM0 : (0 : Int) ≤ tdiv2 (floorDiv (1 * g.ONE) 239
      + ceilDiv (1 * g.ONE) 239) := by omega
    rw [abs_of_nonneg hM0]
    omega

/-- THE FUEL CONJUNCTION: both mag guards at once, from S ≥ 1 alone. -/

theorem r280_guards_of_fuel (g : Rig) (hRig : g.ONE = twoPow g.S)
    (hS : (1 : Nat) ≤ g.S) :
    ¬ (Rig.mag g (Rig.ofRat g 1 5) > shrI g.ONE 1 + shrI g.ONE 10) ∧
    ¬ (Rig.mag g (Rig.ofRat g 1 239) > shrI g.ONE 1 + shrI g.ONE 10) :=
  ⟨r280_guardA_of_fuel g hRig hS, r280_guardB_of_fuel g hRig hS⟩

/-! ## Section H: the capstones — the pi front door primed, and the
hpi-less sin/cos composition twins. -/

/-- THE PI FRONT PRIME: the pi door in its irreducible form. The four
analysis rows are derived on the spot: hremmA/hremmB from the ofRat
midpoints and the walk-term/mul/div chain (Section F), hatnA/hatnB
from the alternating-series hulls at 1/5 and 1/239 (Section E). The
face carries hRig, hguardA, hguardB — the mag guards stay by design
(fuel-class, the R278 hdom precedent; r280_guards_of_fuel discharges
both from S ≥ 1 alone). -/

theorem Rig_pi_front_prime (g : Rig)
    (hRig : g.ONE = twoPow g.S)
    (hguardA : ¬ (Rig.mag g (Rig.ofRat g 1 5)
      > shrI g.ONE 1 + shrI g.ONE 10))
    (hguardB : ¬ (Rig.mag g (Rig.ofRat g 1 239)
      > shrI g.ONE 1 + shrI g.ONE 10)) :
    Rig.holdsReal g (Rig.pi g) Real.pi := by
  have h5 := r280_ofRat_5_pos g hRig
  have h239 := r280_ofRat_239_pos g hRig
  have hremmA : (0 : ℝ) ≤ (((atanRemB g (Rig.ofRat g 1 5)).m : Int) : ℝ) := by
    have hint : (0 : Int) ≤ (atanRemB g (Rig.ofRat g 1 5)).m :=
      r280_atanRemB_mid_nonneg g (Rig.ofRat g 1 5) hRig h5.1 h5.2
    exact_mod_cast hint
  have hremmB : (0 : ℝ) ≤ (((atanRemB g (Rig.ofRat g 1 239)).m : Int) : ℝ) := by
    have hint : (0 : Int) ≤ (atanRemB g (Rig.ofRat g 1 239)).m :=
      r280_atanRemB_mid_nonneg g (Rig.ofRat g 1 239) hRig h239.1 h239.2
    exact_mod_cast hint
  have hatnA : |Real.arctan ((1 : ℝ) / (5 : ℝ))
      - genSumVal (((1 : ℝ) / (5 : ℝ)) * ((1 : ℝ) / (5 : ℝ)))
          ((1 : ℝ) / (5 : ℝ)) ((1 : ℝ) / (5 : ℝ))
          (fun k => 2 * (k + 1) + 1) (fun k => k % 2 == 0) 96|
      ≤ genTermVal (((1 : ℝ) / (5 : ℝ)) * ((1 : ℝ) / (5 : ℝ)))
          ((1 : ℝ) / (5 : ℝ)) 96
          * (((1 : ℝ) / (5 : ℝ)) * ((1 : ℝ) / (5 : ℝ))) / 195 :=
    r280_atan_fin_hull ((1 : ℝ) / (5 : ℝ))
      (by norm_num : (0 : ℝ) < (1 : ℝ) / (5 : ℝ))
      (by norm_num : (1 : ℝ) / (5 : ℝ) < 1)
  have hatnB : |Real.arctan ((1 : ℝ) / (239 : ℝ))
      - genSumVal (((1 : ℝ) / (239 : ℝ)) * ((1 : ℝ) / (239 : ℝ)))
          ((1 : ℝ) / (239 : ℝ)) ((1 : ℝ) / (239 : ℝ))
          (fun k => 2 * (k + 1) + 1) (fun k => k % 2 == 0) 96|
      ≤ genTermVal (((1 : ℝ) / (239 : ℝ)) * ((1 : ℝ) / (239 : ℝ)))
          ((1 : ℝ) / (239 : ℝ)) 96
          * (((1 : ℝ) / (239 : ℝ)) * ((1 : ℝ) / (239 : ℝ))) / 195 :=
    r280_atan_fin_hull ((1 : ℝ) / (239 : ℝ))
      (by norm_num : (0 : ℝ) < (1 : ℝ) / (239 : ℝ))
      (by norm_num : (1 : ℝ) / (239 : ℝ) < 1)
  exact Rig_piMachin_real' g hRig hremmA hatnA hguardA hremmB hatnB hguardB

/-- THE HPI-LESS SIN TWIN: the sin front door at piB := Rig.pi g —
R279's prime with the pi hypothesis killed by the pi front prime. -/

theorem Rig_sin_front_prime' (g : Rig) (a : Ball) (x : ℝ)
    (hRig : g.ONE = twoPow g.S)
    (hguardA : ¬ (Rig.mag g (Rig.ofRat g 1 5)
      > shrI g.ONE 1 + shrI g.ONE 10))
    (hguardB : ¬ (Rig.mag g (Rig.ofRat g 1 239)
      > shrI g.ONE 1 + shrI g.ONE 10))
    (hx : Rig.holdsReal g a x)
    (hred : ¬ (Rig.mag g (redR g (Rig.pi g) a)
      > Int.tdiv (g.ONE * 4) 5 + shrI g.ONE 10)) :
    Rig.holdsReal g (Rig.sinWith g (Rig.pi g) a) (Real.sin x) :=
  Rig_sin_front_prime g (Rig.pi g) a x hRig
    (Rig_pi_front_prime g hRig hguardA hguardB) hx hred

/-- THE HPI-LESS COS TWIN: the same composition one door down. -/

theorem Rig_cos_front_prime' (g : Rig) (a : Ball) (x : ℝ)
    (hRig : g.ONE = twoPow g.S)
    (hguardA : ¬ (Rig.mag g (Rig.ofRat g 1 5)
      > shrI g.ONE 1 + shrI g.ONE 10))
    (hguardB : ¬ (Rig.mag g (Rig.ofRat g 1 239)
      > shrI g.ONE 1 + shrI g.ONE 10))
    (hx : Rig.holdsReal g a x)
    (hred : ¬ (Rig.mag g (redR g (Rig.pi g) a)
      > Int.tdiv (g.ONE * 4) 5 + shrI g.ONE 10)) :
    Rig.holdsReal g (Rig.cosWith g (Rig.pi g) a) (Real.cos x) :=
  Rig_cos_front_prime g (Rig.pi g) a x hRig
    (Rig_pi_front_prime g hRig hguardA hguardB) hx hred

/-! ## Section I: the notary -/

#print axioms r280_ofRat_5_pos
#print axioms r280_ofRat_239_pos
#print axioms r280_atanRemB_mid_nonneg
#print axioms r280_guardA_of_fuel
#print axioms r280_guardB_of_fuel
#print axioms r280_guards_of_fuel
#print axioms Rig_pi_front_prime
#print axioms Rig_sin_front_prime'
#print axioms Rig_cos_front_prime'

end BallAlg2
