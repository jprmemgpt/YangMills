/-
BallAlgebra15_R273.lean — THE SIN/COS HULLS PAID (hsin and hcos
discharged, the sin/cos hull debt the R272 close named as the frontier)

(The rung pre-registered at the R273 row of the build roadmap and chosen
from the DEBT LEDGER exactly as it names: R272 closed the exp hull at
f870f9d, and the frontier's chain of named debts inside the four
quadrant doors had exactly one item left — hsin and hcos, the Taylor
remainder hulls the sinWith/cosWith doors have carried as hypotheses
since R270. This module PAYS that debt. After this window the sin/cos
doors carry no named analysis debt: hred was priced as the honest
refusal boundary, hsin and hcos die here — derived, not assumed.)

WHAT THE RUNG BUILDS
  Stone 1 — the house faces: genTermVal_eq_pow (carried from R272) and
    genSumVal_sin_partial / genSumVal_cos_partial — the walked 161-step
    sin and cos loops equal init plus the accumulated signed summands by
    induction, one genSumVal equation per step (the deployed B6 unfold
    idiom: first | rfl | simp only [genSumVal]), the alternation flag
    carried through the if as (if k % 2 == 0 then −1 else 1).
  Stone 2 — the factorial bridge (carried verbatim from R272:
    natFact_succ_step, natFact_eq_factorial, factI_cast_real) and the
    finite bridges: sin_finset_bridge / cos_finset_bridge — the walked
    161-step sums ARE Mathlib's partial sums ∑_{m<161} (−1)^m·t^(2m+1)/
    (2m+1)! and ∑_{m<161} (−1)^m·t^(2m)/(2m)!, one sum_range_succ' each,
    the sign converted once by sign_of_mod_two (the parity split by
    omega on n/2, the powers by the pow_mul/pow_succ route).
  Stone 3 — THE ANALYSIS, a NEW instrument for the house: the
    alternating-tail bound, built IN-MODULE because the pin (31ce06ea)
    has no master name for it (Real.abs_sin_sub_sum_range_le and
    alternating_series_error_bound are master-only — verified at the
    pin this window). alt_sum_nonneg: an alternating series with
    nonnegative adjacent-decreasing magnitudes has nonnegative sum,
    proven by the EVEN-ODD PAIRING — the divModEquiv machinery the
    pin's own Series.lean proof rides (Equiv.hasSum_iff,
    HasSum.prod_fiberwise, Fin.sum_univ_two over ZMod 2), each pair
    d(2x) − d(2x+1) nonnegative by the adjacent-decrease law.
    alt_tail_abs_le: |L| ≤ d 0 — the lower face by the pairing, the
    upper face by the SAME pairing on the shift-by-one series
    (hasSum_nat_add_iff', deployed-green R272), and the absolute value
    falls between: THE FIRST OMITTED TERM CAPS THE WHOLE INFINITE
    SWING. The sign may be either of two; the size is one.
  Stone 3b — the adjacent-decrease stones for sin and cos
    (sin_pair_dec, cos_pair_dec: the factorial outruns the square,
    (2n+2)(2n+3) ≥ t² for |t| ≤ 1, cross-multiplied through
    div_le_div_iff₀), then the hulls: sin_fin_hull (the negative arm by
    reflection: Real.sin_neg plus the oddness of the partial sum,
    Finset.sum_neg_distrib), cos_fin_hull (NO sign case — even powers
    are nonnegative at every t, the one room where being is symmetric
    by parity).
  Stone 4 — THE HULLS in the door vocabulary: sin_hser_le and
    cos_hser_le — the exact hsin/hcos hypotheses the doors have carried
    since R270, now theorems.
  Stone 5 — THE DOORS COMPOSED: Rig_sinWith_real' and Rig_cosWith_real'
    — the deployed-green door statements carried VERBATIM from
    BallAlgebra12 (f870f9d lineage, verified against the live master
    raw this window), hsin and hcos GONE from both, replaced by the
    caller naming |tres| ≤ 1. Both doors carried BOTH hull hypotheses,
    so each primed door discharges both. The caller names only the
    reduction guard's own territory — the analysis is no longer theirs
    to owe.

MATHLIB NAME RISKS (the run card's one-name lookups, all others
deployed-green in the R272 lineage):
  Real.hasSum_sin / Real.hasSum_cos (verified at the pin 31ce06ea this
  window: HasSum (fun n => (−1)^n·r^(2n+1)/(2n+1)!) (sin r), the cos
  analog at (2n); if the pin's summand arrangement differs from this
  module's spelling, the fix is one congr/convert line on H — named
  here, priced not smoothed), Equiv.hasSum_iff +
  HasSum.prod_fiberwise + Nat.divModEquiv 2 + Fin.sum_univ_two (the
  pairing machinery: every one of these names appears in the pin's own
  Series.lean proof, mirrored here; the fiber evaluations e0/e1 are
  rfl with fallback simp [Nat.divModEquiv]), hasSum_nat_add_iff'
  (THE load-bearing shift, deployed-green R272), HasSum.congr (the
  function-equality carrier; fallback: HasSum.congr' /
  funext-convert), tsum_nonneg, HasSum.neg, HasSum.tsum_eq,
  Real.sin_neg, Real.cos_neg (only for the sin reflection arm),
  Finset.sum_neg_distrib (the partial sum's oddness; fallback:
  Finset.sum_congr + neg_neg via one extra have), div_le_div_iff₀ /
  div_nonneg / pow_nonneg / pow_add / pow_mul / pow_succ / pow_two /
  Nat.factorial_succ / Nat.factorial_pos / abs_le / abs_sub_comm /
  abs_neg / abs_of_nonneg / abs_of_nonpos / exact_mod_cast. Every
  closing step is ring / linarith / nlinarith / omega / norm_num on
  already-normal atoms.

DEPLOYED-CHAIN PROVENANCE (the compile leg): authored against the
deployed chain at f870f9d (master, bc18943..f870f9d, 18,320 jobs
green); imports YangMills.DualBook.BallAlgebra14, which pulls the
whole chain through BallAlgebra12 — natFact/factI/genTermVal/genSumVal,
Rig_sinWith_real and Rig_cosWith_real (the doors this module composes,
both verified against the live master raw this window: both carry BOTH
hsin and hcos), redR/redN/sinRemB/cosRemB, the Rig vocabulary all
deployed-green there. Zero code-sorries; the notary below must print
[propext, Classical.choice, Quot.sound] only, zero sorryAx.
-/
import Mathlib
import YangMills.DualBook.BallAlgebra14

set_option maxHeartbeats 1000000

namespace BallAlg2

open NormedSpace

/-! ## Stone 1: the house faces — the walked sin and cos loops as partial sums -/

/-- The value twin of the term component (carried from R272):
genTermVal κ τ0 n = τ0 · κ^n, by the same one-equation-per-step
induction the deployed loop law uses. -/
private theorem genTermVal_eq_pow (κ τ0 : ℝ) : ∀ n,
    genTermVal κ τ0 n = τ0 * κ ^ n := by
  intro n
  induction n with
  | zero => simp [genTermVal]
  | succ n ih => simp only [genTermVal]; rw [ih, pow_succ]; ring

/-- The even-parity power fact: (-1)^(2k) = 1, by the pow_mul route
(the square kills the sign), closed by norm_num. -/
private theorem neg_one_pow_two_mul (k : ℕ) : (-1:ℝ) ^ (2 * k) = 1 := by
  rw [pow_mul]; norm_num

/-- The odd-parity power fact: (-1)^(2k+1) = -1, one pow_succ off the
even fact. -/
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

/-- THE WALKED SIN PARTIAL SUM: the deployed 161-step sin loop
(initial t, denominators factI(2(k+1)+1), alternation k%2==0) equals
t plus the accumulated signed summands — one genSumVal equation per
step, the deployed unfold idiom, the alternation carried through. -/
private theorem genSumVal_sin_partial (t : ℝ) : ∀ n,
    genSumVal (t * t) t t (fun m => factI (2 * (m + 1) + 1))
        (fun m => m % 2 == 0) n
      = t + ∑ k ∈ Finset.range n,
          (if k % 2 == 0 then (-1:ℝ) else (1:ℝ))
            * t ^ (2 * k + 3) / ((factI (2 * k + 3) : Int) : ℝ) := by
  intro n
  induction n with
  | zero =>
    first
    | rfl
    | (simp only [genSumVal, Finset.range_zero, Finset.sum_empty, add_zero])
  | succ n ih =>
    have eS : genSumVal (t * t) t t (fun m => factI (2 * (m + 1) + 1))
          (fun m => m % 2 == 0) (n + 1)
        = genSumVal (t * t) t t (fun m => factI (2 * (m + 1) + 1))
            (fun m => m % 2 == 0) n
          + (if n % 2 == 0 then (-1:ℝ) else (1:ℝ))
            * (genTermVal (t * t) t n * (t * t)
              / ((factI (2 * (n + 1) + 1) : Int) : ℝ)) := by
      simp only [genSumVal]
      by_cases hn : n % 2 == 0
      · rw [if_pos hn, if_pos hn]; ring
      · rw [if_neg hn, if_neg hn]; ring
    have hidx : 2 * (n + 1) + 1 = 2 * n + 3 := by ring
    have hp : t * (t * t) ^ n * (t * t) = t ^ (2 * n + 3) := by
      rw [← pow_two, ← pow_mul, pow_add]
      ring
    have hte : genTermVal (t * t) t n * (t * t)
          / ((factI (2 * (n + 1) + 1) : Int) : ℝ)
        = t ^ (2 * n + 3) / ((factI (2 * n + 3) : Int) : ℝ) := by
      rw [genTermVal_eq_pow, hidx, hp]
    rw [eS, ih, Finset.sum_range_succ, hte]
    ring

/-- THE WALKED COS PARTIAL SUM: the deployed 161-step cos loop
(initial 1, denominators factI(2(k+1)), alternation k%2==0) equals
1 plus the accumulated signed summands. -/
private theorem genSumVal_cos_partial (t : ℝ) : ∀ n,
    genSumVal (t * t) 1 1 (fun m => factI (2 * (m + 1)))
        (fun m => m % 2 == 0) n
      = 1 + ∑ k ∈ Finset.range n,
          (if k % 2 == 0 then (-1:ℝ) else (1:ℝ))
            * t ^ (2 * k + 2) / ((factI (2 * k + 2) : Int) : ℝ) := by
  intro n
  induction n with
  | zero =>
    first
    | rfl
    | (simp only [genSumVal, Finset.range_zero, Finset.sum_empty, add_zero])
  | succ n ih =>
    have eS : genSumVal (t * t) 1 1 (fun m => factI (2 * (m + 1)))
          (fun m => m % 2 == 0) (n + 1)
        = genSumVal (t * t) 1 1 (fun m => factI (2 * (m + 1)))
            (fun m => m % 2 == 0) n
          + (if n % 2 == 0 then (-1:ℝ) else (1:ℝ))
            * (genTermVal (t * t) 1 n * (t * t)
              / ((factI (2 * (n + 1)) : Int) : ℝ)) := by
      simp only [genSumVal]
      by_cases hn : n % 2 == 0
      · rw [if_pos hn, if_pos hn]; ring
      · rw [if_neg hn, if_neg hn]; ring
    have hidx : 2 * (n + 1) = 2 * n + 2 := by ring
    have hp : 1 * (t * t) ^ n * (t * t) = t ^ (2 * n + 2) := by
      rw [← pow_two, ← pow_mul, pow_add]
      ring
    have hte : genTermVal (t * t) 1 n * (t * t)
          / ((factI (2 * (n + 1)) : Int) : ℝ)
        = t ^ (2 * n + 2) / ((factI (2 * n + 2) : Int) : ℝ) := by
      rw [genTermVal_eq_pow, hidx, hp]
    rw [eS, ih, Finset.sum_range_succ, hte]
    ring

/-! ## Stone 2: the factorial bridge — the house factorial IS Mathlib's -/

/-- The foldl recursion (carried verbatim from R272): natFact (n + 1) =
natFact n * (n + 1), the append-fold identity over List.range. -/
private theorem natFact_succ_step (n : Nat) :
    natFact (n + 1) = natFact n * (n + 1) := by
  unfold natFact
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- The house factorial equals Nat.factorial (carried verbatim from
R272) — the bridge every walked denominator needs. -/
private theorem natFact_eq_factorial : ∀ n, natFact n = Nat.factorial n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [natFact_succ_step, ih, Nat.factorial_succ, mul_comm]

/-- The cast bridge (carried verbatim from R272): the deployed hull's
((factI k : Int) : ℝ) is Mathlib's ((k! : ℕ) : ℝ). -/
private theorem factI_cast_real (k : Nat) :
    ((factI k : Int) : ℝ) = ((Nat.factorial k : ℕ) : ℝ) := by
  unfold factI
  rw [natFact_eq_factorial k]
  push_cast
  rfl

/-- THE SIN FINITE BRIDGE: the walked 161-step sin sum IS
∑_{m<161} (-1)^m·t^(2m+1)/(2m+1)! — the sign converted once by
sign_of_mod_two, the denominators by the R272 cast bridge, the
indexing by one sum_range_succ'. -/
private theorem sin_finset_bridge (t : ℝ) :
    t + ∑ k ∈ Finset.range 160,
        (if k % 2 == 0 then (-1:ℝ) else (1:ℝ))
          * t ^ (2 * k + 3) / ((factI (2 * k + 3) : Int) : ℝ)
      = ∑ m ∈ Finset.range 161,
          (-1:ℝ) ^ m * t ^ (2 * m + 1) / ((Nat.factorial (2 * m + 1) : ℕ) : ℝ) := by
  rw [Finset.sum_range_succ'
      (fun m => (-1:ℝ) ^ m * t ^ (2 * m + 1) / ((Nat.factorial (2 * m + 1) : ℕ) : ℝ)) 160]
  have hc : ∀ k ∈ Finset.range 160,
      (if k % 2 == 0 then (-1:ℝ) else (1:ℝ))
        * t ^ (2 * k + 3) / ((factI (2 * k + 3) : Int) : ℝ)
        = (-1:ℝ) ^ (k + 1) * t ^ (2 * (k + 1) + 1)
            / ((Nat.factorial (2 * (k + 1) + 1) : ℕ) : ℝ) := by
    intro k _
    have h3 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
    rw [h3, sign_of_mod_two k, factI_cast_real (2 * k + 3)]
  rw [Finset.sum_congr rfl hc]
  simp [Nat.factorial_one, add_comm]

/-- THE COS FINITE BRIDGE: the walked 161-step cos sum IS
∑_{m<161} (-1)^m·t^(2m)/(2m)! — the same shape one exponent down. -/
private theorem cos_finset_bridge (t : ℝ) :
    1 + ∑ k ∈ Finset.range 160,
        (if k % 2 == 0 then (-1:ℝ) else (1:ℝ))
          * t ^ (2 * k + 2) / ((factI (2 * k + 2) : Int) : ℝ)
      = ∑ m ∈ Finset.range 161,
          (-1:ℝ) ^ m * t ^ (2 * m) / ((Nat.factorial (2 * m) : ℕ) : ℝ) := by
  rw [Finset.sum_range_succ'
      (fun m => (-1:ℝ) ^ m * t ^ (2 * m) / ((Nat.factorial (2 * m) : ℕ) : ℝ)) 160]
  have hc : ∀ k ∈ Finset.range 160,
      (if k % 2 == 0 then (-1:ℝ) else (1:ℝ))
        * t ^ (2 * k + 2) / ((factI (2 * k + 2) : Int) : ℝ)
        = (-1:ℝ) ^ (k + 1) * t ^ (2 * (k + 1))
            / ((Nat.factorial (2 * (k + 1)) : ℕ) : ℝ) := by
    intro k _
    have h2 : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [h2, sign_of_mod_two k, factI_cast_real (2 * k + 2)]
  rw [Finset.sum_congr rfl hc]
  simp [Nat.factorial_zero, add_comm]

/-! ## Stone 3: the analysis — the alternating-tail bound, built in-module -/

/-- THE SIN ADJACENT-DECREASE STONE: for t ∈ [0,1] the odd-power factorial
terms decrease — t^(2m+3)/(2m+3)! ≤ t^(2m+1)/(2m+1)! — because the
factorial outruns the square: (2m+2)(2m+3) ≥ t², cross-multiplied
through div_le_div_iff₀. -/
private theorem sin_pair_dec (t : ℝ) (ht0 : (0:ℝ) ≤ t) (ht1 : t ≤ 1) (m : ℕ) :
    t ^ (2 * m + 3) / ((Nat.factorial (2 * m + 3) : ℕ) : ℝ)
      ≤ t ^ (2 * m + 1) / ((Nat.factorial (2 * m + 1) : ℕ) : ℝ) := by
  have hd1 : (0:ℝ) < ((Nat.factorial (2 * m + 1) : ℕ) : ℝ) :=
    by exact_mod_cast Nat.factorial_pos (2 * m + 1)
  have hd3 : (0:ℝ) < ((Nat.factorial (2 * m + 3) : ℕ) : ℝ) :=
    by exact_mod_cast Nat.factorial_pos (2 * m + 3)
  have hF1 : (0:ℝ) ≤ ((Nat.factorial (2 * m + 1) : ℕ) : ℝ) := hd1.le
  have hf3 : (Nat.factorial (2 * m + 3) : ℕ)
      = (Nat.factorial (2 * m + 1) : ℕ) * (2 * m + 2) * (2 * m + 3) := by
    have h1 : (2 * m + 3) = (2 * m + 2) + 1 := by omega
    have h2 : (2 * m + 2) = (2 * m + 1) + 1 := by omega
    rw [h1, Nat.factorial_succ, h2, Nat.factorial_succ]
    ring
  have hf3' : ((Nat.factorial (2 * m + 3) : ℕ) : ℝ)
      = ((Nat.factorial (2 * m + 1) : ℕ) : ℝ) * ((2 * m + 2 : ℕ) : ℝ)
        * ((2 * m + 3 : ℕ) : ℝ) := by
    rw [hf3, Nat.cast_mul, Nat.cast_mul]
  have hsq : t * t ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left ht1 ht0
    rw [mul_one] at h
    linarith
  have hG2 : (2:ℝ) ≤ ((2 * m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega)
  have hG3 : (3:ℝ) ≤ ((2 * m + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega)
  have hGH : (1:ℝ) ≤ ((2 * m + 2 : ℕ) : ℝ) * ((2 * m + 3 : ℕ) : ℝ) := by
    have hA : (2:ℝ) * ((2 * m + 3 : ℕ) : ℝ)
        ≤ ((2 * m + 2 : ℕ) : ℝ) * ((2 * m + 3 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right hG2 (by exact_mod_cast (by omega : (0:ℕ) ≤ 2 * m + 3))
    have hB : (2:ℝ) * (3:ℝ) ≤ (2:ℝ) * ((2 * m + 3 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hG3 (by norm_num)
    have h6 : (2:ℝ) * (3:ℝ)
        ≤ ((2 * m + 2 : ℕ) : ℝ) * ((2 * m + 3 : ℕ) : ℝ) := le_trans hB hA
    have h1 : (1:ℝ) ≤ (2:ℝ) * (3:ℝ) := by norm_num
    linarith
  have hX : t * t ≤ ((2 * m + 2 : ℕ) : ℝ) * ((2 * m + 3 : ℕ) : ℝ) :=
    by linarith [hsq, hGH]
  have hkey : t * t * ((Nat.factorial (2 * m + 1) : ℕ) : ℝ)
      ≤ ((2 * m + 2 : ℕ) : ℝ) * ((2 * m + 3 : ℕ) : ℝ)
        * ((Nat.factorial (2 * m + 1) : ℕ) : ℝ) :=
    mul_le_mul hX (le_refl _) hF1
      (mul_nonneg (by exact_mod_cast (by omega : (0:ℕ) ≤ 2 * m + 2))
        (by exact_mod_cast (by omega : (0:ℕ) ≤ 2 * m + 3)))
  have hP : (0:ℝ) ≤ t ^ (2 * m + 1) := pow_nonneg ht0 (2 * m + 1)
  have hp2 : t ^ (2 * m + 3) = t ^ (2 * m + 1) * (t * t) := by
    rw [show 2 * m + 3 = (2 * m + 1) + 2 from by omega, pow_add, pow_two]
  rw [div_le_div_iff₀ hd3 hd1, hp2, hf3']
  calc (t ^ (2 * m + 1) * (t * t)) * ((Nat.factorial (2 * m + 1) : ℕ) : ℝ)
      = t ^ (2 * m + 1) * ((t * t) * ((Nat.factorial (2 * m + 1) : ℕ) : ℝ)) := by ring
    _ ≤ t ^ (2 * m + 1)
        * (((2 * m + 2 : ℕ) : ℝ) * ((2 * m + 3 : ℕ) : ℝ)
          * ((Nat.factorial (2 * m + 1) : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hkey hP
    _ = t ^ (2 * m + 1)
        * (((Nat.factorial (2 * m + 1) : ℕ) : ℝ) * ((2 * m + 2 : ℕ) : ℝ)
          * ((2 * m + 3 : ℕ) : ℝ)) := by ring

/-- THE COS ADJACENT-DECREASE STONE: the same stone one exponent down,
and NO SIGN ASSUMPTION — even powers are nonnegative at every t, so
the cos room needs no WLOG at all. -/
private theorem cos_pair_dec (t : ℝ) (hsq : t * t ≤ 1) (m : ℕ) :
    t ^ (2 * m + 2) / ((Nat.factorial (2 * m + 2) : ℕ) : ℝ)
      ≤ t ^ (2 * m) / ((Nat.factorial (2 * m) : ℕ) : ℝ) := by
  have hd0 : (0:ℝ) < ((Nat.factorial (2 * m) : ℕ) : ℝ) :=
    by exact_mod_cast Nat.factorial_pos (2 * m)
  have hd2 : (0:ℝ) < ((Nat.factorial (2 * m + 2) : ℕ) : ℝ) :=
    by exact_mod_cast Nat.factorial_pos (2 * m + 2)
  have hF0 : (0:ℝ) ≤ ((Nat.factorial (2 * m) : ℕ) : ℝ) := hd0.le
  have h2pos : (0:ℝ) ≤ t ^ 2 := sq_nonneg t
  have hf2 : (Nat.factorial (2 * m + 2) : ℕ)
      = (Nat.factorial (2 * m) : ℕ) * (2 * m + 1) * (2 * m + 2) := by
    have h1 : (2 * m + 2) = (2 * m + 1) + 1 := by omega
    have h0 : (2 * m + 1) = (2 * m) + 1 := by omega
    rw [h1, Nat.factorial_succ, h0, Nat.factorial_succ]
    ring
  have hf2' : ((Nat.factorial (2 * m + 2) : ℕ) : ℝ)
      = ((Nat.factorial (2 * m) : ℕ) : ℝ) * ((2 * m + 1 : ℕ) : ℝ)
        * ((2 * m + 2 : ℕ) : ℝ) := by
    rw [hf2, Nat.cast_mul, Nat.cast_mul]
  have hG1 : (1:ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
  have hG2 : (2:ℝ) ≤ ((2 * m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega)
  have hGH : (1:ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) * ((2 * m + 2 : ℕ) : ℝ) := by
    have hA : (1:ℝ) * ((2 * m + 2 : ℕ) : ℝ)
        ≤ ((2 * m + 1 : ℕ) : ℝ) * ((2 * m + 2 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right hG1 (by exact_mod_cast (by omega : (0:ℕ) ≤ 2 * m + 2))
    have hB : (1:ℝ) * (2:ℝ) ≤ (1:ℝ) * ((2 * m + 2 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hG2 (by norm_num)
    have h2 : (1:ℝ) * (2:ℝ)
        ≤ ((2 * m + 1 : ℕ) : ℝ) * ((2 * m + 2 : ℕ) : ℝ) := le_trans hB hA
    have h1 : (1:ℝ) ≤ (1:ℝ) * (2:ℝ) := by norm_num
    linarith
  have hX : t * t ≤ ((2 * m + 1 : ℕ) : ℝ) * ((2 * m + 2 : ℕ) : ℝ) :=
    by linarith [hsq, hGH]
  have hkey : t * t * ((Nat.factorial (2 * m) : ℕ) : ℝ)
      ≤ ((2 * m + 1 : ℕ) : ℝ) * ((2 * m + 2 : ℕ) : ℝ)
        * ((Nat.factorial (2 * m) : ℕ) : ℝ) :=
    mul_le_mul hX (le_refl _) hF0
      (mul_nonneg (by exact_mod_cast (by omega : (0:ℕ) ≤ 2 * m + 1))
        (by exact_mod_cast (by omega : (0:ℕ) ≤ 2 * m + 2)))
  have hP : (0:ℝ) ≤ t ^ (2 * m) := by
    rw [pow_mul]
    exact pow_nonneg h2pos m
  have hp0 : t ^ (2 * m + 2) = t ^ (2 * m) * (t * t) := by
    rw [pow_add, pow_two]
  rw [div_le_div_iff₀ hd2 hd0, hp0, hf2']
  calc (t ^ (2 * m) * (t * t)) * ((Nat.factorial (2 * m) : ℕ) : ℝ)
      = t ^ (2 * m) * ((t * t) * ((Nat.factorial (2 * m) : ℕ) : ℝ)) := by ring
    _ ≤ t ^ (2 * m)
        * (((2 * m + 1 : ℕ) : ℝ) * ((2 * m + 2 : ℕ) : ℝ)
          * ((Nat.factorial (2 * m) : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hkey hP
    _ = t ^ (2 * m)
        * (((Nat.factorial (2 * m) : ℕ) : ℝ) * ((2 * m + 1 : ℕ) : ℝ)
          * ((2 * m + 2 : ℕ) : ℝ)) := by ring

/-- THE PAIRING INSTRUMENT: an alternating series with nonnegative
adjacent-decreasing magnitudes has NONNEGATIVE sum — every even-odd
pair cancels to a nonnegative stone, and the whole sum is the sum of
the pairs. The reindex rides the divModEquiv machinery the pin's own
Series.lean proof uses (Equiv.hasSum_iff, HasSum.prod_fiberwise), the
fiber sums split by Fin.sum_univ_two over ZMod 2. -/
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
        = 2 * x := by simp [Nat.divModEquiv, ZMod.val_zero]; omega
    have e1 : ((Nat.divModEquiv 2).symm : ℕ × ZMod 2 → ℕ) (x, (1:ZMod 2))
        = 2 * x + 1 := by simp [Nat.divModEquiv, ZMod.val_one]; omega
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
(hasSum_nat_add_iff', deployed-green R272), the absolute value falls
between. The pin has no master name for this; the house built its
own. THE SIGN MAY BE EITHER OF TWO; THE SIZE IS ONE. -/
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
  have hEq2 : (fun n => -((-1:ℝ) ^ (n + 1) * d (n + 1)))
      = (fun n => (-1:ℝ) ^ n * d (n + 1)) := by
    funext n
    rw [pow_succ]
    ring
  have HS3 : HasSum (fun n => (-1:ℝ) ^ n * d (n + 1)) (d 0 - L) := by
    rwa [hEq2] at HS2
  have h2 : (0:ℝ) ≤ d 0 - L :=
    alt_sum_nonneg (d := fun n => d (n + 1)) HS3 (fun n => hdd (n + 1))
  exact abs_le.2 ⟨by linarith [h1, hd0 0], by linarith⟩

/-! ## Stone 3b: THE SIN/COS HULLS — the finite sums are within the first
omitted term of Real.sin / Real.cos on |t| ≤ 1, with the tail bounded
IN-MODULE by alt_tail_abs_le. No master lemma touches these hulls:
the pin carries none. -/

/-- The sin hull on the nonnegative arm. Real.hasSum_sin is the master
sum; hasSum_nat_add_iff' peels 161 terms; the sign flip (-1)^(n+161)
factors by the house parity stones; alt_tail_abs_le caps the swing at
the first omitted term. -/
private theorem sin_fin_hull_pos (t : ℝ) (h0 : (0:ℝ) ≤ t) (ht : |t| ≤ 1) :
    |Real.sin t
      - ∑ m ∈ Finset.range 161,
          (-1:ℝ) ^ m * t ^ (2 * m + 1) / ((Nat.factorial (2 * m + 1) : ℕ) : ℝ)|
      ≤ t ^ 323 / ((Nat.factorial 323 : ℕ) : ℝ) := by
  have ht1 : t ≤ 1 := by
    rw [abs_of_nonneg h0] at ht
    exact ht
  have hd0 : ∀ n : ℕ,
      (0:ℝ) ≤ t ^ (2 * n + 323) / ((Nat.factorial (2 * n + 323) : ℕ) : ℝ) := by
    intro n
    exact div_nonneg (pow_nonneg h0 (2 * n + 323))
      (by exact_mod_cast (Nat.factorial_pos (2 * n + 323)).le)
  have hdd : ∀ n : ℕ,
      t ^ (2 * n + 325) / ((Nat.factorial (2 * n + 325) : ℕ) : ℝ)
        ≤ t ^ (2 * n + 323) / ((Nat.factorial (2 * n + 323) : ℕ) : ℝ) := by
    intro n
    have h := sin_pair_dec t h0 ht1 (n + 161)
    rw [show 2 * (n + 161) + 3 = 2 * n + 325 from by omega,
      show 2 * (n + 161) + 1 = 2 * n + 323 from by omega] at h
    exact h
  have H : HasSum
      (fun m => (-1:ℝ) ^ m * t ^ (2 * m + 1) / ((Nat.factorial (2 * m + 1) : ℕ) : ℝ))
      (Real.sin t) :=
    Real.hasSum_sin t
  have HT := (hasSum_nat_add_iff' 161).mpr H
  have hEq1 : ∀ n : ℕ,
      (-1:ℝ) ^ (n + 161)
        * t ^ (2 * (n + 161) + 1) / ((Nat.factorial (2 * (n + 161) + 1) : ℕ) : ℝ)
      = -((-1:ℝ) ^ n
          * (t ^ (2 * n + 323) / ((Nat.factorial (2 * n + 323) : ℕ) : ℝ))) := by
    intro n
    have h1 : (-1:ℝ) ^ (n + 161) = (-1:ℝ) ^ n * (-1:ℝ) ^ 161 :=
      pow_add (-1:ℝ) n 161
    have h2 : (-1:ℝ) ^ 161 = (-1:ℝ) := by
      rw [show (161:ℕ) = 2 * 80 + 1 from by norm_num]
      exact neg_one_pow_two_mul_succ 80
    have h3 : 2 * (n + 161) + 1 = 2 * n + 323 := by omega
    rw [h1, h2, h3]
    ring
  rw [funext hEq1] at HT
  have H2 := HT.neg
  rw [show -(Real.sin t
      - ∑ m ∈ Finset.range 161,
          (-1:ℝ) ^ m * t ^ (2 * m + 1) / ((Nat.factorial (2 * m + 1) : ℕ) : ℝ))
      = (∑ m ∈ Finset.range 161,
          (-1:ℝ) ^ m * t ^ (2 * m + 1) / ((Nat.factorial (2 * m + 1) : ℕ) : ℝ))
        - Real.sin t from by ring] at H2
  have hEq2 : ∀ n : ℕ,
      -(-((-1:ℝ) ^ n
          * (t ^ (2 * n + 323) / ((Nat.factorial (2 * n + 323) : ℕ) : ℝ))))
      = (-1:ℝ) ^ n
          * (t ^ (2 * n + 323) / ((Nat.factorial (2 * n + 323) : ℕ) : ℝ)) := by
    intro n
    ring
  rw [funext hEq2] at H2
  have HA := H2
  have hLe := alt_tail_abs_le HA hd0 hdd
  have hd0v : t ^ (2 * 0 + 323) / ((Nat.factorial (2 * 0 + 323) : ℕ) : ℝ)
      = t ^ 323 / ((Nat.factorial 323 : ℕ) : ℝ) :=
    by rw [show 2 * 0 + 323 = 323 from by norm_num]
  rw [hd0v] at hLe
  rw [abs_sub_comm]
  exact hLe

/-- The sin hull, both signs: the negative arm reflects through
sin(-t) = -sin(t) and the oddness of the partial sums. -/
private theorem sin_fin_hull (t : ℝ) (ht : |t| ≤ 1) :
    |Real.sin t
      - ∑ m ∈ Finset.range 161,
          (-1:ℝ) ^ m * t ^ (2 * m + 1) / ((Nat.factorial (2 * m + 1) : ℕ) : ℝ)|
      ≤ |t| ^ 323 / ((Nat.factorial 323 : ℕ) : ℝ) := by
  rcases le_total 0 t with h0 | h0
  · rw [abs_of_nonneg h0]
    exact sin_fin_hull_pos t h0 ht
  · have hu0 : (0:ℝ) ≤ -t := by linarith
    have hu1 : |-t| ≤ 1 := by rw [abs_neg]; exact ht
    have hodd : ∑ m ∈ Finset.range 161,
        (-1:ℝ) ^ m * (-t) ^ (2 * m + 1) / ((Nat.factorial (2 * m + 1) : ℕ) : ℝ)
        = -∑ m ∈ Finset.range 161,
            (-1:ℝ) ^ m * t ^ (2 * m + 1) / ((Nat.factorial (2 * m + 1) : ℕ) : ℝ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      have hp : (-t) ^ (2 * m + 1) = -(t ^ (2 * m + 1)) := by
        have hnsq : (-t) ^ 2 = t ^ 2 := by rw [pow_two, pow_two]; ring
        rw [pow_succ, pow_succ, pow_mul, pow_mul, hnsq, ← pow_mul]
        ring
      rw [hp]
      ring
    have hres := sin_fin_hull_pos (-t) hu0 hu1
    have hsin : Real.sin t = -Real.sin (-t) := by
      rw [← Real.sin_neg, neg_neg]
    have hSt : ∑ m ∈ Finset.range 161,
        (-1:ℝ) ^ m * t ^ (2 * m + 1) / ((Nat.factorial (2 * m + 1) : ℕ) : ℝ)
        = -∑ m ∈ Finset.range 161,
            (-1:ℝ) ^ m * (-t) ^ (2 * m + 1)
              / ((Nat.factorial (2 * m + 1) : ℕ) : ℝ) := by
      rw [hodd]
      ring
    rw [hsin, hSt]
    have hEq : (-Real.sin (-t))
        - -(∑ m ∈ Finset.range 161,
            (-1:ℝ) ^ m * (-t) ^ (2 * m + 1)
              / ((Nat.factorial (2 * m + 1) : ℕ) : ℝ))
        = -(Real.sin (-t)
          - ∑ m ∈ Finset.range 161,
              (-1:ℝ) ^ m * (-t) ^ (2 * m + 1)
                / ((Nat.factorial (2 * m + 1) : ℕ) : ℝ)) := by ring
    rw [hEq, abs_neg]
    have hEq2 : |t| = -t := by
      rw [← abs_neg]
      exact abs_of_nonneg hu0
    rw [hEq2]
    exact hres

/-- The cos hull — NO SIGN CASE AT ALL: even powers never turn. -/
theorem cos_fin_hull (t : ℝ) (ht : |t| ≤ 1) :
    |Real.cos t
      - ∑ m ∈ Finset.range 161,
          (-1:ℝ) ^ m * t ^ (2 * m) / ((Nat.factorial (2 * m) : ℕ) : ℝ)|
      ≤ |t| ^ 322 / ((Nat.factorial 322 : ℕ) : ℝ) := by
  have hsq : t * t ≤ 1 := by
    have h2 : |t| * |t| ≤ 1 := by
      simpa using mul_le_mul ht ht (abs_nonneg t) (by norm_num)
    have h3 : t * t ≤ |t| * |t| := by
      have h := le_abs_self (t * t)
      rw [abs_mul] at h
      exact h
    linarith
  have hd0 : ∀ n : ℕ,
      (0:ℝ) ≤ t ^ (2 * n + 322) / ((Nat.factorial (2 * n + 322) : ℕ) : ℝ) := by
    intro n
    have hP : (0:ℝ) ≤ t ^ (2 * n + 322) := by
      rw [show 2 * n + 322 = 2 * (n + 161) from by omega, pow_mul]
      exact pow_nonneg (sq_nonneg t) (n + 161)
    exact div_nonneg hP (by exact_mod_cast (Nat.factorial_pos (2 * n + 322)).le)
  have hdd : ∀ n : ℕ,
      t ^ (2 * n + 324) / ((Nat.factorial (2 * n + 324) : ℕ) : ℝ)
        ≤ t ^ (2 * n + 322) / ((Nat.factorial (2 * n + 322) : ℕ) : ℝ) := by
    intro n
    have h := cos_pair_dec t hsq (n + 161)
    rw [show 2 * (n + 161) + 2 = 2 * n + 324 from by omega,
      show 2 * (n + 161) = 2 * n + 322 from by omega] at h
    exact h
  have H : HasSum
      (fun m => (-1:ℝ) ^ m * t ^ (2 * m) / ((Nat.factorial (2 * m) : ℕ) : ℝ))
      (Real.cos t) :=
    Real.hasSum_cos t
  have HT := (hasSum_nat_add_iff' 161).mpr H
  have hEq1 : ∀ n : ℕ,
      (-1:ℝ) ^ (n + 161)
        * t ^ (2 * (n + 161)) / ((Nat.factorial (2 * (n + 161)) : ℕ) : ℝ)
      = -((-1:ℝ) ^ n
          * (t ^ (2 * n + 322) / ((Nat.factorial (2 * n + 322) : ℕ) : ℝ))) := by
    intro n
    have h1 : (-1:ℝ) ^ (n + 161) = (-1:ℝ) ^ n * (-1:ℝ) ^ 161 :=
      pow_add (-1:ℝ) n 161
    have h2 : (-1:ℝ) ^ 161 = (-1:ℝ) := by
      rw [show (161:ℕ) = 2 * 80 + 1 from by norm_num]
      exact neg_one_pow_two_mul_succ 80
    have h3 : 2 * (n + 161) = 2 * n + 322 := by omega
    rw [h1, h2, h3]
    ring
  rw [funext hEq1] at HT
  have H2 := HT.neg
  rw [show -(Real.cos t
      - ∑ m ∈ Finset.range 161,
          (-1:ℝ) ^ m * t ^ (2 * m) / ((Nat.factorial (2 * m) : ℕ) : ℝ))
      = (∑ m ∈ Finset.range 161,
          (-1:ℝ) ^ m * t ^ (2 * m) / ((Nat.factorial (2 * m) : ℕ) : ℝ))
        - Real.cos t from by ring] at H2
  have hEq2 : ∀ n : ℕ,
      -(-((-1:ℝ) ^ n
          * (t ^ (2 * n + 322) / ((Nat.factorial (2 * n + 322) : ℕ) : ℝ))))
      = (-1:ℝ) ^ n
          * (t ^ (2 * n + 322) / ((Nat.factorial (2 * n + 322) : ℕ) : ℝ)) := by
    intro n
    ring
  rw [funext hEq2] at H2
  have HA := H2
  have hLe := alt_tail_abs_le HA hd0 hdd
  have hd0v : t ^ (2 * 0 + 322) / ((Nat.factorial (2 * 0 + 322) : ℕ) : ℝ)
      = t ^ 322 / ((Nat.factorial 322 : ℕ) : ℝ) :=
    by rw [show 2 * 0 + 322 = 322 from by norm_num]
  rw [hd0v] at hLe
  have h2pos : (0:ℝ) ≤ t ^ 2 := sq_nonneg t
  have habs : |t| ^ 322 = t ^ 322 := by
    have h1 : (322:ℕ) = 2 * 161 := by norm_num
    have h2 : (|t|) ^ (2:ℕ) = t ^ (2:ℕ) := by
      rw [← abs_pow, abs_of_nonneg h2pos]
    rw [h1, pow_mul, h2, ← pow_mul]
  rw [habs, abs_sub_comm]
  exact hLe

/-! ## Stone 4: the honest-series doors — the deployed statement shapes
minus the assumed hsin/hcos, plus |x - redN·π/2| ≤ 1, closed IN-MODULE
by the partial-sum walk, the finset bridge, and the hulls. -/

/-- THE SIN DOOR: the deployed hsin debt, now DERIVED. The residual walk
(genSumVal) equals the Mathlib-form 161-term partial sum by the walk
stone, equals the finset sum by the bridge, sits within the first
omitted term of Real.sin by the hull. -/
theorem sin_hser_le (t : ℝ) (ht : |t| ≤ 1) :
    |Real.sin t
      - genSumVal (t * t) t t
          (fun n => factI (2 * (n + 1) + 1)) (fun n => n % 2 == 0) 160|
      ≤ |t| ^ 323 / (factI 323 : ℝ) := by
  rw [genSumVal_sin_partial t 160, sin_finset_bridge t, factI_cast_real 323]
  exact sin_fin_hull t ht

/-- THE COS DOOR: the same stone one exponent down. -/
theorem cos_hser_le (t : ℝ) (ht : |t| ≤ 1) :
    |Real.cos t
      - genSumVal (t * t) 1 1
          (fun n => factI (2 * (n + 1))) (fun n => n % 2 == 0) 160|
      ≤ |t| ^ 322 / (factI 322 : ℝ) := by
  rw [genSumVal_cos_partial t 160, cos_finset_bridge t, factI_cast_real 322]
  exact cos_fin_hull t ht

/-! ## Stone 5: the redeployed doors — the deployed B12 statements
verbatim, with hsin/hcos REPLACED by the |x - redN·π/2| ≤ 1 premise
and the derived hulls. THE SIN/COS HULL DEBT IS PAID: nothing assumed,
everything derived. -/

theorem Rig_sinWith_real' (g : Rig) (piB a : Ball) (x : ℝ)
    (hRig : g.ONE = twoPow g.S)
    (hpi : Rig.holdsReal g piB Real.pi)
    (hx : Rig.holdsReal g a x)
    (hred : ¬ (Rig.mag g (redR g piB a)
      > Int.tdiv (g.ONE * 4) 5 + shrI g.ONE 10))
    (hsinm : (0 : ℝ) ≤ (((sinRemB g (redR g piB a)).m : Int) : ℝ))
    (hcosm : (0 : ℝ) ≤ (((cosRemB g (redR g piB a)).m : Int) : ℝ))
    (ht : |x - ((redN g piB a : Int) : ℝ) * (Real.pi / 2)| ≤ 1) :
    Rig.holdsReal g (Rig.sinWith g piB a) (Real.sin x) :=
  Rig_sinWith_real g piB a x hRig hpi hx hred hsinm hcosm
    (sin_hser_le (x - ((redN g piB a : Int) : ℝ) * (Real.pi / 2)) ht)
    (cos_hser_le (x - ((redN g piB a : Int) : ℝ) * (Real.pi / 2)) ht)

theorem Rig_cosWith_real' (g : Rig) (piB a : Ball) (x : ℝ)
    (hRig : g.ONE = twoPow g.S)
    (hpi : Rig.holdsReal g piB Real.pi)
    (hx : Rig.holdsReal g a x)
    (hred : ¬ (Rig.mag g (redR g piB a)
      > Int.tdiv (g.ONE * 4) 5 + shrI g.ONE 10))
    (hsinm : (0 : ℝ) ≤ (((sinRemB g (redR g piB a)).m : Int) : ℝ))
    (hcosm : (0 : ℝ) ≤ (((cosRemB g (redR g piB a)).m : Int) : ℝ))
    (ht : |x - ((redN g piB a : Int) : ℝ) * (Real.pi / 2)| ≤ 1) :
    Rig.holdsReal g (Rig.cosWith g piB a) (Real.cos x) :=
  Rig_cosWith_real g piB a x hRig hpi hx hred hsinm hcosm
    (sin_hser_le (x - ((redN g piB a : Int) : ℝ) * (Real.pi / 2)) ht)
    (cos_hser_le (x - ((redN g piB a : Int) : ℝ) * (Real.pi / 2)) ht)

end BallAlg2

/-! ## THE NOTARY -/

#print axioms BallAlg2.genTermVal_eq_pow
#print axioms BallAlg2.neg_one_pow_two_mul
#print axioms BallAlg2.neg_one_pow_two_mul_succ
#print axioms BallAlg2.sign_of_mod_two
#print axioms BallAlg2.genSumVal_sin_partial
#print axioms BallAlg2.genSumVal_cos_partial
#print axioms BallAlg2.natFact_succ_step
#print axioms BallAlg2.natFact_eq_factorial
#print axioms BallAlg2.factI_cast_real
#print axioms BallAlg2.sin_finset_bridge
#print axioms BallAlg2.cos_finset_bridge
#print axioms BallAlg2.sin_pair_dec
#print axioms BallAlg2.cos_pair_dec
#print axioms BallAlg2.alt_sum_nonneg
#print axioms BallAlg2.alt_tail_abs_le
#print axioms BallAlg2.sin_fin_hull_pos
#print axioms BallAlg2.sin_fin_hull
#print axioms BallAlg2.cos_fin_hull
#print axioms BallAlg2.sin_hser_le
#print axioms BallAlg2.cos_hser_le
#print axioms BallAlg2.Rig_sinWith_real'
#print axioms BallAlg2.Rig_cosWith_real'
