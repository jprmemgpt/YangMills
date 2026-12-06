/-
BallAlgebra14_R272.lean — THE EXP HULL PAID (hser discharged, the last
analysis debt inside the exp door)
(The rung pre-registered at the R272 row of the build roadmap and chosen
from the DEBT LEDGER, not taste: R271 closed the Machin identity at
bc18943, and the frontier's chain of named debts had exactly one item left
inside the exp door — hser, the Taylor remainder hull at the reduced
address, the hypothesis R266's Rig_expAny_real still carried as an
existential arm. This module PAYS that debt. After this window the exp
door carries no named analysis debt: hred died at R267/R268, hser dies
here — derived, not assumed.)

WHAT THE RUNG BUILDS
  Stone 1 — the house face: genTermVal_eq_pow and genSumVal_exp_partial,
    the walked 24-step exp loop equals 1 + ∑_{k<24} x^(k+1)/factI(k+1) by
    induction, one genSumVal equation per step (the deployed B6 unfold
    idiom: first | rfl | simp only [genSumVal]).
  Stone 2 — the factorial bridge: natFact = Nat.factorial by the foldl
    recursion (natFact_succ_step, natFact_eq_factorial), hence
    factI_cast_real: ((factI k : Int) : ℝ) = ((k! : ℕ) : ℝ) — the house
    factorial IS Mathlib's, and the walked sum IS ∑_{n<25} x^n/n!
    (exp_finsum_bridge, one Finset.sum_range_succ').
  Stone 3 — THE ANALYSIS: exp_tail_le_finset — |e^x − ∑_{n<25} x^n/n!| ≤
    |x|^25(1+|x|+|x|²)/25! for |x| ≤ 1. The whole proof rides ONE shift
    lemma, hasSum_nat_add_iff' (Mathlib.Topology.Algebra.InfiniteSum.
    NatInt): the tail HasSum in a single rewrite; the termwise bound is
    the house induction fact_growth_26 (25!·26^n ≤ (n+25)!), the
    comparison is tsum_le_tsum twice (plus the negated arm), the envelope
    is hasSum_geometric_of_lt_one + HasSum.mul_left, and the close is
    geo_inv_close: (1 − a/26)⁻¹ ≤ 1 + a + a² for a ∈ [0,1] by
    cross-multiplication and ring (the hull's 25·(1+a) ≥ a³, exact).
  Stone 4 — THE HULL: exp_hser_le — Stone 3 restated in the deployed
    door's exact genSumVal vocabulary (the hser hypothesis, verbatim
    shape, now a theorem).
  Stone 5 — THE DOORS COMPOSED: Rig_expCore_real' and Rig_expAny_real' —
    the deployed-green door statements carried VERBATIM from BallAlgebra6
    (Rig_expCore_real, f4baedf lineage) and BallAlgebra8 (Rig_expAny_real,
    R266), hser GONE from both, discharged by exp_hser_le. The caller
    names |x'| ≤ 1 only — the analysis is no longer theirs to owe.

MATHLIB NAME RISKS (the run card's one-name lookups):
  hasSum_nat_add_iff' (THE load-bearing shift — verified against the
  Mathlib docs page this window; fallback: derive the tail HasSum via
  hasSum_nat_add_iff with the value solved as exp x − S, or reindex
  through HasSum.map), Real.exp_eq_exp_ℝ + expSeries_div_hasSum_exp
  (the live-usage pattern; fallback: Real.exp_eq_exp, or the smul-form
  expSeries_hasSum_exp with div conversion), tsum_le_tsum (fallback:
  tsum_sub + tsum_nonneg + Summable.sub route, both sides' Summable
  already proven in-module), tsum_neg, HasSum.tsum_eq, HasSum.summable,
  hasSum_geometric_of_lt_one (value form (1−r)⁻¹ or 1/(1−r) — both
  accepted up to defeq by the have-ascription), HasSum.mul_left,
  div_le_iff₀ / div_lt_iff₀ / div_le_div_iff₀ (the ₀-suffixed ordered-
  field forms; fallback: the un-suffixed div_le_iff spelling),
  div_pow, div_mul_div_eq, Finset.sum_range_succ, Finset.sum_range_succ',
  Finset.sum_congr, Nat.factorial_succ, Nat.factorial_pos,
  Nat.factorial_zero, le_abs_self, neg_le_abs, abs_le, abs_pow,
  abs_div, abs_of_pos, mul_le_mul_of_nonneg_left. Every closing step is
  ring / linarith / nlinarith / omega / norm_num on already-normal atoms.

DEPLOYED-CHAIN PROVENANCE (the compile leg): authored against the
deployed chain at bc18943 (master, f2afe48..bc18943, 18318 jobs green);
imports YangMills.DualBook.BallAlgebra13, which pulls the whole chain
through BallAlgebra2 — natFact/factI/genTermVal/genSumVal/natFact_pos,
Rig_expCore_real (BallAlgebra6), Rig_expAny_real (BallAlgebra8), the Rig,
expRemB, shrB, imax, bitLenI vocabulary all deployed-green there. Zero
code-sorries; the notary below must print [propext,
Classical.choice, Quot.sound] only, zero sorryAx.
-/
import Mathlib
import YangMills.DualBook.BallAlgebra13

set_option maxHeartbeats 1000000

namespace BallAlg2

open NormedSpace
open scoped Nat

/-! ## Stone 1: the house face — the walked exp loop as a partial sum -/

/-- The value twin of the term component: genTermVal κ τ0 n = τ0 · κ^n,
by the same one-equation-per-step induction the deployed loop law uses. -/
private theorem genTermVal_eq_pow (κ τ0 : ℝ) : ∀ n,
    genTermVal κ τ0 n = τ0 * κ ^ n := by
  intro n
  induction n with
  | zero => simp [genTermVal]
  | succ n ih => simp only [genTermVal]; rw [ih, pow_succ]; ring

/-- THE WALKED EXP PARTIAL SUM: the deployed 24-step loop (initial 1,
denominators factI(k+1), no alternation) equals 1 plus the accumulated
summands — one genSumVal equation per step, the deployed unfold idiom. -/
private theorem genSumVal_exp_partial (x : ℝ) : ∀ n,
    genSumVal x 1 1 (fun m => factI (m + 1)) (fun _ => false) n
      = 1 + ∑ k ∈ Finset.range n, x ^ (k + 1) / ((factI (k + 1) : Int) : ℝ) := by
  intro n
  induction n with
  | zero =>
    first
    | rfl
    | (simp only [genSumVal, Finset.range_zero, Finset.sum_empty, add_zero])
  | succ n ih =>
    have eS : genSumVal x 1 1 (fun m => factI (m + 1)) (fun _ => false) (n + 1)
        = genSumVal x 1 1 (fun m => factI (m + 1)) (fun _ => false) n
          + genTermVal x 1 n * x / ((factI (n + 1) : Int) : ℝ) := by
      first
      | rfl
      | (simp only [genSumVal]; rfl)
      | (simp [genSumVal])
    have hte : genTermVal x 1 n * x / ((factI (n + 1) : Int) : ℝ)
        = x ^ (n + 1) / ((factI (n + 1) : Int) : ℝ) := by
      rw [genTermVal_eq_pow, pow_succ]
      ring
    rw [eS, ih, Finset.sum_range_succ, hte]
    ring

/-! ## Stone 2: the factorial bridge — the house factorial IS Mathlib's -/

/-- The foldl recursion: natFact (n + 1) = natFact n * (n + 1), the
append-fold identity over List.range (the same rewrites the deployed
natFact_pos proof rides). -/
private theorem natFact_succ_step (n : Nat) :
    natFact (n + 1) = natFact n * (n + 1) := by
  unfold natFact
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- The house factorial equals Nat.factorial — the bridge every walked
denominator needs to meet Mathlib's series. -/
private theorem natFact_eq_factorial : ∀ n, natFact n = Nat.factorial n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [natFact_succ_step, ih, Nat.factorial_succ, mul_comm]

/-- The cast bridge: the deployed hull's ((factI k : Int) : ℝ) is
Mathlib's ((Nat.factorial k : ℕ) : ℝ). -/
private theorem factI_cast_real (k : Nat) :
    ((factI k : Int) : ℝ) = ((Nat.factorial k : ℕ) : ℝ) := by
  unfold factI
  rw [natFact_eq_factorial k]
  push_cast
  rfl

/-- THE FINITE BRIDGE: the walked 24-step partial sum (initial 1,
x^(k+1)/factI(k+1) arms) IS ∑_{n<25} x^n/Nat.factorial n — the initial term is the
n = 0 arm, the shifted index does the rest, one sum_range_succ'. -/
private theorem exp_finsum_bridge (x : ℝ) :
    (1:ℝ) + ∑ k ∈ Finset.range 24, x ^ (k + 1) / ((factI (k + 1) : Int) : ℝ)
      = ∑ n ∈ Finset.range 25, x ^ n / ((Nat.factorial n : ℕ) : ℝ) := by
  rw [Finset.sum_range_succ' (fun n => x ^ n / ((Nat.factorial n : ℕ) : ℝ)) 24]
  have hc : ∀ k ∈ Finset.range 24,
      (x ^ (k + 1) / ((factI (k + 1) : Int) : ℝ))
        = x ^ (k + 1) / ((Nat.factorial (k + 1) : ℕ) : ℝ) := by
    intro k _
    rw [factI_cast_real (k + 1)]
  rw [Finset.sum_congr rfl hc]
  simp [Nat.factorial_zero, add_comm]

/-! ## Stone 3: the analysis — the Taylor remainder hull at 25 terms -/

/-- The factorial growth law: (n+25)! ≥ Nat.factorial 25·26^n — every factor from 26
up is at least 26, by the house induction (calc + omega, no big-op lemmas). -/
private theorem fact_growth_26 : ∀ n, Nat.factorial 25 * 26 ^ n ≤ Nat.factorial (n + 25) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hE : n + 1 + 25 = (n + 25) + 1 := by omega
    have hF : Nat.factorial (n + 1 + 25) = Nat.factorial (n + 25) * ((n + 25) + 1) := by
      rw [hE, Nat.factorial_succ, mul_comm]
    have h26 : (26 : ℕ) ≤ n + 25 + 1 := by omega
    calc Nat.factorial 25 * 26 ^ (n + 1) = Nat.factorial 25 * 26 ^ n * 26 := by rw [pow_succ, mul_assoc]
      _ ≤ Nat.factorial (n + 25) * 26 := Nat.mul_le_mul_right 26 ih
      _ ≤ Nat.factorial (n + 25) * (n + 25 + 1) := Nat.mul_le_mul_left _ h26
      _ = Nat.factorial (n + 1 + 25) := by rw [hF]

/-- The termwise tail bound: |x|^(n+25)/(n+25)! ≤
(|x|^25/Nat.factorial 25)·(|x|/26)^n — the growth law read at one term, closed by
cross-multiplication (div_le_div_iff₀) and one monotone mul. -/
private theorem exp_tail_term_bound (a : ℝ) (ha0 : (0:ℝ) ≤ a) (n : ℕ) :
    a ^ (n + 25) / ((Nat.factorial (n + 25) : ℕ) : ℝ)
      ≤ a ^ 25 / ((Nat.factorial 25 : ℕ) : ℝ) * (a / 26) ^ n := by
  have hd1 : (0:ℝ) < ((Nat.factorial 25 : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos 25
  have hd2 : (0:ℝ) < ((Nat.factorial (n + 25) : ℕ) : ℝ) :=
    by exact_mod_cast Nat.factorial_pos (n + 25)
  have hg : (0:ℝ) < (26:ℝ) ^ n := pow_pos (by norm_num) n
  have hgrow : ((Nat.factorial 25 : ℕ) : ℝ) * (26:ℝ) ^ n ≤ ((Nat.factorial (n + 25) : ℕ) : ℝ) := by
    exact_mod_cast fact_growth_26 n
  have hA : a ^ (n + 25) = a ^ 25 * a ^ n := by rw [pow_add, mul_comm]
  have hR : a ^ 25 / ((Nat.factorial 25 : ℕ) : ℝ) * (a / 26) ^ n
      = a ^ 25 * a ^ n / (((Nat.factorial 25 : ℕ) : ℝ) * (26:ℝ) ^ n) := by
    rw [div_pow, div_mul_div_comm]
  have hP : (0:ℝ) ≤ a ^ 25 * a ^ n := mul_nonneg (pow_nonneg ha0 25) (pow_nonneg ha0 n)
  rw [hA, hR, div_le_div_iff₀ hd2 (mul_pos hd1 hg)]
  exact mul_le_mul_of_nonneg_left hgrow hP

/-- The geometric close: (1 − a/26)⁻¹ ≤ 1 + a + a² for a ∈ [0,1] —
cross-multiplied it is 26(1+a+a²) ≥ 26 + a + a² + a³, i.e. 25a + 25a² ≥
a³, exact since a³ ≤ a² on [0,1]. -/
private theorem geo_inv_close (a : ℝ) (ha0 : (0:ℝ) ≤ a) (ha1 : a ≤ 1) :
    (1 - a / 26)⁻¹ ≤ 1 + a + a * a := by
  have hp : (0:ℝ) < 1 - a / 26 := by
    have h1 : a / 26 ≤ 1 / 26 := by
      rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
      nlinarith [ha1]
    have h2 : (1:ℝ) / 26 < 1 := by norm_num
    linarith
  have ha2 : (0:ℝ) ≤ a * a := mul_nonneg ha0 ha0
  have ha3 : a * a * a ≤ a * a := by
    have h := mul_le_mul_of_nonneg_left ha1 ha2
    ring_nf at h ⊢
    linarith
  have hexp : (1 + a + a * a) * (1 - a / 26)
      = 1 + (25 * a + 25 * a * a - a * a * a) / 26 := by ring
  have h1 : (1:ℝ) ≤ (1 + a + a * a) * (1 - a / 26) := by
    rw [hexp]
    have hnum : (0:ℝ) ≤ 25 * a + 25 * a * a - a * a * a := by linarith
    have hdiv : (0:ℝ) ≤ (25 * a + 25 * a * a - a * a * a) / 26 :=
      div_nonneg hnum (by norm_num)
    linarith
  rw [← one_div]
  exact (div_le_iff₀ hp).2 h1

/-- THE TAYLOR REMAINDER HULL (Mathlib face): |e^x − ∑_{n<25} x^n/Nat.factorial n| ≤
|x|^25(1+|x|+|x|²)/Nat.factorial 25 for |x| ≤ 1. One HasSum (Mathlib's exp series),
one shift (hasSum_nat_add_iff'), two tsum_le_tsum comparisons (the
negated arm rides tsum_neg), one geometric envelope. -/
private theorem exp_tail_le_finset_aux (x : ℝ) (hx : |x| ≤ 1) (N : ℕ) (F : ℝ)
    (hF : (0 : ℝ) < F)
    (hterm : ∀ n, |x| ^ (n + N) / ((Nat.factorial (n + N) : ℕ) : ℝ)
      ≤ |x| ^ N / F * (|x| / 26) ^ n) :
    |Real.exp x - ∑ n ∈ Finset.range N, x ^ n / ((Nat.factorial n : ℕ) : ℝ)|
      ≤ |x| ^ N * ((1 + |x|) + |x| * |x|) / F := by
  have hx0 : (0 : ℝ) ≤ |x| := abs_nonneg x
  have hc0 : (0 : ℝ) ≤ |x| ^ N / F := div_nonneg (pow_nonneg hx0 N) hF.le
  have hr0 : (0 : ℝ) ≤ |x| / 26 := div_nonneg hx0 (by norm_num)
  have hr1 : |x| / 26 < 1 := by
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 26)]
    exact lt_of_le_of_lt hx (by norm_num)
  have H : HasSum (fun n => x ^ n / ((Nat.factorial n : ℕ) : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact expSeries_div_hasSum_exp x
  have HT : HasSum (fun n => x ^ (n + N) / ((Nat.factorial (n + N) : ℕ) : ℝ))
      (Real.exp x - ∑ n ∈ Finset.range N, x ^ n / ((Nat.factorial n : ℕ) : ℝ)) :=
    (hasSum_nat_add_iff' N).mpr H
  have hts : ∑' n, x ^ (n + N) / ((Nat.factorial (n + N) : ℕ) : ℝ)
      = Real.exp x - ∑ n ∈ Finset.range N, x ^ n / ((Nat.factorial n : ℕ) : ℝ) :=
    HT.tsum_eq
  have hst : Summable (fun n => x ^ (n + N) / ((Nat.factorial (n + N) : ℕ) : ℝ)) :=
    HT.summable
  have hE : HasSum (fun n => |x| ^ N / F * (|x| / 26) ^ n)
      (|x| ^ N / F * (1 - |x| / 26)⁻¹) :=
    (hasSum_geometric_of_lt_one hr0 hr1).mul_left (|x| ^ N / F)
  have hEtsum : ∑' n, |x| ^ N / F * (|x| / 26) ^ n
      = |x| ^ N / F * (1 - |x| / 26)⁻¹ := hE.tsum_eq
  have hEsum : Summable (fun n => |x| ^ N / F * (|x| / 26) ^ n) :=
    hE.summable
  have habsEq : ∀ n, |x ^ (n + N) / ((Nat.factorial (n + N) : ℕ) : ℝ)|
      = |x| ^ (n + N) / ((Nat.factorial (n + N) : ℕ) : ℝ) := by
    intro n
    have hd : (0 : ℝ) < ((Nat.factorial (n + N) : ℕ) : ℝ) :=
      by exact_mod_cast Nat.factorial_pos (n + N)
    rw [abs_div, abs_pow, abs_of_pos hd]
  have hle1 : ∀ n, x ^ (n + N) / ((Nat.factorial (n + N) : ℕ) : ℝ)
      ≤ |x| ^ N / F * (|x| / 26) ^ n := fun n =>
    ((le_abs_self _).trans (habsEq n).le).trans (hterm n)
  have hle2 : ∀ n, -(x ^ (n + N) / ((Nat.factorial (n + N) : ℕ) : ℝ))
      ≤ |x| ^ N / F * (|x| / 26) ^ n := fun n =>
    ((neg_le_abs _).trans (habsEq n).le).trans (hterm n)
  have hTpos : Real.exp x - ∑ n ∈ Finset.range N, x ^ n / ((Nat.factorial n : ℕ) : ℝ)
      ≤ |x| ^ N / F * (1 - |x| / 26)⁻¹ :=
    hasSum_le hle1 HT hE
  have hTneg : -(Real.exp x - ∑ n ∈ Finset.range N, x ^ n / ((Nat.factorial n : ℕ) : ℝ))
      ≤ |x| ^ N / F * (1 - |x| / 26)⁻¹ :=
    hasSum_le hle2 HT.neg hE
  have habsT : |Real.exp x - ∑ n ∈ Finset.range N, x ^ n / ((Nat.factorial n : ℕ) : ℝ)|
      ≤ |x| ^ N / F * (1 - |x| / 26)⁻¹ :=
    abs_le.2 ⟨neg_le.mp hTneg, hTpos⟩
  calc |Real.exp x - ∑ n ∈ Finset.range N, x ^ n / ((Nat.factorial n : ℕ) : ℝ)|
      ≤ |x| ^ N / F * (1 - |x| / 26)⁻¹ := habsT
    _ ≤ |x| ^ N / F * ((1 + |x|) + |x| * |x|) :=
        mul_le_mul_of_nonneg_left (geo_inv_close |x| hx0 hx) hc0
    _ = |x| ^ N * ((1 + |x|) + |x| * |x|) / F := div_mul_eq_mul_div _ _ _

theorem exp_tail_le_finset (x : ℝ) (hx : |x| ≤ 1) :
    |Real.exp x - ∑ n ∈ Finset.range 25, x ^ n / ((Nat.factorial n : ℕ) : ℝ)|
      ≤ |x| ^ 25 * ((1 + |x|) + |x| * |x|) / ((Nat.factorial 25 : ℕ) : ℝ) :=
  exp_tail_le_finset_aux x hx 25 ((Nat.factorial 25 : ℕ) : ℝ)
    (by exact_mod_cast Nat.factorial_pos 25)
    (fun n => exp_tail_term_bound |x| (abs_nonneg x) n)

/-! ## Stone 4: the hull in the door's vocabulary -/

/-- THE EXP SERIES HULL (deployed face): the exact hser hypothesis the
exp door has carried since R264, now a theorem — the walked genSumVal
loop bridged to Mathlib's series (Stones 1–2), bounded by Stone 3. -/
theorem exp_hser_le (x : ℝ) (hx : |x| ≤ 1) :
    |Real.exp x - genSumVal x 1 1 (fun n => factI (n + 1)) (fun _ => false) 24|
      ≤ |x| ^ 25 * ((1 + |x|) + |x| * |x|) / (factI 25 : ℝ) := by
  have hf : genSumVal x 1 1 (fun n => factI (n + 1)) (fun _ => false) 24
      = ∑ n ∈ Finset.range 25, x ^ n / ((Nat.factorial n : ℕ) : ℝ) := by
    rw [genSumVal_exp_partial x 24, exp_finsum_bridge x]
  rw [hf, factI_cast_real 25]
  exact exp_tail_le_finset x hx

/-! ## Stone 5: the doors composed — hser discharged -/

/-- THE EXP CORE DOOR, hser DISCHARGED: Rig_expCore_real's statement
carried VERBATIM from the deployed BallAlgebra6 (f4baedf lineage), the
hser arm GONE — the caller names |x'| ≤ 1 and the hull is derived. -/
theorem Rig_expCore_real' (g : Rig) (a : Ball) (k : Nat) (x' : ℝ)
    (hRig : g.ONE = twoPow g.S)
    (hred : Rig.holdsReal g (Rig.shrB g a k) x')
    (hx : |x'| ≤ 1)
    (hremm : (0 : ℝ) ≤ (((expRemB g a k).m : Int) : ℝ)) :
    Rig.holdsReal g (Rig.expCore g a k) ((Real.exp x') ^ (2 ^ k)) :=
  Rig_expCore_real g a k x' hRig hred hremm (exp_hser_le x' hx)

/-- THE EXP FRONT DOOR, hser OUT OF THE EXISTENTIAL: Rig_expAny_real's
statement carried VERBATIM from the deployed BallAlgebra8 (R266), the
hser arm GONE from the inventory — the address half keeps |x'| ≤ 1 and
the hull is derived inside. -/
theorem Rig_expAny_real' (g : Rig) (a : Ball) (t : ℝ)
    (hRig : g.ONE = twoPow g.S)
    (Hexp : ∃ (k : ℕ) (x' : ℝ),
      t = ((2 ^ k : ℕ) : ℝ) * x' ∧ |x'| ≤ 1 ∧
      Rig.holdsReal g (Rig.shrB g a k) x' ∧
      (0 : ℝ) ≤ (((expRemB g a k).m : Int) : ℝ) ∧
      ¬ (Rig.mag g a > g.ONE * 256) ∧
      (imax 0 ((bitLenI (Rig.mag g a) : Int) + 8 - (g.S : Int))).toNat = k) :
    Rig.holdsReal g (Rig.exp g a) (Real.exp t) := by
  obtain ⟨k, x', halpha, hx, hred, hremm, hguard, hk⟩ := Hexp
  exact Rig_expAny_real g a t hRig
    ⟨k, x', halpha, hx, hred, hremm, exp_hser_le x' hx, hguard, hk⟩

/-! ## The notary -/

#print axioms genTermVal_eq_pow
#print axioms genSumVal_exp_partial
#print axioms natFact_succ_step
#print axioms natFact_eq_factorial
#print axioms factI_cast_real
#print axioms exp_finsum_bridge
#print axioms fact_growth_26
#print axioms exp_tail_term_bound
#print axioms geo_inv_close
#print axioms exp_tail_le_finset
#print axioms exp_hser_le
#print axioms Rig_expCore_real'
#print axioms Rig_expAny_real'

end BallAlg2
