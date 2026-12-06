/-
R274 — THE COMPOSITE RUNG (BallAlgebra16_R274.lean)

THE RUNG. Gemini's census named the frontier exactly: prove the
Rig.log interval composite (and the deployed composite ops) sound as
compositions, and close the O6 exp alpha-scaling border. This module
closes both, in their irreducible form:

  DOOR A — THE LOG SERIES HULLS: the atanh tail hulls the deployed log
  door has carried as hypotheses since R264 (hser_lo, hser_hi, hln2)
  are now theorems. The instrument is Mathlib's own series expansion of
  the real logarithm (Real.hasSum_log_sub_log_of_abs_lt_one: the series
  sum' k, 2*(1/(2k+1))*x^(2k+1) = log(1+x) - log(1-x) for |x| < 1),
  applied at the machine-normalized mantissa u = (mu-1)/(mu+1) on
  0 <= u <= 1/3, one shift (hasSum_nat_add_iff' 81), one finite-sum
  bridge (the walked genSumVal loop = Mathlib's partial sum), one
  geometric envelope (hasSum_geometric_of_lt_1), exactly the deployed
  R272 exp-tail architecture. The primed log door is then B12's
  Rig.log_real statement VERBATIM minus the three hull hypotheses,
  each replaced by the machine normalization rows (mu > 0,
  0 <= u <= 1/3 per endpoint); hln2 needs no rows at all (mu = 2,
  u = 1/3, discharged unconditionally).

  DOOR B — THE O6 ALPHA-SCALING BORDER: the address theorem. From
  holdsReal g a t and the fuel row (mag < 2^63, the deployed
  Int-scale domain; natBitLen's fuel is 64) the machine address
  k = imax 0 (bitLenI (mag) + 8 - S) is DERIVED, with x' = t/2^k,
  t = 2^k * x', |x'| <= 1 (both arms of the address: k > 0 gives
  |x'| < 1/256; k = 0 gives |t| < 1/256), and the reduction containment
  at the FIXED shift (shrB_fixed_real, R267's amendment). The
  fuel-adequacy lemma owed as O5 since R261 is delivered here:
  natBitLenAux_spec, the two-sided bit length bound by fuel induction.
  The composition then assembles at the fixed core: the address +
  B14's exp_hser_le (the exp series hull, deployed-green) + B10's
  Rig_expFixed_walk_door give the exp composite with the alpha-scaling
  EXISTENTIAL gone — nothing in the hypothesis inventory is supposed.

THE HONEST SEAM (R275 territory, named here so it cannot hide): the
deployed def Rig.exp still calls Rig.expCore (the old walk), and the
old Rig.shrB carries the R251 double-floor hole; the composite here is
proven at expCoreFixed / shrB_fixed. The deployed-shrB hred arm of
B14's six-arm existential stays supposition-grade until the
engine-side swap; nothing in this module claims it.

METHOD. Every Mathlib name below is either deployed-green in the chain
(hasSum_nat_add_iff', hasSum_geometric_of_lt_1, tsum_le_tsum,
tsum_nonneg, twoPow_add, twoPow_pos, shrB_fixed_real, exp_hser_le,
Rig_expFixed_walk_door, Rig.log_real, Real.log_div, Real.exp_nat_mul)
or verified against mathlib4 master's Analysis.SpecialFunctions.Log.Deriv
(Real.hasSum_log_sub_log_of_abs_lt_one). NAMED RISK, the only one:
whether the pin's Mathlib carries Real.hasSum_log_sub_log_of_abs_lt_one.
Fallback F1 (in the receipt): derive it from
Real.hasSum_pow_div_log_of_abs_lt_one (the Mercator series, same file,
proven there in 15 lines from the term-add/even-extraction pattern).
Every closing step is ring / linarith / nlinarith / omega / norm_num /
push_cast / exact_mod_cast on already-normal atoms.

DEPLOYED-CHAIN PROVENANCE (the compile leg): authored against the
deployed chain at 4711d3e (FullComposite, 18,470 jobs, 0 errors);
imports YangMills.DualBook.BallAlgebra15, which pulls the whole chain
through BallAlgebra2 — Rig.log_real (BallAlgebra12, R270),
shrB_fixed_real (BallAlgebra9 deployed 126cb40), Rig_expFixed_walk_door
and expCoreFixed (BallAlgebra10, R268), exp_hser_le (BallAlgebra14,
R272), genTermVal/genSumVal/bitLenI/natBitLen/natBitLenAux/imax/twoPow
(harness R261 + BallAlgebra2), all deployed-green there. Zero
code-sorries; the notary below must print [propext,
Classical.choice, Quot.sound] only, zero sorryAx.
-/
import Mathlib
import YangMills.DualBook.BallAlgebra15

set_option maxHeartbeats 1000000

namespace BallAlg2

open NormedSpace

/-! ## Section A — THE LOG COMPOSITE: the atanh tail hulls -/

/-- The value twin of the term component: genTermVal κ τ0 n = τ0 · κ^n,
the same one-equation-per-step induction the deployed loop law uses
(B14's private twin, restated here — private does not export). -/
private theorem genTermVal_eq_pow (κ τ0 : ℝ) : ∀ n,
    genTermVal κ τ0 n = τ0 * κ ^ n := by
  intro n
  induction n with
  | zero => simp [genTermVal]
  | succ n ih => simp only [genTermVal]; rw [ih, pow_succ]; ring

/-- The odd-power split, first form: u^(2m+3) = u · (u·u)^(m+1) —
the bridge between Mathlib's series exponents and the walked loop's
term shape (τ0 · κ^k · κ). -/
private theorem pow_odd_split (u : ℝ) (m : ℕ) :
    u ^ (2 * m + 3) = u * (u * u) ^ (m + 1) := by
  rw [show (2 * m + 3 : ℕ) = 2 * (m + 1) + 1 from by omega, pow_succ,
    pow_mul, pow_two]
  ring

/-- The odd-power split, tail form: u^(2m+163) = u^163 · (u·u)^m —
the tail term against its geometric envelope. -/
private theorem pow_odd_split' (u : ℝ) (m : ℕ) :
    u ^ (2 * m + 163) = u ^ 163 * (u * u) ^ m := by
  rw [show (2 * m + 163 : ℕ) = 163 + 2 * m from by omega, pow_add,
    pow_mul, pow_two]

/-- The walked log loop, one step: at the false arm the sum gains
τ_{k+1}/Dv k, the deployed unfold idiom (B14's eS, at the atanh walk's
denominator map). -/
private theorem genSumVal_log_step (u : ℝ) (n : ℕ) :
    genSumVal (u * u) u u (fun k => 2 * (k + 1) + 1) (fun _ => false) (n + 1)
      = genSumVal (u * u) u u (fun k => 2 * (k + 1) + 1) (fun _ => false) n
        + genTermVal (u * u) u n * (u * u)
          / (((2 * (n + 1) + 1 : Nat) : Int) : ℝ) := by
  first
  | rfl
  | (simp only [genSumVal]; rfl)
  | (simp [genSumVal])

/-- THE WALKED LOG PARTIAL SUM: the deployed 80-step atanh walk
(initial u, denominators 2(k+1)+1, no alternation) equals u plus the
accumulated summands u·(u·u)^(k+1)/(2k+3) — one genSumVal equation per
step, the deployed unfold idiom (B14's genSumVal_exp_partial twin). -/
private theorem genSumVal_log_partial (u : ℝ) : ∀ n,
    genSumVal (u * u) u u (fun k => 2 * (k + 1) + 1) (fun _ => false) n
    = u + ∑ k ∈ Finset.range n,
          u * (u * u) ^ (k + 1)
            / (((2 * (k + 1) + 1 : Nat) : Int) : ℝ) := by
  intro n
  induction n with
  | zero =>
    first
    | rfl
    | (simp only [genSumVal, Finset.range_zero, Finset.sum_empty, add_zero])
  | succ n ih =>
    have eS : genSumVal (u * u) u u (fun k => 2 * (k + 1) + 1)
          (fun _ => false) (n + 1)
        = genSumVal (u * u) u u (fun k => 2 * (k + 1) + 1)
            (fun _ => false) n
          + genTermVal (u * u) u n * (u * u)
            / (((2 * (n + 1) + 1 : Nat) : Int) : ℝ) :=
      genSumVal_log_step u n
    have hte : genTermVal (u * u) u n * (u * u)
        / (((2 * (n + 1) + 1 : Nat) : Int) : ℝ)
        = u * (u * u) ^ (n + 1)
          / (((2 * (n + 1) + 1 : Nat) : Int) : ℝ) := by
      rw [genTermVal_eq_pow, pow_succ]
      ring
    rw [eS, ih, Finset.sum_range_succ, hte]
    ring

/-- THE FINITE-SUM BRIDGE: Mathlib's atanh-series partial sum over
range (n+1) is exactly twice the deployed walk's value — the LHS is
Mathlib's series term (2 · (1/(2k+1)) · u^(2k+1)), the RHS the walked
genSumVal loop. This is the face the shift (hasSum_nat_add_iff' 81)
hands the tail bound: the first 81 series terms ARE the doubled walk. -/
private theorem log_finsum_bridge (u : ℝ) : ∀ n,
    ∑ k ∈ Finset.range (n + 1),
        (2 : ℝ) * (1 / ((2 * k + 1 : ℕ) : ℝ)) * u ^ (2 * k + 1)
      = 2 * genSumVal (u * u) u u (fun k => 2 * (k + 1) + 1)
          (fun _ => false) n := by
  intro n
  induction n with
  | zero =>
    simp [genSumVal]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hn : (2 * (n + 1) + 1 : ℕ) = 2 * n + 3 := by omega
    have hp := pow_odd_split u n
    have hexp : (2 : ℝ) * (1 / ((2 * (n + 1) + 1 : ℕ) : ℝ))
        * u ^ (2 * (n + 1) + 1)
        = 2 * (genTermVal (u * u) u n * (u * u)
          / (((2 * (n + 1) + 1 : Nat) : Int) : ℝ)) := by
      rw [genTermVal_eq_pow, hn, hp, pow_succ]
      push_cast
      field_simp
    rw [hexp, genSumVal_log_step]
    push_cast
    field_simp

/-- THE ATANH TAIL HULL (the last analysis debt of the deployed log
composite, now a theorem): for a strictly positive machine mantissa μ
with normalized u = (μ−1)/(μ+1) on [0, 1/3], the walk's doubled
81-term sum traps log μ within the deployed hull — the exact hser
hypothesis shape B12's log door has carried since R270, u in the
door's own spelling. Architecture: Mathlib's log-series HasSum, one
shift (81 terms), the finite-sum bridge, nonnegative tail, one
geometric envelope (u² ≤ 1/9). -/
theorem log_ser_hull (μ u : ℝ) (hpos : 0 < μ) (hu : u = (μ - 1) / (μ + 1))
    (hu0 : (0 : ℝ) ≤ u) (hu1 : u ≤ 1 / 3) :
    |Real.log μ - (genSumVal (u * u) u u (fun k => 2 * (k + 1) + 1)
          (fun _ => false) 80
        + genSumVal (u * u) u u (fun k => 2 * (k + 1) + 1)
          (fun _ => false) 80)|
      ≤ (genTermVal (u * u) u 80 * (u * u) / 163) / (1 - u * u)
        + (genTermVal (u * u) u 80 * (u * u) / 163) / (1 - u * u) := by
  have h1u : (0 : ℝ) < 1 - u := by linarith
  have h1up : (0 : ℝ) < 1 + u := by linarith
  -- mu = (1+u)/(1-u), so log mu = log(1+u) - log(1-u)
  have hμeq : (1 + u) / (1 - u) = μ := by
    rw [hu]
    field_simp
    ring
  have hlogμ : Real.log μ = Real.log (1 + u) - Real.log (1 - u) := by
    rw [← hμeq, Real.log_div h1up.ne' h1u.ne']
  -- Mathlib's atanh series at u
  have hu1' : |u| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
  have H : HasSum (fun k : ℕ => (2 : ℝ) * (1 / ((2 * k + 1 : ℕ) : ℝ))
      * u ^ (2 * k + 1)) (Real.log (1 + u) - Real.log (1 - u)) := by
    simpa using Real.hasSum_log_sub_log_of_abs_lt_one hu1'
  have H' : HasSum (fun k : ℕ => (2 : ℝ) * (1 / ((2 * k + 1 : ℕ) : ℝ))
      * u ^ (2 * k + 1)) (Real.log μ) := by
    rw [hlogμ]
    exact H
  -- the shift: the tail after 81 terms
  have HT0 := (hasSum_nat_add_iff' 81).mpr H'
  have HT : HasSum
      (fun k : ℕ => (2 : ℝ) * (1 / ((2 * (81 + k) + 1 : ℕ) : ℝ))
        * u ^ (2 * (81 + k) + 1))
      (Real.log μ - ∑ k ∈ Finset.range 81,
        (2 : ℝ) * (1 / ((2 * k + 1 : ℕ) : ℝ)) * u ^ (2 * k + 1)) := by
    convert HT0 using 1
    funext k
    rw [add_comm 81 k]
  -- the bridge: the first 81 series terms are the doubled walk
  have hfin : ∑ k ∈ Finset.range 81,
      (2 : ℝ) * (1 / ((2 * k + 1 : ℕ) : ℝ)) * u ^ (2 * k + 1)
      = 2 * genSumVal (u * u) u u (fun k => 2 * (k + 1) + 1)
          (fun _ => false) 80 :=
    log_finsum_bridge u 80
  -- the tail tsum
  have hts : ∑' k, (2 : ℝ) * (1 / ((2 * (81 + k) + 1 : ℕ) : ℝ))
      * u ^ (2 * (81 + k) + 1)
      = Real.log μ - 2 * genSumVal (u * u) u u (fun k => 2 * (k + 1) + 1)
          (fun _ => false) 80 := by
    rw [HT.tsum_eq, hfin]
  -- every tail term is nonnegative (u >= 0)
  have hnn : ∀ k, (0 : ℝ) ≤ (2 : ℝ) * (1 / ((2 * (81 + k) + 1 : ℕ) : ℝ))
      * u ^ (2 * (81 + k) + 1) := by
    intro k
    have hdn : (0 : ℝ) < ((2 * (81 + k) + 1 : ℕ) : ℝ) :=
      by exact_mod_cast (by omega : (0 : ℕ) < 2 * (81 + k) + 1)
    exact mul_nonneg (mul_nonneg (by norm_num) (by positivity))
      (pow_nonneg hu0 _)
  have htsumnn : (0 : ℝ) ≤ ∑' k, (2 : ℝ)
      * (1 / ((2 * (81 + k) + 1 : ℕ) : ℝ))
      * u ^ (2 * (81 + k) + 1) := tsum_nonneg hnn
  -- the geometric envelope
  have hu2 : u * u < 1 := by
    nlinarith [mul_le_mul_of_nonneg_left hu1 hu0]
  have hr0 : (0 : ℝ) ≤ u * u := mul_nonneg hu0 hu0
  have hE : HasSum (fun n : ℕ => (u * u) ^ n) ((1 - u * u)⁻¹) :=
    hasSum_geometric_of_lt_one hr0 hu2
  have hE2 : HasSum (fun n : ℕ => (2 * u ^ 163 / 163) * (u * u) ^ n)
      ((2 * u ^ 163 / 163) * (1 - u * u)⁻¹) :=
    hE.mul_left (2 * u ^ 163 / 163)
  have hEsum : Summable (fun n : ℕ => (2 * u ^ 163 / 163) * (u * u) ^ n) :=
    hE2.summable
  -- per-term comparison: 2u^(163+2k)/(163+2k) <= (2u^163/163)·(u²)^k
  have hle : ∀ k, (2 : ℝ) * (1 / ((2 * (81 + k) + 1 : ℕ) : ℝ))
      * u ^ (2 * (81 + k) + 1)
      ≤ (2 * u ^ 163 / 163) * (u * u) ^ k := by
    intro k
    have hn : (2 * (81 + k) + 1 : ℕ) = 2 * k + 163 := by omega
    have hp := pow_odd_split' u k
    rw [hn, hp, mul_assoc]
    have hd163 : ((163 : ℕ) : ℝ) ≤ ((2 * k + 163 : ℕ) : ℝ) :=
      by exact_mod_cast (by omega : (163 : ℕ) ≤ 2 * k + 163)
    have hdpos : (0 : ℝ) < ((2 * k + 163 : ℕ) : ℝ) :=
      by exact_mod_cast (by omega : (0 : ℕ) < 2 * k + 163)
    have hinv : (1 : ℝ) / ((2 * k + 163 : ℕ) : ℝ) ≤ 1 / 163 := by
      rw [div_le_div_iff₀ hdpos (by norm_num : (0 : ℝ) < 163)]
      exact_mod_cast (by omega : (1 : ℕ) * 163 ≤ 1 * (2 * k + 163))
    have hX : (0 : ℝ) ≤ u ^ 163 * (u * u) ^ k :=
      mul_nonneg (pow_nonneg hu0 _) (pow_nonneg hr0 _)
    calc (2 : ℝ) * ((1 / ((2 * k + 163 : ℕ) : ℝ))
            * (u ^ 163 * (u * u) ^ k))
        ≤ (2 : ℝ) * ((1 / 163) * (u ^ 163 * (u * u) ^ k)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hinv hX) (by norm_num)
      _ = (2 * u ^ 163 / 163) * (u * u) ^ k := by
          field_simp
  -- assemble the tail bound
  have hT : ∑' k, (2 : ℝ) * (1 / ((2 * (81 + k) + 1 : ℕ) : ℝ))
      * u ^ (2 * (81 + k) + 1)
      ≤ (2 * u ^ 163 / 163) * (1 - u * u)⁻¹ := by
    rw [HT.tsum_eq]
    exact hasSum_le hle HT hE2
  -- the RHS in the door's vocabulary
  have hg : genTermVal (u * u) u 80 = u * (u * u) ^ 80 :=
    genTermVal_eq_pow _ _ 80
  have h160 : (u * u) ^ 80 = u ^ 160 := by
    rw [← pow_two, ← pow_mul]
  have h163 : u ^ 163 = u ^ 160 * u ^ 2 * u := by
    rw [show (163 : ℕ) = 160 + 2 + 1 from by omega, pow_add, pow_add]
    norm_num
  have hRHS : (genTermVal (u * u) u 80 * (u * u) / 163) / (1 - u * u)
      + (genTermVal (u * u) u 80 * (u * u) / 163) / (1 - u * u)
      = (2 * u ^ 163 / 163) * (1 - u * u)⁻¹ := by
    rw [hg, h160, h163]
    ring
  -- final assembly
  have hw2 : genSumVal (u * u) u u (fun k => 2 * (k + 1) + 1)
        (fun _ => false) 80
      + genSumVal (u * u) u u (fun k => 2 * (k + 1) + 1)
        (fun _ => false) 80
      = 2 * genSumVal (u * u) u u (fun k => 2 * (k + 1) + 1)
        (fun _ => false) 80 := by
    ring
  rw [hRHS, hw2, ← hts, abs_of_nonneg htsumnn]
  exact hT

/-- THE LN 2 HULL, DISCHARGED: the hln2 hypothesis of B12's log door
is a theorem with no hypotheses — μ = 2, u = 1/3, every machine
condition discharged by numerics. -/
theorem ln2_hull : |Real.log 2
    - (genSumVal ((1 : ℝ)/(3 : ℝ) * ((1 : ℝ)/(3 : ℝ)))
        ((1 : ℝ)/(3 : ℝ)) ((1 : ℝ)/(3 : ℝ))
        (fun k => 2 * (k + 1) + 1) (fun _ => false) 80
      + genSumVal ((1 : ℝ)/(3 : ℝ) * ((1 : ℝ)/(3 : ℝ)))
        ((1 : ℝ)/(3 : ℝ)) ((1 : ℝ)/(3 : ℝ))
        (fun k => 2 * (k + 1) + 1) (fun _ => false) 80)|
    ≤ (genTermVal ((1 : ℝ)/(3 : ℝ) * ((1 : ℝ)/(3 : ℝ)))
        ((1 : ℝ)/(3 : ℝ)) 80
        * ((1 : ℝ)/(3 : ℝ) * ((1 : ℝ)/(3 : ℝ))) / 163)
      / (1 - (1 : ℝ)/(3 : ℝ) * ((1 : ℝ)/(3 : ℝ)))
      + (genTermVal ((1 : ℝ)/(3 : ℝ) * ((1 : ℝ)/(3 : ℝ)))
        ((1 : ℝ)/(3 : ℝ)) 80
        * ((1 : ℝ)/(3 : ℝ) * ((1 : ℝ)/(3 : ℝ))) / 163)
      / (1 - (1 : ℝ)/(3 : ℝ) * ((1 : ℝ)/(3 : ℝ))) :=
  log_ser_hull 2 ((1 : ℝ)/(3 : ℝ)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-! ## The primed log door: the composite with the hulls derived -/

/-- THE PRIMED LOG FRONT DOOR: B12's Rig.log_real statement VERBATIM
minus the three analysis hulls (hser_lo, hser_hi, hln2) — each replaced
by the machine normalization rows the deployed rig guarantees at its
endpoints (μ > 0 and the normalized u = (μ−1)/(μ+1) on [0, 1/3]);
hln2 needs no rows at all (μ = 2, u = 1/3, discharged unconditionally
by ln2_hull). Every other hypothesis — the endpoint lnPos doors' own
machine rows (hguard, hzzguard, hremm), the scaling identities
(hlog_lo, hlog_hi), the ln 2 guard rows (hzz2, hrem2) — is carried
verbatim: R274 closes the analysis, not the machine. The proof IS the
composite: log_ser_hull twice, ln2_hull once, into B12's door. -/
theorem Rig_log_composite_real (g : Rig) (a : Ball) (x : ℝ) (μlo μhi : ℝ)
    (hRig : g.ONE = twoPow g.S)
    (hpos : a.r < a.m)
    (hx : Rig.holdsReal g a x)
    (hnorm_lo : Rig.holdsReal g (lnPosM g (a.m - a.r)) μlo)
    (hguard_lo : (Rig.add g (lnPosM g (a.m - a.r)) (Rig.ofInt g 1)).m
      > (Rig.add g (lnPosM g (a.m - a.r)) (Rig.ofInt g 1)).r)
    (hzzguard_lo : (Rig.sub g (Rig.ofInt g 1)
        (Rig.mul g (lnPosZ g (a.m - a.r)) (lnPosZ g (a.m - a.r)))).m
      > (Rig.sub g (Rig.ofInt g 1)
        (Rig.mul g (lnPosZ g (a.m - a.r)) (lnPosZ g (a.m - a.r)))).r)
    (hremm_lo : (0 : ℝ) ≤ (((lnPosRemB g (a.m - a.r)).m : Int) : ℝ))
    (hpos_lo : (0 : ℝ) < μlo)
    (hu0_lo : (0 : ℝ) ≤ (μlo - 1)/(μlo + 1))
    (hu1_lo : (μlo - 1)/(μlo + 1) ≤ 1/3)
    (hlog_lo : Real.log (((a.m - a.r : Int) : ℝ)/(twoPow g.S : ℝ))
      = Real.log μlo + ((lnPosE g (a.m - a.r) : Int) : ℝ) * Real.log 2)
    (hnorm_hi : Rig.holdsReal g (lnPosM g (a.m + a.r)) μhi)
    (hguard_hi : (Rig.add g (lnPosM g (a.m + a.r)) (Rig.ofInt g 1)).m
      > (Rig.add g (lnPosM g (a.m + a.r)) (Rig.ofInt g 1)).r)
    (hzzguard_hi : (Rig.sub g (Rig.ofInt g 1)
        (Rig.mul g (lnPosZ g (a.m + a.r)) (lnPosZ g (a.m + a.r)))).m
      > (Rig.sub g (Rig.ofInt g 1)
        (Rig.mul g (lnPosZ g (a.m + a.r)) (lnPosZ g (a.m + a.r)))).r)
    (hremm_hi : (0 : ℝ) ≤ (((lnPosRemB g (a.m + a.r)).m : Int) : ℝ))
    (hpos_hi : (0 : ℝ) < μhi)
    (hu0_hi : (0 : ℝ) ≤ (μhi - 1)/(μhi + 1))
    (hu1_hi : (μhi - 1)/(μhi + 1) ≤ 1/3)
    (hlog_hi : Real.log (((a.m + a.r : Int) : ℝ)/(twoPow g.S : ℝ))
      = Real.log μhi + ((lnPosE g (a.m + a.r) : Int) : ℝ) * Real.log 2)
    (hzz2 : (Rig.sub g (Rig.ofInt g 1)
        (Rig.mul g (Rig.ofRat g 1 3) (Rig.ofRat g 1 3))).m
      > (Rig.sub g (Rig.ofInt g 1)
        (Rig.mul g (Rig.ofRat g 1 3) (Rig.ofRat g 1 3))).r)
    (hrem2 : (0 : ℝ) ≤ (((ln2RemB g).m : Int) : ℝ)) :
    Rig.holdsReal g (Rig.log g a) (Real.log x) := by
  exact Rig.log_real g a x μlo μhi hRig hpos hx
    hnorm_lo hguard_lo hzzguard_lo hremm_lo
    (log_ser_hull μlo ((μlo - 1)/(μlo + 1)) hpos_lo rfl hu0_lo hu1_lo)
    hlog_lo
    hnorm_hi hguard_hi hzzguard_hi hremm_hi
    (log_ser_hull μhi ((μhi - 1)/(μhi + 1)) hpos_hi rfl hu0_hi hu1_hi)
    hlog_hi
    hzz2 hrem2 ln2_hull

/-! ## Section B — THE O6 ALPHA-SCALING BORDER: the address -/

/-- The twoPow real cast: the Int twin of 2^k is the real 2^k. -/
private theorem twoPow_real (k : Nat) :
    ((twoPow k : Int) : ℝ) = ((2 ^ k : ℕ) : ℝ) := by
  unfold twoPow
  push_cast
  rfl

/-- The twoPow real positivity (B9's hPc idiom, stated once). -/
private theorem twoPow_posR (k : Nat) :
    (0 : ℝ) < ((twoPow k : ℝ)) := by
  exact_mod_cast twoPow_pos k

/-- The twoPow real addition law (twoPow_add, cast to ℝ). -/
private theorem twoPow_addR (m n : Nat) :
    ((twoPow (m + n) : ℝ)) = ((twoPow m : ℝ)) * ((twoPow n : ℝ)) := by
  exact_mod_cast twoPow_add m n

/-- The twoPow 8 value (the 1/256 constant of the address). -/
private theorem twoPow_8 :
    ((twoPow 8 : ℝ)) = 256 := by
  unfold twoPow
  norm_num

/-- The count never runs backwards: natBitLenAux's fuel recursion can
only add to the counter (the c-offset monotonicity the spec's
exponent arithmetic rides). -/
private theorem natBitLenAux_ge : ∀ (fuel n c : Nat),
    c ≤ natBitLenAux n c fuel := by
  intro fuel
  induction fuel with
  | zero => intro n c; rfl
  | succ f ih =>
    intro n c
    simp only [natBitLenAux]
    split
    · omega
    · exact Nat.le_trans (Nat.le_succ c) (ih (n / 2) (c + 1))

/-- THE FUEL-ADEQUACY LEMMA, OWED AS O5 SINCE R261, DELIVERED: the
two-sided bit length bound by fuel induction — natBitLenAux n c fuel
counts exactly the halvings, so 2^(count−c) ≤ n < 2^(count−c+ 1)
whenever 1 ≤ n ≤ 2^fuel. With c = 1 and fuel = 64 this is the
deployed natBitLen's bound on the whole Int-scale domain (n < 2^63
suffices: the recursion consumes one fuel per halving, and halving
from below 2^63 reaches 1 within 63 steps). -/
theorem natBitLenAux_spec : ∀ (fuel n c : Nat), 1 ≤ n → n ≤ 2 ^ fuel →
    2 ^ (natBitLenAux n c fuel - c) ≤ n
      ∧ n < 2 ^ (natBitLenAux n c fuel - c + 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro n c h1 h2
    rw [pow_zero] at h2
    have hn1 : n = 1 := by omega
    subst hn1
    have hc : natBitLenAux 1 c 0 = c := rfl
    rw [hc]
    have hcc : c - c = 0 := by omega
    rw [hcc]
    norm_num
  | succ f ih =>
    intro n c h1 h2
    simp only [natBitLenAux]
    split
    · -- n = 1: the counter stands at c
      have hn1 : n = 1 := by omega
      subst hn1
      have hcc : c - c = 0 := by omega
      rw [hcc]
      norm_num
    · -- n ≥ 2: halve, count one, recurse
      have hq1 : 1 ≤ n / 2 := by omega
      have hpf : 2 ^ (f + 1) = 2 * 2 ^ f := by rw [pow_succ, mul_comm]
      have h2b : n ≤ 2 * 2 ^ f := by rw [hpf] at h2; exact h2
      have hq2 : n / 2 ≤ 2 ^ f := by omega
      have hge : c + 1 ≤ natBitLenAux (n / 2) (c + 1) f :=
        natBitLenAux_ge f (n / 2) (c + 1)
      obtain ⟨hl, hu⟩ := ih (n / 2) (c + 1) hq1 hq2
      set Q := natBitLenAux (n / 2) (c + 1) f with hQ
      set q := Q - (c + 1) with hq
      have hsub : Q - c = q + 1 := by omega
      rw [hsub]
      have hps1 : 2 ^ (q + 1) = 2 * 2 ^ q := by rw [pow_succ, mul_comm]
      have hps2 : 2 ^ (q + 2) = 2 * 2 ^ (q + 1) := by
        rw [show (q + 2 : ℕ) = (q + 1) + 1 from by omega, pow_succ, mul_comm]
      constructor
      · rw [hps1]
        have hmul : 2 * 2 ^ q ≤ 2 * (n / 2) :=
          Nat.mul_le_mul_left _ hl
        omega
      · rw [hps2]
        have hnq : n / 2 ≤ 2 ^ (q + 1) - 1 := by omega
        have hnle : n ≤ 2 * (n / 2) + 1 := by omega
        omega

/-- THE BIT LENGTH BOUND, REAL FACE: a nonnegative machine magnitude
under the deployed Int-scale fuel row (natAbs < 2^63) is bounded above
by twoPow at its own bit length — the address theorem's comparison
fact, delivered through Int casts (natBitLen's two-sided spec at
c = 1, fuel = 64; the am = 0 edge handled first). -/
theorem bitLenI_bound (am : Int) (h0 : 0 ≤ am) (h1 : am.natAbs < 2 ^ 63) :
    ((am : Int) : ℝ) < ((twoPow (bitLenI am) : ℝ)) := by
  by_cases ham : am = 0
  · subst ham
    have hb : bitLenI (0 : Int) = 0 := by
      unfold bitLenI natBitLen
      simp
    rw [hb]
    unfold twoPow
    norm_num
  · -- am ≥ 1: the spec at c = 1, fuel = 64
    have hn1 : (1 : ℕ) ≤ am.natAbs := by
      have := Int.natAbs_pos.mpr ham
      omega
    have hnfuel : am.natAbs ≤ 2 ^ (am.natAbs + 1) :=
      le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
        (Nat.pow_le_pow_right (by omega : 0 < 2) (Nat.le_succ _))
    have hbl : bitLenI am = natBitLenAux am.natAbs 1 (am.natAbs + 1) := by
      unfold bitLenI natBitLen
      rw [if_neg (by omega)]
    obtain ⟨hlo, hhi⟩ := natBitLenAux_spec (am.natAbs + 1) am.natAbs 1 hn1 hnfuel
    have hge1 : 1 ≤ natBitLenAux am.natAbs 1 (am.natAbs + 1) :=
      natBitLenAux_ge (am.natAbs + 1) am.natAbs 1
    have hbl1 : natBitLenAux am.natAbs 1 (am.natAbs + 1) - 1 + 1
        = natBitLenAux am.natAbs 1 (am.natAbs + 1) := by omega
    rw [hbl1] at hhi
    -- the Int-side comparison, then the cast to ℝ
    have hAbsI : ((am.natAbs : ℕ) : Int) = am := by omega
    have hci : ((am.natAbs : ℕ) : Int)
        < ((2 ^ (natBitLenAux am.natAbs 1 (am.natAbs + 1)) : ℕ) : Int) :=
      by exact_mod_cast hhi
    rw [hAbsI] at hci
    have hcr : ((am : Int) : ℝ)
        < ((twoPow (natBitLenAux am.natAbs 1 (am.natAbs + 1)) : ℝ)) := by
      unfold twoPow
      exact_mod_cast hci
    rw [hbl]
    exact hcr

/-- THE SMALL TRIANGLE STONE: the ball's own trap gives the raw
magnitude bound — |t|·ONE ≤ iabs m + r = mag (iabs_eq_abs, deployed
R251; the triangle |a| ≤ |a − b| + |b| via abs_add). -/
theorem holds_abs_le_mag (g : Rig) (a : Ball) (t : ℝ)
    (hRig : g.ONE = twoPow g.S)
    (hx : Rig.holdsReal g a t) :
    |t| * ((g.ONE : Int) : ℝ) ≤ ((Rig.mag g a : Int) : ℝ) := by
  have hONEpos : (0 : Int) < g.ONE := by
    rw [hRig]; exact twoPow_pos g.S
  have hONEposR : (0 : ℝ) < ((g.ONE : Int) : ℝ) := by
    exact_mod_cast hONEpos
  have htri : |t * ((g.ONE : Int) : ℝ)|
      ≤ |t * ((g.ONE : Int) : ℝ) - ((a.m : Int) : ℝ)|
        + |((a.m : Int) : ℝ)| := by
    have h1 : t * ((g.ONE : Int) : ℝ) - ((a.m : Int) : ℝ)
        + ((a.m : Int) : ℝ) = t * ((g.ONE : Int) : ℝ) := by ring
    have h := abs_add_le (t * ((g.ONE : Int) : ℝ) - ((a.m : Int) : ℝ)) ((a.m : Int) : ℝ)
    rwa [h1] at h
  have hmag : ((Rig.mag g a : Int) : ℝ)
      = |((a.m : Int) : ℝ)| + ((a.r : Int) : ℝ) := by
    unfold Rig.mag
    push_cast
    rw [iabs_eq_abs]
    push_cast
    rfl
  have habsmul : |t| * ((g.ONE : Int) : ℝ)
      = |t * ((g.ONE : Int) : ℝ)| := by
    rw [abs_mul, abs_of_pos hONEposR]
  rw [habsmul]
  unfold Rig.holdsReal at hx
  linarith

/-! ## Stone B6: THE ADDRESS — the O6 alpha-scaling border closed -/

/-- THE O6 ALPHA-SCALING ADDRESS: from the ball's own trap and the
fuel row, the machine address k = imax 0 (bitLenI (mag) + 8 − S) is
DERIVED with its four arms — the scaling identity t = 2^k·x', the
reduction |x'| ≤ 1 (both arms of the address give |x'| ≤ 1/256), the
containment at the FIXED shift (shrB_fixed_real, R267's amendment),
and the address identity itself. The alpha-scaling existential the
exp doors have carried as supposition since R264 is a theorem at the
fixed shift; the deployed-shrB twin stays the R275 seam. -/
theorem Rig_expAddress (g : Rig) (a : Ball) (t : ℝ)
    (hRig : g.ONE = twoPow g.S)
    (ht : Rig.holdsReal g a t)
    (hfuel : (Rig.mag g a).natAbs < 2 ^ 63) :
    ∃ (k : ℕ) (x' : ℝ),
      t = ((2 ^ k : ℕ) : ℝ) * x' ∧ |x'| ≤ 1 ∧
      Rig.holdsReal g (Rig.shrB_fixed g a k) x' ∧
      (imax 0 (((bitLenI (Rig.mag g a) : Int) + 8 - (g.S : Int)))).toNat = k := by
  -- machine rows: the trap forces a nonnegative radius, so mag ≥ 0
  have hx' := ht
  unfold Rig.holdsReal at hx'
  have hr0 : (0 : ℝ) ≤ ((a.r : Int) : ℝ) := le_trans (abs_nonneg _) hx'
  have hrm0 : (0 : Int) ≤ a.r := by exact_mod_cast hr0
  have him0 : (0 : Int) ≤ iabs a.m := by
    rw [iabs_eq_abs]; exact abs_nonneg a.m
  have ham0 : (0 : Int) ≤ Rig.mag g a := by
    unfold Rig.mag
    omega
  -- the triangle stone, divided by the scale
  have htri := holds_abs_le_mag g a t hRig ht
  rw [hRig] at htri
  have htabs : |t| ≤ ((Rig.mag g a : Int) : ℝ) / ((twoPow g.S : ℝ)) := by
    exact (le_div_iff₀ (twoPow_posR g.S)).2 htri
  -- the bit length comparison fact
  have hbl := bitLenI_bound (Rig.mag g a) ham0 hfuel
  -- the witness
  set k := (imax 0 (((bitLenI (Rig.mag g a) : Int) + 8 - (g.S : Int)))).toNat with hkdef
  refine ⟨k, t / ((twoPow k : ℝ)), ?_, ?_, ?_, hkdef.symm⟩
  · -- the scaling identity
    rw [twoPow_real]
    field_simp
  · -- |x'| ≤ 1: the two arms of the address
    by_cases hcase :
        (0 : Int) < ((bitLenI (Rig.mag g a) : Int) + 8 - (g.S : Int))
    · -- arm 1: the address lands positive: S + k = bl + 8
      have hif : imax 0 ((bitLenI (Rig.mag g a) : Int) + 8 - (g.S : Int))
          = ((bitLenI (Rig.mag g a) : Int) + 8 - (g.S : Int)) := by
        simp only [imax]
        rw [if_pos hcase]
      have hkI : ((k : Int))
          = ((bitLenI (Rig.mag g a) : Int) + 8 - (g.S : Int)) := by
        rw [hkdef, hif, Int.toNat_of_nonneg (by omega)]
      have hI : (((g.S + k : ℕ) : Int))
          = (((bitLenI (Rig.mag g a) : ℕ) : Int)) + 8 := by
        push_cast
        omega
      have hSk : g.S + k = bitLenI (Rig.mag g a) + 8 := by omega
      -- the chain: |x'| ≤ mag/2^(S+k) = mag/2^(bl+8) ≤ 2^bl/2^(bl+8) = 1/256
      have hkp : (0 : ℝ) < ((twoPow k : ℝ)) := twoPow_posR k
      have hbp : (0 : ℝ) < ((twoPow (bitLenI (Rig.mag g a)) : ℝ)) :=
        twoPow_posR _
      have h8p : (0 : ℝ) < ((twoPow (bitLenI (Rig.mag g a) + 8) : ℝ)) :=
        twoPow_posR _
      calc |t / ((twoPow k : ℝ))| = |t| / ((twoPow k : ℝ)) := by
            rw [abs_div, abs_of_pos hkp]
        _ ≤ (((Rig.mag g a : Int) : ℝ) / ((twoPow g.S : ℝ)))
            / ((twoPow k : ℝ)) := by
            rw [div_le_div_iff₀ hkp hkp]
            exact mul_le_mul_of_nonneg_right htabs (le_of_lt hkp)
        _ = ((Rig.mag g a : Int) : ℝ) / ((twoPow (g.S + k) : ℝ)) := by
            rw [twoPow_addR g.S k, div_div]
        _ ≤ ((Rig.mag g a : Int) : ℝ)
            / ((twoPow (bitLenI (Rig.mag g a) + 8) : ℝ)) := by
            rw [hSk]
        _ ≤ ((twoPow (bitLenI (Rig.mag g a)) : ℝ))
            / ((twoPow (bitLenI (Rig.mag g a) + 8) : ℝ)) := by
            rw [div_le_div_iff₀ h8p h8p]
            exact mul_le_mul_of_nonneg_right (le_of_lt hbl) (le_of_lt h8p)
        _ = 1 / 256 := by
            rw [twoPow_addR (bitLenI (Rig.mag g a)) 8, twoPow_8]
            field_simp
        _ ≤ 1 := by norm_num
    · -- arm 2: the address lands zero: bl + 8 ≤ S, k = 0
      have hif : imax 0 ((bitLenI (Rig.mag g a) : Int) + 8 - (g.S : Int))
          = 0 := by
        simp only [imax]
        rw [if_neg (by omega)]
      have hk0 : k = 0 := by rw [hkdef, hif]; rfl
      have hS8 : bitLenI (Rig.mag g a) + 8 ≤ g.S := by omega
      have hmono : ((twoPow (bitLenI (Rig.mag g a) + 8) : ℝ))
          ≤ ((twoPow g.S : ℝ)) := by
        unfold twoPow
        exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < 2) hS8
      have h0r : ((twoPow 0 : ℝ)) = 1 := by
        unfold twoPow
        norm_num
      rw [hk0, h0r, div_one]
      have hSp : (0 : ℝ) < ((twoPow g.S : ℝ)) := twoPow_posR g.S
      have hbp : (0 : ℝ) < ((twoPow (bitLenI (Rig.mag g a)) : ℝ)) :=
        twoPow_posR _
      have h8p : (0 : ℝ) < ((twoPow (bitLenI (Rig.mag g a) + 8) : ℝ)) :=
        twoPow_posR _
      calc |t| ≤ ((Rig.mag g a : Int) : ℝ) / ((twoPow g.S : ℝ)) := htabs
        _ ≤ ((twoPow (bitLenI (Rig.mag g a)) : ℝ)) / ((twoPow g.S : ℝ)) := by
            rw [div_le_div_iff₀ hSp hSp]
            exact mul_le_mul_of_nonneg_right (le_of_lt hbl) (le_of_lt hSp)
        _ ≤ ((twoPow (bitLenI (Rig.mag g a)) : ℝ))
            / ((twoPow (bitLenI (Rig.mag g a) + 8) : ℝ)) := by
            rw [div_le_div_iff₀ hSp h8p]
            exact mul_le_mul_of_nonneg_left hmono (le_of_lt hbp)
        _ = 1 / 256 := by
            rw [twoPow_addR (bitLenI (Rig.mag g a)) 8, twoPow_8]
            field_simp
        _ ≤ 1 := by norm_num
  · -- the containment at the fixed shift
    exact shrB_fixed_real g a k t ht

/-! ## Stone B7: THE EXP COMPOSITE, ALPHA-SCALING GONE -/

/-- THE EXP COMPOSITE: the address + B14's exp series hull + B10's
fixed-walk door, assembled — the caller gives the ball's own trap and
two machine rows (the walk-remainder sign at the machine address; the
fuel row), and the composite returns the reduction containment AND the
migrated core's trap of e^t itself. Nothing in the hypothesis
inventory is supposed: the alpha-scaling existential is derived
(Rig_expAddress), the hser hull is derived (exp_hser_le at the derived
|x'| ≤ 1). The deployed def Rig.exp still points at the old core with
the old shift — the R275 seam, honestly named in the header. -/
theorem Rig_expFixed_composite_real (g : Rig) (a : Ball) (t : ℝ)
    (hRig : g.ONE = twoPow g.S)
    (ht : Rig.holdsReal g a t)
    (hremm : (0 : ℝ) ≤ (((expRemFixedB g a
        ((imax 0 (((bitLenI (Rig.mag g a) : Int) + 8 - (g.S : Int)))).toNat)).m : Int) : ℝ))
    (hfuel : (Rig.mag g a).natAbs < 2 ^ 63) :
    Rig.holdsReal g (Rig.shrB_fixed g a
        ((imax 0 (((bitLenI (Rig.mag g a) : Int) + 8 - (g.S : Int)))).toNat))
        (t / ((twoPow ((imax 0 (((bitLenI (Rig.mag g a) : Int) + 8 - (g.S : Int)))).toNat) : ℝ))) ∧
    Rig.holdsReal g (expCoreFixed g a
        ((imax 0 (((bitLenI (Rig.mag g a) : Int) + 8 - (g.S : Int)))).toNat)) (Real.exp t) := by
  obtain ⟨k, x', halpha, hx, hred, hk⟩ :=
    Rig_expAddress g a t hRig ht hfuel
  have hser := exp_hser_le x' hx
  have hremm' : (0 : ℝ) ≤ (((expRemFixedB g a k).m : Int) : ℝ) := by
    rw [← hk]
    exact hremm
  have hdoor := Rig_expFixed_walk_door g a k t x' hRig ht hremm' hser halpha
  have hx'eq : x' = t / ((twoPow k : ℝ)) := by
    rw [halpha, twoPow_real]
    field_simp
  rw [hx'eq] at hdoor
  rw [hk]
  exact hdoor

/-! ## The notary -/

#print axioms log_ser_hull
#print axioms ln2_hull
#print axioms Rig_log_composite_real
#print axioms natBitLenAux_spec
#print axioms bitLenI_bound
#print axioms holds_abs_le_mag
#print axioms Rig_expAddress
#print axioms Rig_expFixed_composite_real
#print axioms genTermVal_eq_pow
#print axioms pow_odd_split
#print axioms pow_odd_split'
#print axioms genSumVal_log_step
#print axioms genSumVal_log_partial
#print axioms log_finsum_bridge
#print axioms twoPow_real
#print axioms twoPow_posR
#print axioms twoPow_addR
#print axioms twoPow_8
#print axioms natBitLenAux_ge

end BallAlg2
