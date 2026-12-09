/-
R307 — THE EXPLICIT CUT (CutFormula_R307.lean, the 272nd-ask window, opened
through an interruption: the worker generation died mid-pulse last turn, the
window held by the failsafe, nothing lost, and the seam survived it whole).

THE SEAM (Gemini's green handoff, baseline 76a59d4, 122/122 green on Monty):
R306 sealed the quantitative truncation — the error at the cut IS the shifted
tail, the geometric rate rides it by pure consumption, and the ε-threshold cut
EXISTS (summability alone, nonneg never needed). Gemini's honest border #1
names this seam: the explicit N(ε) formula — turning the geometric truncation
rate into a closed-form cut. Existence says the door is there; this window
writes the address.

THE SPINE, most irreducible:
* The absorption key (the window's one real lemma-pair): the polynomial tail
  factor (N+1)^s is ABSORBED into a slower geometric — τ := (1+ρ)/2, the
  closed-form crossover N₁ := ⌈(2^s − 1)·2ρ/(1−ρ)⌉, the closed constant
  K := (N₁+1)^s:
    r307_binom_bound — (1+x)^s ≤ 1 + (2^s − 1)·x on [0,1] (induction on s,
                        zero name-bets beyond pow_succ and bedrock mul lemmas);
    r307_crossover   — past N₁ the sequence (N+1)^s·(ρ/τ)^N stops rising
                        (the binom bound + the N₁ arithmetic, stated
                        cross-multiplied, zero division of the rate);
    r307_absorb      — ∀ N, (N+1)^s·ρ^N ≤ K·τ^N: below the crossover both
                        factors are monotone (pow against pow); above it the
                        chain rides the crossover step by step.
* r307_geometric_cut — THE CLOSED-FORM GEOMETRIC CUT: for C ≥ 0, τ ∈ (0,1),
                        ε > 0, at N := ⌈(log C − log ε)/log(1/τ)⌉ + 1 the
                        book C·τ^N is under ε. Name-bets R1–R7 (the log and
                        ceiling API) pre-registered in the receipt with
                        fallbacks; C = 0 rides log 0 = 0 and mul_zero.
* r307_cut           — THE HEAD THEOREM: any book carrying a geometric
                        truncation rate (constant D ≥ 0 handed in as a
                        hypothesis) gets the closed-form cut — at the explicit
                        N(ε) below, the truncation error is under ε. NO
                        summability hypothesis, NO nonneg hypothesis: the
                        rate is the whole engine. The (1−ρ)^mstar factor is
                        never divided (R306 border #4's law): the formula's
                        tolerance is ε·(1−ρ)^mstar — scaled UP by
                        multiplication — and the proof cancels the factor
                        once at the very end.
* r307_fused_cut     — the fused book's D-package: the rate constant exists
                        (r306_fused_trunc consumed, D ⊔ 0 normalizes the
                        sign without an absurdity), the rate holds at it, and
                        every tolerance is met at the closed-form cut
                        computed from it — the ∃-shape Phase 3 obtains once
                        and keeps forever.
* The teeth: r307_mstar1_tooth (at mstar = 1 the polynomial vanishes and
                        K = 1 — the pure geometric cut is the whole story),
                        r307_witness_cut (at R302's witness the closed form
                        cuts the true witness book under ε, r306_witness_trunc
                        consumed through r307_cut at mstar := 3, the witness's
                        own (1−ρ)³ convention).

HONEST BORDERS (named, never smuggled):
1. D is an INPUT: the rate constant rides as a hypothesis — the formula is
   closed GIVEN the rate; the ∃-D is r306_fused_trunc's to give (and
   r307_fused_cut gives it).
2. The transcendental enters at the FORMULA layer only (Real.log — the
   natural-logarithm letter of the geometric rate); the rate layer and the
   absorption key are untouched by it.
3. K := (N₁+1)^s is closed but NOT optimal — the formula's cut overshoots the
   true minimal cut (the preflight measures the overshoot honestly: no search,
   by construction, is both the price and the promise).
4. (1−ρ)^mstar never divides: the tolerance scales up by multiplication, the
   factor cancels once at the very end (the R306 border #4 law, held).
5. mstar is ARBITRARY in the head theorem (s := mstar − 1 truncated); the
   mstar ≥ 1 demand is the fused chain's own, carried by r306_fused_trunc.
6. The head theorem needs NO nonneg and NO summability — an alternating book
   rides the cut the moment it carries a rate (the preflight's Book C verifies
   this numerically; R306's abs-law border does not recur because the rate
   hypothesis already carries the sign).
7. ρ < 1 stays load-bearing the R302–R306 way on every fused statement (the
   growth refutation stands behind the line).

ZERO decide, ZERO norm_num, ZERO sorry, the notary inside the namespace,
end CutFormula LAST. Compile card: R1–R14 in CutFormula_R307_receipt.txt.

Wire-up: import YangMills.DualBook.CutFormula after TruncError in
YangMills/FullComposite.lean (the 123rd module); file drops to
YangMills/DualBook/CutFormula.lean.
-/
import YangMills.DualBook.TruncError

/-!
# R307 — the explicit cut
-/

namespace CutFormula

open BlockBridge MultiToll ScaleFusion TailDecay TsumBound HeadTail TruncError

/-! ## The constants (all closed-form, zero search) -/

/-- The half-decay: the slower geometric the polynomial tail is absorbed into. -/
noncomputable def r307_tau (ρ : ℝ) : ℝ := (1 + ρ) / 2

/-- The crossover: past this cut the sequence (N+1)^s·(ρ/τ)^N stops rising.
Closed form, no search: ⌈(2^s − 1)·2ρ/(1−ρ)⌉. -/
noncomputable def r307_N1 (ρ : ℝ) (s : ℕ) : ℕ := Nat.ceil (((2:ℝ) ^ s - 1) * 2 * ρ / (1 - ρ))

/-- The absorption constant: the closed-form price of absorbing the
polynomial (N+1)^s into the slower geometric τ^N. -/
noncomputable def r307_K (ρ : ℝ) (s : ℕ) : ℝ := ((r307_N1 ρ s : ℝ) + 1) ^ s

/-! ## Section A — the absorption key (the window's one real lemma-pair) -/

/-- THE BINOMIAL BOUND: on [0,1] the power (1+x)^s is linear in x up to the
constant 2^s − 1 — by induction on s, zero name-bets beyond pow_succ and the
bedrock mul lemmas. -/
theorem r307_binom_bound (s : ℕ) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (1 + x) ^ s ≤ 1 + ((2:ℝ) ^ s - 1) * x := by
  induction s with
  | zero => simp
  | succ s ih =>
      have h1 : (1:ℝ) ≤ (2:ℝ) ^ s := one_le_pow₀ (by linarith : (1:ℝ) ≤ 2)
      have hA : (0:ℝ) ≤ (2:ℝ) ^ s - 1 := by linarith
      have hnn : (0:ℝ) ≤ 1 + x := by linarith
      have hnn2 : (0:ℝ) ≤ 1 + ((2:ℝ) ^ s - 1) * x := by
        have := mul_nonneg hA hx0
        linarith
      have hxsq : x * x ≤ x := (mul_le_mul_of_nonneg_left hx1 hx0).trans_eq (mul_one x)
      have hstep1 : (1 + x) ^ (s + 1) ≤ (1 + ((2:ℝ) ^ s - 1) * x) * (1 + x) := by
        rw [pow_succ]
        exact mul_le_mul ih (le_refl (1 + x)) hnn hnn2
      have hstep2 : (1 + ((2:ℝ) ^ s - 1) * x) * (1 + x)
          = 1 + ((2:ℝ) ^ s - 1) * x + x + ((2:ℝ) ^ s - 1) * (x * x) := by ring
      have hstep3 : ((2:ℝ) ^ s - 1) * (x * x) ≤ ((2:ℝ) ^ s - 1) * x :=
        mul_le_mul_of_nonneg_left hxsq hA
      have hpow : (2:ℝ) ^ (s + 1) = 2 * (2:ℝ) ^ s := by rw [pow_succ]; ring
      rw [hpow]
      calc (1 + x) ^ (s + 1) ≤ 1 + ((2:ℝ) ^ s - 1) * x + x + ((2:ℝ) ^ s - 1) * (x * x) :=
            hstep1.trans_eq hstep2
        _ ≤ 1 + ((2:ℝ) ^ s - 1) * x + x + ((2:ℝ) ^ s - 1) * x := by linarith
        _ = 1 + (2 * (2:ℝ) ^ s - 1) * x := by ring

/-- THE CROSSOVER: past N₁ the sequence (N+1)^s·(ρ/τ)^N stops rising —
stated cross-multiplied ((N+2)^s·ρ ≤ (N+1)^s·τ), so the rate is never
divided. The binomial bound supplies the ratio; the N₁ arithmetic supplies
the cutoff. -/
theorem r307_crossover (ρ : ℝ) (hρ : 0 < ρ) (hρlt : ρ < 1) (s N : ℕ)
    (hN : r307_N1 ρ s ≤ N) :
    ((N : ℝ) + 2) ^ s * ρ ≤ ((N : ℝ) + 1) ^ s * r307_tau ρ := by
  have h1ρ : (0:ℝ) < 1 - ρ := by linarith
  have hN1real : ((2:ℝ) ^ s - 1) * 2 * ρ / (1 - ρ) ≤ (N : ℝ) := by
    have hceil := Nat.le_ceil (((2:ℝ) ^ s - 1) * 2 * ρ / (1 - ρ))
    have hmono : ((r307_N1 ρ s : ℝ)) ≤ (N : ℝ) := by exact_mod_cast hN
    show ((2:ℝ) ^ s - 1) * 2 * ρ / (1 - ρ) ≤ (N : ℝ)
    have hdef : (r307_N1 ρ s : ℝ)
        = Nat.ceil (((2:ℝ) ^ s - 1) * 2 * ρ / (1 - ρ)) := rfl
    rw [hdef] at hmono
    linarith
  rw [div_le_iff₀ h1ρ] at hN1real
  -- hN1real : (2^s−1)·2·ρ ≤ (↑N)·(1−ρ)
  have hkey : ((2:ℝ) ^ s - 1) * ρ / ((N : ℝ) + 1) ≤ (1 - ρ) / 2 := by
    have hposN : (0:ℝ) < (N : ℝ) + 1 := by positivity
    rw [div_le_iff₀ hposN]
    linarith [hN1real, hρlt]
  -- the binomial bound at x = 1/((N:ℝ)+1):
  have hx0 : (0:ℝ) ≤ 1 / ((N : ℝ) + 1) := by positivity
  have hx1 : 1 / ((N : ℝ) + 1) ≤ 1 := by
    have hposN : (0:ℝ) < (N : ℝ) + 1 := by positivity
    exact (div_le_one hposN).2 (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have hbin := r307_binom_bound s (1 / ((N : ℝ) + 1)) hx0 hx1
  have hdiv1 : (1:ℝ) + 1 / ((N : ℝ) + 1) = ((N : ℝ) + 2) / ((N : ℝ) + 1) := by
    have hne : (N : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  rw [hdiv1] at hbin
  have hstep : (((N : ℝ) + 2) / ((N : ℝ) + 1)) ^ s * ρ
      ≤ ρ + ((2:ℝ) ^ s - 1) * ρ / ((N : ℝ) + 1) := by
    calc (((N : ℝ) + 2) / ((N : ℝ) + 1)) ^ s * ρ
        ≤ (1 + ((2:ℝ) ^ s - 1) * (1 / ((N : ℝ) + 1))) * ρ :=
          mul_le_mul_of_nonneg_right hbin hρ.le
      _ = ρ + ((2:ℝ) ^ s - 1) * ρ / ((N : ℝ) + 1) := by ring
  have hmid : (((N : ℝ) + 2) / ((N : ℝ) + 1)) ^ s * ρ ≤ r307_tau ρ := by
    have hτeq : ρ + (1 - ρ) / 2 = r307_tau ρ := by
      show ρ + (1 - ρ) / 2 = (1 + ρ) / 2
      ring
    calc (((N : ℝ) + 2) / ((N : ℝ) + 1)) ^ s * ρ
        ≤ ρ + ((2:ℝ) ^ s - 1) * ρ / ((N : ℝ) + 1) := hstep
      _ ≤ ρ + (1 - ρ) / 2 := by linarith
      _ = r307_tau ρ := hτeq
  -- cross-multiply to the goal shape:
  have hpos : (0:ℝ) < ((N : ℝ) + 1) ^ s := by positivity
  have hmid2 : ((N : ℝ) + 2) ^ s * ρ / ((N : ℝ) + 1) ^ s ≤ r307_tau ρ := by
    have h1 := hmid
    rw [div_pow] at h1
    rw [div_mul_eq_mul_div] at h1
    exact h1
  rw [div_le_iff₀ hpos] at hmid2
  exact hmid2.trans_eq (mul_comm _ _)

/-- THE CHAIN STEP: the F-sequence (N+1)^s·(ρ/τ)^N is non-increasing past the
crossover — the crossover consumed at one step, cancellation by the positive
ratio power. -/
theorem r307_chain_step (ρ : ℝ) (hρ : 0 < ρ) (hρlt : ρ < 1) (s m : ℕ)
    (hm : r307_N1 ρ s ≤ m) :
    ((m : ℝ) + 2) ^ s * (ρ / r307_tau ρ) ^ (m + 1)
      ≤ ((m : ℝ) + 1) ^ s * (ρ / r307_tau ρ) ^ m := by
  have hτ0 : (0:ℝ) < r307_tau ρ := by
    show (0:ℝ) < (1 + ρ) / 2
    linarith
  have hcros := r307_crossover ρ hρ hρlt s m hm
  have hinv : (0:ℝ) < 1 / r307_tau ρ := by
    have h1 : (0:ℝ) < 1 := by simp
    exact div_pos h1 hτ0
  have hnum : ((m : ℝ) + 2) ^ s * (ρ / r307_tau ρ) ≤ ((m : ℝ) + 1) ^ s := by
    have hstep := mul_le_mul_of_nonneg_right hcros hinv.le
    have hcancel : ((m : ℝ) + 1) ^ s * r307_tau ρ * (1 / r307_tau ρ)
        = ((m : ℝ) + 1) ^ s := by
      have hne : r307_tau ρ ≠ 0 := hτ0.ne'
      field_simp
    have hleft : ((m : ℝ) + 2) ^ s * ρ * (1 / r307_tau ρ)
        = ((m : ℝ) + 2) ^ s * (ρ / r307_tau ρ) := by ring
    rw [← hcancel]
    rw [← hleft]
    exact hstep
  have hq : (0:ℝ) ≤ (ρ / r307_tau ρ) ^ m :=
    pow_nonneg (div_nonneg hρ.le hτ0.le) m
  rw [pow_succ, ← mul_assoc, mul_right_comm]
  exact mul_le_mul_of_nonneg_right hnum hq

/-- THE ABSORPTION: for every cut N the polynomial-geometric tail factor sits
under the closed constant K := (N₁+1)^s times the slower geometric — below
the crossover both factors are monotone (pow against pow); above it the chain
rides the crossover step by step (induction on the distance past N₁). -/
theorem r307_absorb (ρ : ℝ) (hρ : 0 < ρ) (hρlt : ρ < 1) (s N : ℕ) :
    ((N : ℝ) + 1) ^ s * ρ ^ N ≤ r307_K ρ s * (r307_tau ρ) ^ N := by
  have hτ0 : (0:ℝ) < r307_tau ρ := by
    show (0:ℝ) < (1 + ρ) / 2
    linarith
  have hτρ : ρ ≤ r307_tau ρ := le_of_lt (by
    show ρ < (1 + ρ) / 2
    linarith)
  rcases Nat.le_total N (r307_N1 ρ s) with hN | hN
  · have h1 : ((N : ℝ) + 1) ^ s ≤ ((r307_N1 ρ s : ℝ) + 1) ^ s := by
      refine pow_le_pow_left₀ (by positivity) ?_ s
      have hle : (N : ℝ) ≤ (r307_N1 ρ s : ℝ) := by exact_mod_cast hN
      linarith
    have h2 : ρ ^ N ≤ (r307_tau ρ) ^ N := pow_le_pow_left₀ hρ.le hτρ N
    exact mul_le_mul h1 h2 (pow_nonneg hρ.le N) (by unfold r307_K; positivity)
  · -- the chain: F(m) := (m+1)^s·(ρ/τ)^m is non-increasing past N₁
    have hchain : ∀ d : ℕ, ∀ m : ℕ, m = r307_N1 ρ s + d →
        ((m : ℝ) + 1) ^ s * (ρ / r307_tau ρ) ^ m
          ≤ ((r307_N1 ρ s : ℝ) + 1) ^ s * (ρ / r307_tau ρ) ^ (r307_N1 ρ s) := by
      intro d
      induction d with
      | zero => intro m hm; subst hm; exact le_refl _
      | succ d ih =>
          intro m hm
          have hm' : m = (r307_N1 ρ s + d) + 1 := by omega
          subst hm'
          have hstep := r307_chain_step ρ hρ hρlt s (r307_N1 ρ s + d)
            (Nat.le_add_right (r307_N1 ρ s) d)
          have hih := ih (r307_N1 ρ s + d) rfl
          have hcast : (((r307_N1 ρ s + d + 1 : ℕ) : ℝ) + 1) ^ s
              = (((r307_N1 ρ s + d : ℕ) : ℝ) + 2) ^ s := by
            push_cast
            ring
          rw [hcast]
          exact hstep.trans hih
    have hF := hchain (N - r307_N1 ρ s) N (Nat.add_sub_cancel' hN).symm
    have hle1 : (ρ / r307_tau ρ) ^ (r307_N1 ρ s) ≤ 1 :=
      pow_le_one₀ (div_nonneg hρ.le hτ0.le) ((div_le_one hτ0).2 hτρ)
    have hgoal : ((N : ℝ) + 1) ^ s * (ρ / r307_tau ρ) ^ N
        ≤ ((r307_N1 ρ s : ℝ) + 1) ^ s := by
      calc ((N : ℝ) + 1) ^ s * (ρ / r307_tau ρ) ^ N
          ≤ ((r307_N1 ρ s : ℝ) + 1) ^ s * (ρ / r307_tau ρ) ^ (r307_N1 ρ s) := hF
        _ ≤ ((r307_N1 ρ s : ℝ) + 1) ^ s * 1 :=
              mul_le_mul_of_nonneg_left hle1 (by positivity)
        _ = ((r307_N1 ρ s : ℝ) + 1) ^ s := by ring
    have hconv : ((N : ℝ) + 1) ^ s * ρ ^ N
        = ((N : ℝ) + 1) ^ s * (ρ / r307_tau ρ) ^ N * (r307_tau ρ) ^ N := by
      have hz : (r307_tau ρ) ^ N ≠ 0 := pow_ne_zero N hτ0.ne'
      rw [div_pow, mul_assoc, div_mul_cancel₀ _ hz]
    rw [hconv]
    exact mul_le_mul_of_nonneg_right hgoal (pow_nonneg hτ0.le N)

/-! ## Section B — the cut layer -/

/-- THE CLOSED-FORM GEOMETRIC CUT: for C ≥ 0, τ ∈ (0,1), ε > 0, at the
explicit cut N := ⌈(log C − log ε)/log(1/τ)⌉ + 1 the geometric book C·τ^N is
under ε. Name-bets R1–R7 (the log and ceiling API) pre-registered in the
receipt with fallbacks; the C = 0 case rides log 0 = 0 and mul_zero — no case
split on the formula itself. -/
theorem r307_geometric_cut (C τ ε : ℝ) (hC : 0 ≤ C) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hε : 0 < ε) :
    C * τ ^ (Nat.ceil ((Real.log C - Real.log ε) / Real.log (1 / τ)) + 1) < ε := by
  rcases eq_or_lt_of_le hC with rfl | hC0
  · simpa using hε
  · have h1t : (1:ℝ) < 1 / τ := (lt_div_iff₀ hτ0).2 (by rw [one_mul]; exact hτ1)
    have hL : (0:ℝ) < Real.log (1 / τ) := Real.log_pos h1t
    have h1 : (Real.log C - Real.log ε) / Real.log (1 / τ)
        ≤ ((Nat.ceil ((Real.log C - Real.log ε) / Real.log (1 / τ)) : ℕ) : ℝ) :=
      Nat.le_ceil _
    have h2 : ((Nat.ceil ((Real.log C - Real.log ε) / Real.log (1 / τ)) : ℕ) : ℝ)
        < ((Nat.ceil ((Real.log C - Real.log ε) / Real.log (1 / τ)) : ℕ) : ℝ) + 1 :=
      lt_add_one _
    have hwlt : (Real.log C - Real.log ε) / Real.log (1 / τ)
        < ((Nat.ceil ((Real.log C - Real.log ε) / Real.log (1 / τ)) + 1 : ℕ) : ℝ) := by
      have hcast : (((Nat.ceil ((Real.log C - Real.log ε) / Real.log (1 / τ)) : ℕ) : ℝ) + 1 : ℝ)
          = (((Nat.ceil ((Real.log C - Real.log ε) / Real.log (1 / τ)) + 1 : ℕ) : ℝ)) := by
        push_cast
        ring
      rw [← hcast]
      linarith
    have hprod : Real.log C - Real.log ε
        < ((Nat.ceil ((Real.log C - Real.log ε) / Real.log (1 / τ)) + 1 : ℕ) : ℝ)
          * Real.log (1 / τ) := by
      have h := mul_lt_mul_of_pos_right hwlt hL
      rwa [div_mul_cancel₀ _ (ne_of_gt hL)] at h
    have hinv : Real.log (1 / τ) = -Real.log τ := by
      rw [one_div, Real.log_inv]
    replace hprod := hprod.trans_eq (congrArg _ hinv)
    have hlogpow : Real.log (τ ^ (Nat.ceil ((Real.log C - Real.log ε) / Real.log (1 / τ)) + 1))
        = ((Nat.ceil ((Real.log C - Real.log ε) / Real.log (1 / τ)) + 1 : ℕ) : ℝ) * Real.log τ :=
      Real.log_pow _ _
    have hlogmul : Real.log (C * τ ^ (Nat.ceil ((Real.log C - Real.log ε) / Real.log (1 / τ)) + 1))
        = Real.log C
          + ((Nat.ceil ((Real.log C - Real.log ε) / Real.log (1 / τ)) + 1 : ℕ) : ℝ) * Real.log τ := by
      rw [Real.log_mul hC0.ne' (pow_pos hτ0 _).ne', hlogpow]
    have hlt : Real.log (C * τ ^ (Nat.ceil ((Real.log C - Real.log ε) / Real.log (1 / τ)) + 1))
        < Real.log ε := by
      rw [hlogmul]
      linarith
    have hexp := (Real.exp_lt_exp).2 hlt
    rwa [Real.exp_log (mul_pos hC0 (pow_pos hτ0 _)), Real.exp_log hε] at hexp

/-- THE HEAD THEOREM — THE EXPLICIT CUT: any book carrying a geometric
truncation rate (constant D ≥ 0 handed in) gets the closed-form cut. At
N(ε) := ⌈(log(D·K·fac s) − log(ε·(1−ρ)^mstar))/log(1/τ)⌉ + 1 the truncation
error is under ε. NO summability, NO nonneg, and mstar is ARBITRARY (s :=
mstar − 1 truncated; the mstar ≥ 1 demand belongs to the fused chain, carried
by r306_fused_trunc's own hm1) — the rate hypothesis is the whole engine.
The (1−ρ)^mstar factor is never divided: the formula's tolerance is
ε·(1−ρ)^mstar, scaled UP by multiplication, and the proof cancels the factor
once at the very end. -/
theorem r307_cut (g : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (hρlt : ρ < 1)
    (mstar : ℕ) (D : ℝ) (hD0 : 0 ≤ D)
    (hD : ∀ N : ℕ, (1 - ρ) ^ mstar *
        |∑' k, g k - ∑ k ∈ Finset.range N, g k|
      ≤ D * ρ ^ N * ((N : ℝ) + 1) ^ (mstar - 1) * fac (mstar - 1))
    (ε : ℝ) (hε : 0 < ε) :
    |∑' k, g k - ∑ k ∈ Finset.range (Nat.ceil ((Real.log (D * r307_K ρ (mstar - 1) * fac (mstar - 1)) - Real.log (ε * (1 - ρ) ^ mstar)) / Real.log (1 / r307_tau ρ)) + 1), g k| < ε := by
  have hτ0 : (0:ℝ) < r307_tau ρ := by
    show (0:ℝ) < (1 + ρ) / 2
    linarith
  have hτ1 : r307_tau ρ < 1 := by
    show (1 + ρ) / 2 < 1
    linarith
  have hfac0 : (0:ℝ) ≤ fac (mstar - 1) := fac_nonneg (mstar - 1)
  have hK0 : (0:ℝ) ≤ r307_K ρ (mstar - 1) := by unfold r307_K; positivity
  have hC0 : (0:ℝ) ≤ D * r307_K ρ (mstar - 1) * fac (mstar - 1) :=
    mul_nonneg (mul_nonneg hD0 hK0) hfac0
  have hε' : (0:ℝ) < ε * (1 - ρ) ^ mstar := mul_pos hε (pow_pos (by linarith) mstar)
  have hB := r307_geometric_cut (D * r307_K ρ (mstar - 1) * fac (mstar - 1))
    (r307_tau ρ) (ε * (1 - ρ) ^ mstar) hC0 hτ0 hτ1 hε'
  have habs := r307_absorb ρ hρ hρlt (mstar - 1)
    (Nat.ceil ((Real.log (D * r307_K ρ (mstar - 1) * fac (mstar - 1)) - Real.log (ε * (1 - ρ) ^ mstar)) / Real.log (1 / r307_tau ρ)) + 1)
  have hrate := hD (Nat.ceil ((Real.log (D * r307_K ρ (mstar - 1) * fac (mstar - 1)) - Real.log (ε * (1 - ρ) ^ mstar)) / Real.log (1 / r307_tau ρ)) + 1)
  have hchain : D * ρ ^ (Nat.ceil ((Real.log (D * r307_K ρ (mstar - 1) * fac (mstar - 1)) - Real.log (ε * (1 - ρ) ^ mstar)) / Real.log (1 / r307_tau ρ)) + 1)
        * (((Nat.ceil ((Real.log (D * r307_K ρ (mstar - 1) * fac (mstar - 1)) - Real.log (ε * (1 - ρ) ^ mstar)) / Real.log (1 / r307_tau ρ)) + 1 : ℕ) : ℝ) + 1) ^ (mstar - 1)
        * fac (mstar - 1)
      ≤ D * r307_K ρ (mstar - 1) * fac (mstar - 1)
        * (r307_tau ρ) ^ (Nat.ceil ((Real.log (D * r307_K ρ (mstar - 1) * fac (mstar - 1)) - Real.log (ε * (1 - ρ) ^ mstar)) / Real.log (1 / r307_tau ρ)) + 1) := by
    calc D * ρ ^ (Nat.ceil ((Real.log (D * r307_K ρ (mstar - 1) * fac (mstar - 1)) - Real.log (ε * (1 - ρ) ^ mstar)) / Real.log (1 / r307_tau ρ)) + 1)
        * (((Nat.ceil ((Real.log (D * r307_K ρ (mstar - 1) * fac (mstar - 1)) - Real.log (ε * (1 - ρ) ^ mstar)) / Real.log (1 / r307_tau ρ)) + 1 : ℕ) : ℝ) + 1) ^ (mstar - 1)
        * fac (mstar - 1)
        = (D * fac (mstar - 1)) * ((((Nat.ceil ((Real.log (D * r307_K ρ (mstar - 1) * fac (mstar - 1)) - Real.log (ε * (1 - ρ) ^ mstar)) / Real.log (1 / r307_tau ρ)) + 1 : ℕ) : ℝ) + 1) ^ (mstar - 1) * ρ ^ (Nat.ceil ((Real.log (D * r307_K ρ (mstar - 1) * fac (mstar - 1)) - Real.log (ε * (1 - ρ) ^ mstar)) / Real.log (1 / r307_tau ρ)) + 1)) := by ring
      _ ≤ (D * fac (mstar - 1)) * (r307_K ρ (mstar - 1) * (r307_tau ρ) ^ (Nat.ceil ((Real.log (D * r307_K ρ (mstar - 1) * fac (mstar - 1)) - Real.log (ε * (1 - ρ) ^ mstar)) / Real.log (1 / r307_tau ρ)) + 1)) :=
            mul_le_mul_of_nonneg_left habs (mul_nonneg hD0 hfac0)
      _ = D * r307_K ρ (mstar - 1) * fac (mstar - 1)
        * (r307_tau ρ) ^ (Nat.ceil ((Real.log (D * r307_K ρ (mstar - 1) * fac (mstar - 1)) - Real.log (ε * (1 - ρ) ^ mstar)) / Real.log (1 / r307_tau ρ)) + 1) := by ring
  have hfinal : (1 - ρ) ^ mstar *
      |∑' k, g k - ∑ k ∈ Finset.range (Nat.ceil ((Real.log (D * r307_K ρ (mstar - 1) * fac (mstar - 1)) - Real.log (ε * (1 - ρ) ^ mstar)) / Real.log (1 / r307_tau ρ)) + 1), g k|
      < (1 - ρ) ^ mstar * ε :=
    lt_of_le_of_lt (hrate.trans hchain) (hB.trans_eq (mul_comm ε _))
  exact lt_of_mul_lt_mul_left hfinal (pow_nonneg (by linarith) mstar)

/-- THE FUSED D-PACKAGE: under the R301 hypothesis list (carried VERBATIM),
the rate constant exists (r306_fused_trunc consumed; D ⊔ 0 normalizes the
sign without an absurdity — a negative D contradicts the rate at N = 0, and
max fixes it for free), the rate holds at it, and every tolerance is met at
the closed-form cut computed from it — the ∃-shape Phase 3 obtains once and
keeps forever. -/
theorem r307_fused_cut (d M : ℕ → ℕ) (c : ℕ → ℕ → ℂ) (L : ℕ → List (ℂ × ℕ))
    (v : ∀ i, Fin (d i) → ℂ) (f : ℕ → ℕ → ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (hρlt : ρ < 1)
    (hroots : ∀ i (j : Fin (d i)),
      v i j ^ (d i) + ∑ r ∈ Finset.range (d i), c i r * v i j ^ r = 0)
    (hdist : ∀ i (j j' : Fin (d i)), j ≠ j' → v i j ≠ v i j')
    (hν : ∀ i (j : Fin (d i)) (p : ℂ × ℕ), p ∈ L i → p.1 ≠ v i j)
    (hf : ∀ i, MultiAnnM (c i) (d i) (L i) (f i))
    (hpr : ∀ i, (L i).Pairwise (fun p q => p.1 ≠ q.1))
    (hnil : ∀ i, ∀ p ∈ L i, p.1 ≠ 0 ∨ p.2 ≤ 1)
    (hmu : ∀ i, ∀ p ∈ L i, ‖p.1‖ ≤ ρ)
    (hρv : ∀ i (j : Fin (d i)), ‖v i j‖ ≤ ρ)
    (hM : ∀ i, ∀ p ∈ L i, p.2 ≤ M i)
    (n mstar : ℕ) (hm1 : 1 ≤ mstar)
    (hmax : ∀ i, i < n → M i ≤ mstar) :
    ∃ D : ℝ, 0 ≤ D ∧
      (∀ N : ℕ, (1 - ρ) ^ mstar *
          |∑' k, ∑ i ∈ Finset.range n, ‖f i k‖ - ∑ k ∈ Finset.range N, ∑ i ∈ Finset.range n, ‖f i k‖|
        ≤ D * ρ ^ N * ((N : ℝ) + 1) ^ (mstar - 1) * fac (mstar - 1)) ∧
      (∀ ε : ℝ, 0 < ε →
        |∑' k, ∑ i ∈ Finset.range n, ‖f i k‖
            - ∑ k ∈ Finset.range (Nat.ceil ((Real.log (D * r307_K ρ (mstar - 1) * fac (mstar - 1)) - Real.log (ε * (1 - ρ) ^ mstar)) / Real.log (1 / r307_tau ρ)) + 1),
                ∑ i ∈ Finset.range n, ‖f i k‖|
          < ε) := by
  obtain ⟨D, hD⟩ := r306_fused_trunc d M c L v f ρ hρ hρlt hroots hdist hν hf hpr
    hnil hmu hρv hM n mstar hm1 hmax
  have hpos_factor : ∀ N : ℕ, (0:ℝ) ≤ ρ ^ N * ((N : ℝ) + 1) ^ (mstar - 1) * fac (mstar - 1) := by
    intro N
    exact mul_nonneg (mul_nonneg (pow_nonneg hρ.le N) (by positivity))
      (fac_nonneg _)
  have hrate' : ∀ N : ℕ, (1 - ρ) ^ mstar *
      |∑' k, ∑ i ∈ Finset.range n, ‖f i k‖ - ∑ k ∈ Finset.range N, ∑ i ∈ Finset.range n, ‖f i k‖|
    ≤ (D ⊔ 0) * ρ ^ N * ((N : ℝ) + 1) ^ (mstar - 1) * fac (mstar - 1) := by
    intro N
    calc (1 - ρ) ^ mstar *
          |∑' k, ∑ i ∈ Finset.range n, ‖f i k‖ - ∑ k ∈ Finset.range N, ∑ i ∈ Finset.range n, ‖f i k‖|
        ≤ D * ρ ^ N * ((N : ℝ) + 1) ^ (mstar - 1) * fac (mstar - 1) := hD N
      _ = D * (ρ ^ N * ((N : ℝ) + 1) ^ (mstar - 1) * fac (mstar - 1)) := by ring
      _ ≤ (D ⊔ 0) * (ρ ^ N * ((N : ℝ) + 1) ^ (mstar - 1) * fac (mstar - 1)) :=
            mul_le_mul_of_nonneg_right (le_max_left D 0) (hpos_factor N)
      _ = (D ⊔ 0) * ρ ^ N * ((N : ℝ) + 1) ^ (mstar - 1) * fac (mstar - 1) := by ring
  refine ⟨D ⊔ 0, le_max_right D 0, hrate', ?_⟩
  intro ε hε
  exact r307_cut (fun k => ∑ i ∈ Finset.range n, ‖f i k‖) ρ hρ hρlt mstar
    (D ⊔ 0) (le_max_right D 0) hrate' ε hε

/-! ## Section C — the teeth (all symbolic, no decide) -/

/-- THE MSTAR = 1 TOOTH: at mstar = 1 the polynomial vanishes and the
absorption constant is K = 1 — the pure geometric cut is the whole story
(the crossover N₁ collapses to ⌈0⌉ = 0, the constant to 1^0). -/
theorem r307_mstar1_tooth (ρ : ℝ) : r307_K ρ 0 = 1 := by
  show ((r307_N1 ρ 0 : ℝ) + 1) ^ 0 = 1
  simp

/-- THE WITNESS CUT: at R302's witness (D = 7, ρ = 1/2, mstar = 3 — the
witness's own (1−ρ)³ convention, its (N+1)² polynomial and its fac 2) the
closed form cuts the true witness book under every tolerance ε —
r306_witness_trunc consumed through r307_cut, ZERO new names. The formula's
constants are all explicit: K(1/2, 2) = (N₁+1)² with N₁ = ⌈3·2·(1/2)/(1/2)⌉
= 6, so K = 49, and the cut is arithmetic on 7·49·2. -/
theorem r307_witness_cut (ε : ℝ) (hε : 0 < ε) :
    |∑' k, ∑ i ∈ Finset.range 2, ‖w302 i k‖
      - ∑ k ∈ Finset.range (Nat.ceil ((Real.log (7 * r307_K (1 / 2) 2 * fac 2)
          - Real.log (ε * (1 - 1 / 2 : ℝ) ^ 3)) / Real.log (1 / r307_tau (1 / 2))) + 1),
          ∑ i ∈ Finset.range 2, ‖w302 i k‖| < ε :=
  r307_cut (fun k => ∑ i ∈ Finset.range 2, ‖w302 i k‖) (1 / 2) (by simp) (by linarith) 3
    7 (by simp) r306_witness_trunc ε hε

/-! ## Notary — standard axioms only, printed for every theorem -/

#print axioms r307_binom_bound
#print axioms r307_crossover
#print axioms r307_chain_step
#print axioms r307_absorb
#print axioms r307_geometric_cut
#print axioms r307_cut
#print axioms r307_fused_cut
#print axioms r307_mstar1_tooth
#print axioms r307_witness_cut

end CutFormula
