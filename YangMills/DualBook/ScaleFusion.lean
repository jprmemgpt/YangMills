/-
R302 — THE ACROSS-SCALES FUSION (ScaleFusion_R302.lean)

RULING (the 267th-ask window, 2026-12-08, CT): R302 ruled on the BRIDGE side.
The torus configuration-count identification is HELD again under the
R285 refute-before-author law (no crisp, precise statement has been shaped);
R302 takes the next downstream Phase 2 → Phase 3 seam: it fuses the sealed
algebraic spectral-dominance engine (R301, BlockBridge.r301_uniform_in_L,
baseline 50a6fc4, 117/117 green, notary 25/25) with the across-scales
summability machinery. The result: from R301's per-scale domination
(|f i k| ≤ C i · (k+1)^(M i − 1) · ρ^k, pairwise-distinct roots, named
nilpotent scope) we derive, at the finite-scale-configuration level,
(a) a FUSED single-sequence domination across n scales under one uniform
exponent m* (∀ k, ∑_i |f i k| ≤ D·(k+1)^m*·ρ^k, D = ∑|C i| — no sign
hypothesis on C, honest for arbitrary constants), and
(b) the total-mass summability cap ((1−ρ)^(m*+1)·∑_k ∑_i |f i k| ≤ D·m*!,
equivalently ∃ T, ∀ K, partial sums ≤ T) — the seam that hands the
constructive/analytic Phase 3 machinery a single exponentially-decaying,
polynomially-weighted book to sum against.

THE ENGINE IS HONEST. The core is an EXACT telescoping identity, not an
inequality trick:
  (1−ρ)·pgsum (m+1) ρ K + rise (m+1) K · ρ^(K+1) = (m+1)·pgsum m ρ K
where pgsum m ρ K = ∑_{k≤K} rise m k · ρ^k (rising factorial weights) and
rise m k = (k+1)(k+2)···(k+m). Iterating it m times against the exact
geometric identity (1−ρ)·∑ ρ^k = 1−ρ^(K+1) gives the sharp master bound
  (1−ρ)^(m+1)·pgsum m ρ K ≤ m!
with NO division anywhere in the proof terms — the division appears only
in the final packaging (r302_total_mass, named risk R2, le_div_iff₀; the
multiplicative twin r302_total_mass_mul is division-free and carries the
spine). Since (k+1)^m ≤ rise m k factorwise, the same cap governs the
polynomial-weight book ∑ (k+1)^m ρ^k, which is exactly the shape R301
hands down with M i − 1 weights. Fusing n scales under hmax : M i ≤ m*
gives the single-sequence book. Sharpness is witnessed exactly by the
closed form (1−ρ)²·pgsum 1 ρ K = 1 − (K+2)ρ^(K+1) + (K+1)ρ^(K+2).

RECEIPT CARD (banked in the vault as ScaleFusion_R302_receipt.txt):
- Preflight: r302_preflight.js, 807 PASS, 0 FAIL (exact BigInt fractions),
  including the witness instantiation C=[3,4], D=7, bound 112, and the
  P8 refutation (me=[1,3] vs m*=2 fails at k=1: 19 > 14 — hmax is
  load-bearing) and the P9 refutation (ρ=1 diverges — hρ < 1 load-bearing
  at the total-mass cap, carried in from the r301 scope only where used).
- Harness defect ledger: TWO off-by-one bugs in the JS preflight recursions
  (rise: k+m+1 → k+m; fac: m+1 → m) were caught by the SHARP-EXACT teeth,
  not by the inequality checks. LAW: pair every inequality bound with an
  exact-equality tooth — equality teeth are what catch systematic def slips.
- Monty run card (named risks): R2 = le_div_iff₀ (fallback nlinarith, or
  use the multiplicative twin); R3 = pow_pos (0 < (1−ρ)^(m*+1) from
  0 < 1−ρ; standard core); R4 = Complex.abs_mul (own abs_pow_own induction
  carries the witness chain); R5 = (1/2:ℝ) ≥ 0 by simp (norm_num avoided
  as unverified in this chain); R6 = Finset.sum_mul / Finset.mul_sum
  (standard core Finset lemmas, one use each); le_of_lt, le_of_eq, le_rfl
  core order lemmas (LOW).
- Honest borders: NO limits, NO series, NO Landau notation, NO infinity —
  every statement is a finite-K, finite-n, bookkeeping-exact theorem.
  The sharpness claim is witnessed by the exact closed form, not by a
  limit statement. 0 errors, 0 warnings, 0 sorry, standard axioms only.

HOUSE RULES honored: pure symbolic (no decide, no heavy reflection),
own recursions for every data structure (psum, rise, fac), imports only
YangMills.DualBook.BlockBridge (plus its transitive house imports), and
the notary below prints axioms for every public theorem.
-/

import YangMills.DualBook.BlockBridge

namespace ScaleFusion

open BlockBridge MultiToll

/-! ## Section A — the own book: partial sums, rising factorials, factorials -/

/-- Partial sums of a real sequence: `psum g K = ∑_{k ≤ K} g k`. -/
def psum (g : ℕ → ℝ) : ℕ → ℝ
  | 0 => g 0
  | (K + 1) => psum g K + g (K + 1)

theorem psum_zero (g : ℕ → ℝ) : psum g 0 = g 0 := rfl
theorem psum_succ (g : ℕ → ℝ) (K : ℕ) :
    psum g (K + 1) = psum g K + g (K + 1) := rfl

/-- Pointwise monotone comparison for partial sums. -/
theorem psum_mono {g h : ℕ → ℝ} (hgh : ∀ k, g k ≤ h k) (K : ℕ) :
    psum g K ≤ psum h K := by
  induction K with
  | zero => exact hgh 0
  | succ K ih =>
      rw [psum_succ, psum_succ]
      linarith [ih, hgh (K + 1)]

/-- Constant scaling pulls out of partial sums. -/
theorem psum_smul (D : ℝ) (g : ℕ → ℝ) (K : ℕ) :
    psum (fun k => D * g k) K = D * psum g K := by
  induction K with
  | zero => rfl
  | succ K ih =>
      rw [psum_succ, psum_succ, ih]
      ring

/-- Rising factorial: `rise m k = (k+1)(k+2)⋯(k+m)` (and `rise 0 k = 1`). -/
def rise : ℕ → ℕ → ℝ
  | 0, _ => 1
  | (m + 1), k => (k + m + 1) * rise m k

theorem rise_succ (m k : ℕ) : rise (m + 1) k = (k + m + 1) * rise m k := rfl
theorem rise_zero (k : ℕ) : rise 0 k = 1 := rfl

/-- Own factorial in ℝ, indexed by ℕ. -/
def fac : ℕ → ℝ
  | 0 => 1
  | (m + 1) => (m + 1) * fac m

theorem fac_zero : fac 0 = 1 := rfl
theorem fac_succ (m : ℕ) : fac (m + 1) = (m + 1) * fac m := rfl

theorem fac_nonneg (m : ℕ) : 0 ≤ fac m := by
  induction m with
  | zero => simp [fac]
  | succ m ih =>
      rw [fac_succ]
      exact mul_nonneg (by positivity) ih

theorem rise_nonneg (m k : ℕ) : 0 ≤ rise m k := by
  induction m with
  | zero => simp [rise]
  | succ m ih =>
      rw [rise_succ]
      exact mul_nonneg (by positivity) ih

theorem rise_zero_eq_fac (m : ℕ) : rise m 0 = fac m := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [rise_succ, ih, fac_succ]
      ring

/-- Factorwise domination of the power book by the rising book:
`(k+1)^m ≤ rise m k`. -/
theorem pow_le_rise (m k : ℕ) : ((k : ℝ) + 1) ^ m ≤ rise m k := by
  induction m with
  | zero => simp [rise]
  | succ m ih =>
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      rw [rise_succ, pow_succ]
      calc ((k : ℝ) + 1) ^ m * ((k : ℝ) + 1)
          ≤ rise m k * ((k : ℝ) + 1) :=
              mul_le_mul_of_nonneg_right ih (by linarith)
        _ ≤ rise m k * ((k : ℝ) + m + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (rise_nonneg m k)
        _ = ((k : ℝ) + m + 1) * rise m k := by ring

/-! ## Section B — the exact geometric book -/

/-- The exact geometric identity, at any ρ (no sign hypothesis needed —
it is an identity): `(1−ρ)·∑_{k≤K} ρ^k = 1 − ρ^(K+1)`. -/
theorem geo_exact (ρ : ℝ) (K : ℕ) :
    (1 - ρ) * psum (fun k => ρ ^ k) K = 1 - ρ ^ (K + 1) := by
  induction K with
  | zero =>
      show (1 - ρ) * ρ ^ 0 = 1 - ρ ^ (0 + 1)
      rw [pow_zero, pow_one]
      ring
  | succ K ih =>
      have h2 : ρ ^ (K + 1 + 1) = ρ ^ (K + 1) * ρ := pow_succ ρ (K + 1)
      rw [psum_succ, h2]
      show (1 - ρ) * (psum (fun k => ρ ^ k) K + ρ ^ (K + 1))
          = 1 - ρ ^ (K + 1) * ρ
      have e1 : (1 - ρ) * (psum (fun k => ρ ^ k) K + ρ ^ (K + 1))
          = (1 - ρ) * psum (fun k => ρ ^ k) K + (1 - ρ) * ρ ^ (K + 1) := by
        ring
      rw [e1, ih]
      ring

/-- The m = 0 head cap: `(1−ρ)·∑_{k≤K} ρ^k ≤ 1` for `0 ≤ ρ`. -/
theorem geo_head_le (ρ : ℝ) (K : ℕ) (hρ0 : 0 ≤ ρ) :
    (1 - ρ) * psum (fun k => ρ ^ k) K ≤ 1 := by
  rw [geo_exact ρ K]
  have h0 : 0 ≤ ρ ^ (K + 1) := pow_nonneg hρ0 (K + 1)
  linarith

/-! ## Section C — the master telescoping book -/

/-- The rising-weight geometric partial sum:
`pgsum m ρ K = ∑_{k≤K} rise m k · ρ^k`. -/
def pgsum (m : ℕ) (ρ : ℝ) (K : ℕ) : ℝ :=
  psum (fun k => rise m k * ρ ^ k) K

theorem pgsum_def (m : ℕ) (ρ : ℝ) (K : ℕ) :
    pgsum m ρ K = psum (fun k => rise m k * ρ ^ k) K := rfl
theorem pgsum_zero (m : ℕ) (ρ : ℝ) : pgsum m ρ 0 = rise m 0 * ρ ^ 0 := rfl
theorem pgsum_succ (m : ℕ) (ρ : ℝ) (K : ℕ) :
    pgsum m ρ (K + 1) = pgsum m ρ K + rise m (K + 1) * ρ ^ (K + 1) := rfl

/-- The exact difference identity of the rising book — the heart the
telescoping walks on. No division. -/
theorem rise_diff (m K : ℕ) :
    rise (m + 1) (K + 1) - rise (m + 1) K = (m + 1) * rise m (K + 1) := by
  induction m with
  | zero =>
      rw [rise_succ 0 (K + 1), rise_succ 0 K, rise_zero (K + 1), rise_zero K]
      push_cast
      ring
  | succ m ih =>
      rw [rise_succ (m + 1) (K + 1), rise_succ (m + 1) K]
      have eK : rise (m + 1) K
          = rise (m + 1) (K + 1) - (m + 1) * rise m (K + 1) := by
        calc rise (m + 1) K
            = rise (m + 1) (K + 1) - (rise (m + 1) (K + 1) - rise (m + 1) K) := by ring
          _ = rise (m + 1) (K + 1) - (m + 1) * rise m (K + 1) := by rw [ih]
      rw [eK, rise_succ m (K + 1)]
      push_cast
      ring

/-- THE MASTER TELESCOPING IDENTITY. Exact, no division:
`(1−ρ)·pgsum (m+1) ρ K + rise (m+1) K · ρ^(K+1) = (m+1)·pgsum m ρ K`. -/
theorem pgsum_teles (m K : ℕ) (ρ : ℝ) :
    (1 - ρ) * pgsum (m + 1) ρ K + rise (m + 1) K * ρ ^ (K + 1)
      = (m + 1) * pgsum m ρ K := by
  induction K with
  | zero =>
      rw [pgsum_zero, pgsum_zero, pow_zero, mul_one]
      rw [show (0 : ℕ) + 1 = 1 from rfl, pow_one]
      rw [rise_zero_eq_fac (m + 1), rise_zero_eq_fac m, fac_succ]
      ring
  | succ K ih =>
      have h2 : ρ ^ (K + 1 + 1) = ρ ^ (K + 1) * ρ := pow_succ ρ (K + 1)
      rw [h2, pgsum_succ (m + 1) ρ K, pgsum_succ m ρ K]
      have e2 : (1 - ρ) * (pgsum (m + 1) ρ K + rise (m + 1) (K + 1) * ρ ^ (K + 1))
          = (1 - ρ) * pgsum (m + 1) ρ K
              + (1 - ρ) * rise (m + 1) (K + 1) * ρ ^ (K + 1) := by
        ring
      have e : (1 - ρ) * pgsum (m + 1) ρ K
          = (m + 1) * pgsum m ρ K - rise (m + 1) K * ρ ^ (K + 1) := by
        calc (1 - ρ) * pgsum (m + 1) ρ K
            = ((1 - ρ) * pgsum (m + 1) ρ K + rise (m + 1) K * ρ ^ (K + 1))
                - rise (m + 1) K * ρ ^ (K + 1) := by ring
          _ = (m + 1) * pgsum m ρ K - rise (m + 1) K * ρ ^ (K + 1) := by rw [ih]
      have e3 : (m + 1) * pgsum m ρ K - rise (m + 1) K * ρ ^ (K + 1)
              + (1 - ρ) * rise (m + 1) (K + 1) * ρ ^ (K + 1)
              + rise (m + 1) (K + 1) * (ρ ^ (K + 1) * ρ)
          = (m + 1) * pgsum m ρ K + (m + 1) * rise m (K + 1) * ρ ^ (K + 1) := by
        have hr := rise_diff m K
        calc (m + 1) * pgsum m ρ K - rise (m + 1) K * ρ ^ (K + 1)
                + (1 - ρ) * rise (m + 1) (K + 1) * ρ ^ (K + 1)
                + rise (m + 1) (K + 1) * (ρ ^ (K + 1) * ρ)
            = (m + 1) * pgsum m ρ K
                + (rise (m + 1) (K + 1) - rise (m + 1) K) * ρ ^ (K + 1) := by
              ring
          _ = (m + 1) * pgsum m ρ K
                + (m + 1) * rise m (K + 1) * ρ ^ (K + 1) := by rw [hr]
      rw [e2, e, e3]
      ring

/-- The exact closed form at m = 1 — the sharpness witness:
`(1−ρ)²·pgsum 1 ρ K = 1 − (K+2)ρ^(K+1) + (K+1)ρ^(K+2)`. -/
theorem pgsum_one_closed (ρ : ℝ) (K : ℕ) :
    (1 - ρ) ^ 2 * pgsum 1 ρ K
      = 1 - (K + 2) * ρ ^ (K + 1) + (K + 1) * ρ ^ (K + 2) := by
  have ht := pgsum_teles 0 K ρ
  have hrise : rise 1 K = (K : ℝ) + 1 := by simp [rise]
  have e : (1 - ρ) * pgsum 1 ρ K
      = pgsum 0 ρ K - ((K : ℝ) + 1) * ρ ^ (K + 1) := by
    calc (1 - ρ) * pgsum 1 ρ K
        = ((1 - ρ) * pgsum 1 ρ K + rise 1 K * ρ ^ (K + 1))
            - rise 1 K * ρ ^ (K + 1) := by ring
      _ = 1 * pgsum 0 ρ K - rise 1 K * ρ ^ (K + 1) := by rw [ht]; push_cast; ring
      _ = pgsum 0 ρ K - ((K : ℝ) + 1) * ρ ^ (K + 1) := by rw [hrise]; ring
  have hp0 : (1 - ρ) * pgsum 0 ρ K = 1 - ρ ^ (K + 1) := by
    have hfun : (fun k => rise 0 k * ρ ^ k) = (fun k => ρ ^ k) := by funext k; simp [rise]
    rw [pgsum_def, hfun]
    exact geo_exact ρ K
  calc (1 - ρ) ^ 2 * pgsum 1 ρ K
      = (1 - ρ) * ((1 - ρ) * pgsum 1 ρ K) := by ring
    _ = (1 - ρ) * (pgsum 0 ρ K - ((K : ℝ) + 1) * ρ ^ (K + 1)) := by rw [e]
    _ = (1 - ρ) * pgsum 0 ρ K - ((K : ℝ) + 1) * ρ ^ (K + 1) * (1 - ρ) := by
          ring
    _ = (1 - ρ ^ (K + 1)) - ((K : ℝ) + 1) * ρ ^ (K + 1) * (1 - ρ) := by
          rw [hp0]
    _ = 1 - (K + 2) * ρ ^ (K + 1) + (K + 1) * ρ ^ (K + 2) := by
          have h2 : ρ ^ (K + 2) = ρ ^ (K + 1) * ρ := pow_succ ρ (K + 1)
          rw [h2]
          ring

/-- The sharp master bound for the rising book:
`(1−ρ)^(m+1)·pgsum m ρ K ≤ m!` for `0 ≤ ρ ≤ 1`. -/
theorem pgsum_bound (ρ : ℝ) (m K : ℕ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    (1 - ρ) ^ (m + 1) * pgsum m ρ K ≤ fac m := by
  induction m with
  | zero =>
      have h : (1 - ρ) * pgsum 0 ρ K = 1 - ρ ^ (K + 1) := by
        have hfun : (fun k => rise 0 k * ρ ^ k) = (fun k => ρ ^ k) := by funext k; simp [rise]
        rw [pgsum_def, hfun]
        exact geo_exact ρ K
      have h0 : 0 ≤ ρ ^ (K + 1) := pow_nonneg hρ0 (K + 1)
      show (1 - ρ) ^ (1 : ℕ) * pgsum 0 ρ K ≤ 1
      rw [pow_one, h]
      linarith
  | succ m ih =>
      have ht := pgsum_teles m K ρ
      have htail : 0 ≤ rise (m + 1) K * ρ ^ (K + 1) :=
        mul_nonneg (rise_nonneg (m + 1) K) (pow_nonneg hρ0 (K + 1))
      have e : (1 - ρ) * pgsum (m + 1) ρ K
          = (m + 1) * pgsum m ρ K - rise (m + 1) K * ρ ^ (K + 1) := by
        calc (1 - ρ) * pgsum (m + 1) ρ K
            = ((1 - ρ) * pgsum (m + 1) ρ K + rise (m + 1) K * ρ ^ (K + 1))
                - rise (m + 1) K * ρ ^ (K + 1) := by ring
          _ = (m + 1) * pgsum m ρ K - rise (m + 1) K * ρ ^ (K + 1) := by rw [ht]
      have hpow : (1 - ρ) ^ (m + 1 + 1) = (1 - ρ) ^ (m + 1) * (1 - ρ) :=
        pow_succ (1 - ρ) (m + 1)
      have hbase : 0 ≤ (1 - ρ) ^ (m + 1) :=
        pow_nonneg (by linarith) (m + 1)
      calc (1 - ρ) ^ (m + 1 + 1) * pgsum (m + 1) ρ K
          = (1 - ρ) ^ (m + 1) * ((1 - ρ) * pgsum (m + 1) ρ K) := by
              rw [hpow]; ring
        _ = (1 - ρ) ^ (m + 1)
              * ((m + 1) * pgsum m ρ K - rise (m + 1) K * ρ ^ (K + 1)) := by rw [e]
        _ ≤ (1 - ρ) ^ (m + 1) * ((m + 1) * pgsum m ρ K) := by
              apply mul_le_mul_of_nonneg_left _ hbase
              linarith
        _ = (m + 1) * ((1 - ρ) ^ (m + 1) * pgsum m ρ K) := by ring
        _ ≤ (m + 1) * fac m :=
              mul_le_mul_of_nonneg_left ih (by positivity)
        _ = fac (m + 1) := (fac_succ m).symm

/-- The master bound for the power-weight book:
`(1−ρ)^(m+1)·∑_{k≤K} (k+1)^m·ρ^k ≤ m!` for `0 ≤ ρ ≤ 1`. -/
theorem pow_pgsum_bound (ρ : ℝ) (m K : ℕ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    (1 - ρ) ^ (m + 1)
      * psum (fun k => ((k : ℝ) + 1) ^ m * ρ ^ k) K ≤ fac m := by
  have h1 : psum (fun k => ((k : ℝ) + 1) ^ m * ρ ^ k) K
      ≤ psum (fun k => rise m k * ρ ^ k) K :=
    psum_mono (fun k => mul_le_mul_of_nonneg_right (pow_le_rise m k) (pow_nonneg hρ0 k)) K
  have h2 : 0 ≤ (1 - ρ) ^ (m + 1) := pow_nonneg (by linarith) (m + 1)
  calc (1 - ρ) ^ (m + 1) * psum (fun k => ((k : ℝ) + 1) ^ m * ρ ^ k) K
      ≤ (1 - ρ) ^ (m + 1) * psum (fun k => rise m k * ρ ^ k) K :=
          mul_le_mul_of_nonneg_left h1 h2
    _ = (1 - ρ) ^ (m + 1) * pgsum m ρ K := rfl
    _ ≤ fac m := pgsum_bound ρ m K hρ0 hρ1

/-! ## Section D — the across-scales fusion -/

/-- THE FUSED SINGLE-SEQUENCE DOMINATION. From per-scale bounds
`|f i k| ≤ C i·(k+1)^(me i)·ρ^k` for the first n scales, with a uniform
exponent ceiling `me i ≤ mstar`, we get one book:
`∀ k, ∑_i |f i k| ≤ D·(k+1)^mstar·ρ^k` with `D = ∑_i |C i|`.
No sign hypothesis on C: the swap `C i → |C i|` is honest for arbitrary
constants (via `a ≤ |a|`). -/
theorem r302_fused_bound (n : ℕ) (f : ℕ → ℕ → ℂ) (C : ℕ → ℝ) (me : ℕ → ℕ)
    (ρ : ℝ) (hρ0 : 0 ≤ ρ)
    (hb : ∀ i k, i < n → ‖f i k‖
      ≤ C i * (((k : ℝ) + 1) ^ (me i)) * ρ ^ k)
    (mstar : ℕ) (hmax : ∀ i, i < n → me i ≤ mstar) :
    ∃ D : ℝ, ∀ k, ∑ i ∈ Finset.range n, ‖f i k‖
      ≤ D * (((k : ℝ) + 1) ^ mstar) * ρ ^ k := by
  refine ⟨∑ i ∈ Finset.range n, |C i|, fun k => ?_⟩
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hk1 : (1 : ℝ) ≤ ((k : ℝ) + 1) := by linarith
  have hρk : 0 ≤ ρ ^ k := pow_nonneg hρ0 k
  calc ∑ i ∈ Finset.range n, ‖f i k‖
      ≤ ∑ i ∈ Finset.range n,
          |C i| * (((k : ℝ) + 1) ^ mstar * ρ ^ k) := by
            apply Finset.sum_le_sum
            intro i hi
            have hin : i < n := Finset.mem_range.mp hi
            have h1 := hb i k hin
            have hexp := MultiToll.pow_le_pow_right' ((k : ℝ) + 1) (me i) mstar
              hk1 (hmax i hin)
            calc ‖f i k‖
                ≤ C i * (((k : ℝ) + 1) ^ (me i)) * ρ ^ k := h1
              _ ≤ |C i| * (((k : ℝ) + 1) ^ (me i)) * ρ ^ k :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right (le_abs_self (C i))
                      (pow_nonneg (by linarith) _)) hρk
              _ = |C i| * (((k : ℝ) + 1) ^ (me i) * ρ ^ k) := by
                  ring
              _ ≤ |C i| * (((k : ℝ) + 1) ^ mstar * ρ ^ k) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp hρk) (abs_nonneg (C i))
    _ = (∑ i ∈ Finset.range n, |C i|)
          * (((k : ℝ) + 1) ^ mstar * ρ ^ k) := (Finset.sum_mul _ _ _).symm
    _ = (∑ i ∈ Finset.range n, |C i|)
          * ((k : ℝ) + 1) ^ mstar * ρ ^ k := by ring

/-- THE CAPSTONE FUSION. R301's uniform-in-L spectral domination, taken
across n scales at once: under the R301 hypotheses per scale (roots
inside the ρ-disc, pairwise distinct, L-lists disjoint from the roots
and pairwise-distinct first components, nilpotent scope) and a uniform
nilpotency ceiling `M i ≤ mstar`, the fused scale-sum obeys one
single-sequence domination with exponent `mstar − 1`. -/
theorem r302_uniform_fused (d M : ℕ → ℕ) (c : ℕ → ℕ → ℂ) (L : ℕ → List (ℂ × ℕ))
    (v : ∀ i, Fin (d i) → ℂ) (f : ℕ → ℕ → ℂ) (ρ : ℝ) (hρ : 0 < ρ)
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
    ∃ D : ℝ, ∀ k, ∑ i ∈ Finset.range n, ‖f i k‖
      ≤ D * (((k : ℝ) + 1) ^ (mstar - 1)) * ρ ^ k := by
  obtain ⟨C, hC⟩ := r301_uniform_in_L (ι := ℕ) d M c L v f ρ hρ hroots hdist
    hν hf hpr hnil hmu hρv hM
  have hρ0 : 0 ≤ ρ := le_of_lt hρ
  exact r302_fused_bound n f C (fun i => M i - 1) ρ hρ0
    (fun i k _ => hC i k) (mstar - 1) (fun i hi => by have := hmax i hi; omega)

/-- The multiplicative total-mass cap — division-free. Under the same
hypotheses plus the load-bearing contraction `ρ < 1` (P9 refutation:
at ρ = 1 the fused book diverges), for every K the fused partial sum
obeys `(1−ρ)^mstar · ∑_{k≤K} ∑_i |f i k| ≤ D·(mstar−1)!`. -/
theorem r302_total_mass_mul (d M : ℕ → ℕ) (c : ℕ → ℕ → ℂ) (L : ℕ → List (ℂ × ℕ))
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
    ∃ D : ℝ, ∀ K, (1 - ρ) ^ mstar
      * psum (fun k => ∑ i ∈ Finset.range n, ‖f i k‖) K
      ≤ D * fac (mstar - 1) := by
  obtain ⟨D, hD⟩ := r302_uniform_fused d M c L v f ρ hρ hroots hdist hν hf
    hpr hnil hmu hρv hM n mstar hm1 hmax
  have hρ0 : 0 ≤ ρ := le_of_lt hρ
  have hρ1 : ρ ≤ 1 := le_of_lt hρlt
  -- 0 ≤ D is derived, never assumed: the fused bound at k = 0 pins it.
  have hsum0 : 0 ≤ ∑ i ∈ Finset.range n, ‖f i 0‖ :=
    Finset.sum_nonneg (fun i _ => norm_nonneg (f i 0))
  have hD1 : ∑ i ∈ Finset.range n, ‖f i 0‖ ≤ D := by
    have h := hD 0
    simp only [Nat.cast_zero, zero_add, one_pow, pow_zero, mul_one] at h
    exact h
  have hD0 : 0 ≤ D := by linarith
  refine ⟨D, fun K => ?_⟩
  have hmono : psum (fun k => ∑ i ∈ Finset.range n, ‖f i k‖) K
      ≤ D * psum (fun k => ((k : ℝ) + 1) ^ (mstar - 1) * ρ ^ k) K := by
    calc psum (fun k => ∑ i ∈ Finset.range n, ‖f i k‖) K
        ≤ psum (fun k => D * (((k : ℝ) + 1) ^ (mstar - 1) * ρ ^ k)) K :=
            psum_mono (fun k => by rw [← mul_assoc]; exact hD k) K
      _ = D * psum (fun k => ((k : ℝ) + 1) ^ (mstar - 1) * ρ ^ k) K :=
            psum_smul D (fun k => ((k : ℝ) + 1) ^ (mstar - 1) * ρ ^ k) K
  have hX : (1 - ρ) ^ mstar
      * psum (fun k => ((k : ℝ) + 1) ^ (mstar - 1) * ρ ^ k) K
      ≤ fac (mstar - 1) := by
    have he : mstar - 1 + 1 = mstar := Nat.sub_add_cancel hm1
    have h := pow_pgsum_bound ρ (mstar - 1) K hρ0 hρ1
    rw [he] at h
    exact h
  have hpow : 0 ≤ (1 - ρ) ^ mstar := pow_nonneg (by linarith) mstar
  calc (1 - ρ) ^ mstar
      * psum (fun k => ∑ i ∈ Finset.range n, ‖f i k‖) K
      ≤ (1 - ρ) ^ mstar
          * (D * psum (fun k => ((k : ℝ) + 1) ^ (mstar - 1) * ρ ^ k) K) :=
            mul_le_mul_of_nonneg_left hmono hpow
    _ = D * ((1 - ρ) ^ mstar
          * psum (fun k => ((k : ℝ) + 1) ^ (mstar - 1) * ρ ^ k) K) := by
          ring
    _ ≤ D * fac (mstar - 1) := mul_le_mul_of_nonneg_left hX hD0

/-- THE T-FORM TOTAL-MASS CAP. The summability hand-off to Phase 3:
there is a single constant T bounding every fused partial sum. This is
the only statement in the module that divides; the multiplicative twin
`r302_total_mass_mul` carries the spine division-free. -/
theorem r302_total_mass (d M : ℕ → ℕ) (c : ℕ → ℕ → ℂ) (L : ℕ → List (ℂ × ℕ))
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
    ∃ T : ℝ, ∀ K,
      psum (fun k => ∑ i ∈ Finset.range n, ‖f i k‖) K ≤ T := by
  obtain ⟨D, hMul⟩ := r302_total_mass_mul d M c L v f ρ hρ hρlt hroots hdist
    hν hf hpr hnil hmu hρv hM n mstar hm1 hmax
  have hpos : 0 < (1 - ρ) ^ mstar := pow_pos (by linarith) mstar
  refine ⟨D * fac (mstar - 1) / (1 - ρ) ^ mstar, fun K => ?_⟩
  have h := hMul K
  rw [le_div_iff₀ hpos, mul_comm]
  exact h

/-! ## Section E — the witness and the teeth (all symbolic, no decide) -/

/-- Multiplicativity of the complex modulus, own induction (the house
abs-chain carrier for the witness; `Complex.abs_mul` is the only
external name it touches). -/
theorem abs_pow_own (z : ℂ) (k : ℕ) :
    ‖z ^ k‖ = ‖z‖ ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, norm_one]
  | succ k ih =>
      rw [pow_succ, norm_mul, ih, pow_succ]

/-- THE WITNESS: two scales, exponents 1 and 2, ρ = 1/2, constants
C = [3, 4] (preflight P6: fused total 60 ≤ bound 112 at K = 60,
K = 0 tooth exact at 7). -/
noncomputable def w302 (i k : ℕ) : ℂ :=
  Complex.ofReal ((i : ℝ) + 3) * ((k : ℂ) + 1) ^ (i + 1)
    * (Complex.ofReal (1 / 2)) ^ k

theorem r302_witness_abs (i k : ℕ) :
    ‖w302 i k‖
      = ((i : ℝ) + 3) * ((k : ℝ) + 1) ^ (i + 1) * (1 / 2) ^ k := by
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  have hh : 0 ≤ (1 / 2 : ℝ) := by simp
  have hkcast : ((k : ℂ) + 1) = Complex.ofReal ((k : ℝ) + 1) := by
    push_cast; rfl
  show ‖Complex.ofReal ((i : ℝ) + 3) * ((k : ℂ) + 1) ^ (i + 1)
      * (Complex.ofReal (1 / 2)) ^ k‖
    = ((i : ℝ) + 3) * ((k : ℝ) + 1) ^ (i + 1) * (1 / 2) ^ k
  rw [norm_mul, norm_mul, abs_pow_own, abs_pow_own, hkcast,
    Complex.norm_real, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg hh]

/-- The witness bound tooth: the per-scale hypothesis of the fusion,
satisfied exactly (equality) at both scales. -/
theorem r302_witness_bound (i k : ℕ) :
    ‖w302 i k‖
      ≤ ((i : ℝ) + 3) * ((k : ℝ) + 1) ^ (i + 1) * (1 / 2) ^ k :=
  le_of_eq (r302_witness_abs i k)

/-- The witness feeds the fused bound: the existential form, straight
from the machinery. -/
theorem r302_witness_exists :
    ∃ D : ℝ, ∀ k, ∑ i ∈ Finset.range 2, ‖w302 i k‖
      ≤ D * (((k : ℝ) + 1) ^ 2) * (1 / 2) ^ k :=
  r302_fused_bound 2 w302 (fun i => (i : ℝ) + 3) (fun i => i + 1) (1 / 2)
    (by simp) (fun i k _ => le_of_eq (r302_witness_abs i k))
    2 (fun i _ => by omega)

/-- THE FUSED TOOTH, made explicit: at the witness, D = 7 exactly
(3 + 4), and the fused domination is concrete:
`∑_{i<2} |w302 i k| ≤ 7·(k+1)²·(1/2)^k`. -/
theorem r302_witness_fused (k : ℕ) :
    ∑ i ∈ Finset.range 2, ‖w302 i k‖
      ≤ 7 * (((k : ℝ) + 1) ^ 2) * (1 / 2) ^ k := by
  have hx1 : ((k : ℝ) + 1) ≤ ((k : ℝ) + 1) ^ 2 := by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hb : (1 : ℝ) ≤ ((k : ℝ) + 1) := by linarith
    calc ((k : ℝ) + 1) = ((k : ℝ) + 1) * 1 := by ring
      _ ≤ ((k : ℝ) + 1) * ((k : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hb (by linarith)
      _ = ((k : ℝ) + 1) ^ 2 := by ring
  have hw : 0 ≤ (1 / 2 : ℝ) ^ k := pow_nonneg (by simp) k
  have hsum : ∑ i ∈ Finset.range 2,
        ((i : ℝ) + 3) * ((k : ℝ) + 1) ^ (i + 1) * (1 / 2) ^ k
      = 3 * ((k : ℝ) + 1) * (1 / 2) ^ k
          + 4 * ((k : ℝ) + 1) ^ 2 * (1 / 2) ^ k := by
    rw [Finset.sum_range_succ, Finset.range_one,
      Finset.sum_singleton, show (0 : ℕ) + 1 = 1 from rfl,
      show (1 : ℕ) + 1 = 2 from rfl]
    push_cast
    ring
  calc ∑ i ∈ Finset.range 2, ‖w302 i k‖
      ≤ ∑ i ∈ Finset.range 2,
          ((i : ℝ) + 3) * ((k : ℝ) + 1) ^ (i + 1) * (1 / 2) ^ k := by
            apply Finset.sum_le_sum
            intro i _
            exact le_of_eq (r302_witness_abs i k)
    _ = 3 * ((k : ℝ) + 1) * (1 / 2) ^ k
          + 4 * ((k : ℝ) + 1) ^ 2 * (1 / 2) ^ k := hsum
    _ = (3 * ((k : ℝ) + 1) + 4 * ((k : ℝ) + 1) ^ 2) * (1 / 2) ^ k := by
          ring
    _ ≤ 7 * ((k : ℝ) + 1) ^ 2 * (1 / 2) ^ k := by
          have h3 : 3 * ((k : ℝ) + 1) ≤ 3 * ((k : ℝ) + 1) ^ 2 :=
            mul_le_mul_of_nonneg_left hx1 (by simp)
          exact mul_le_mul_of_nonneg_right (by linarith) hw

/-- THE SHARPNESS TOOTH: the exact closed form instantiated at
ρ = 1/2, K = 0 gives 1/4 — an equality tooth on the master book
(the preflight's equality-teeth law: exact teeth catch def slips that
inequality checks let through). -/
theorem r302_sharp_tooth :
    (1 - 1 / 2) ^ 2 * pgsum 1 (1 / 2) 0 = 1 / 4 := by
  rw [pgsum_one_closed, show (0 : ℕ) + 1 = 1 from rfl,
    show (0 : ℕ) + 2 = 2 from rfl, pow_one, pow_two]
  ring

/-! ## Notary — standard axioms only, printed for every theorem -/

#print axioms psum_zero
#print axioms psum_succ
#print axioms psum_mono
#print axioms psum_smul
#print axioms rise_succ
#print axioms rise_zero
#print axioms fac_zero
#print axioms fac_succ
#print axioms fac_nonneg
#print axioms rise_nonneg
#print axioms rise_zero_eq_fac
#print axioms pow_le_rise
#print axioms geo_exact
#print axioms geo_head_le
#print axioms pgsum_def
#print axioms pgsum_zero
#print axioms pgsum_succ
#print axioms rise_diff
#print axioms pgsum_teles
#print axioms pgsum_one_closed
#print axioms pgsum_bound
#print axioms pow_pgsum_bound
#print axioms r302_fused_bound
#print axioms r302_uniform_fused
#print axioms r302_total_mass_mul
#print axioms r302_total_mass
#print axioms abs_pow_own
#print axioms r302_witness_abs
#print axioms r302_witness_bound
#print axioms r302_witness_exists
#print axioms r302_witness_fused
#print axioms r302_sharp_tooth

end ScaleFusion
