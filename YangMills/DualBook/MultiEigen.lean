/-
R317 - MultiEigen: THE MULTI-EIGENVALUE LIFT (the single-Jordan-block
letter lifted to a FINITE-RANK MULTI-EIGENVALUE transfer family).

The border this window discharges (the C101 handoff receipt, Gemini's green
handoff at 229c416 naming the door): R315 lifted the single Jordan-block-2
letter to ONE multi-block family - but the whole flowed continuum engine,
from R313 to R315, still carries ONE spectral value per family. The named
next door was lifting from the single-eigenvalue letter to a FINITE-RANK
MULTI-EIGENVALUE transfer family: a finite sum of Jordan-block letters

  Tsum N s a z i k = Sum_{alpha < N} L_{s alpha} (a alpha i) (z alpha) k,

each block with its OWN order s alpha, its OWN amplitude chain a alpha i,
and its OWN spectral value z alpha - the distinct flowing eigenvalues
z_{m,alpha} -> z_{lim,alpha} of a finite-rank spectral decomposition, all
under the ONE shared gap rho < 1. This window takes that door in its most
irreducible form.

THE FAMILY. A multi-eigenvalue letter of rank N carries N blocks; block
alpha contributes the R315 letter L_{s alpha}(a alpha i, z alpha, k) =
z alpha^k * Shadow_{s alpha}(a alpha i, k). The family letter is the
peeled top-first sum (r317_Tsum, the house's own recursive style, ZERO
Finset), and the eigenvalue-weighted sum r317_wsum carries the weights
the multi-eigenvalue structure demands (the weights are the eigenvalues
themselves).

THE STRUCTURAL THEOREM (r317_step, the constructive content - this is not
an arbitrary sum, it IS a block-diagonal transfer iterate): the family
refreshes through the EIGENVALUE-WEIGHTED decomposition

  Tsum(k+1) = Wsum(z, s, a)(k) + Wsum(z, s - 1, shift a)(k),

every block stepping through its own Jordan chain (r315_step per block),
the distinct eigenvalues entering as the weights - the one place the
multi-eigenvalue structure is VISIBLE in the recursion, and the theorem
that says so is per-block honest: order-0 blocks are proven to contribute
zero on both sides (r317_L_zero), so no nondegeneracy hypothesis is
needed for the step.

THE SHARED DEGREE (r317_smax, r317_env). Each block carries its own
polynomial degree s alpha; the family shares ONE degree smax = max of the
orders (first-principles pow monotonicity r317_pow_le_pow lifts every
block's envelope to the shared degree), and ONE envelope constant
C i = Sum_alpha csum_{s alpha}(A alpha i) (r317_C). If every spectral
value sits under the shared gap (|z kappa alpha| <= rho) and every
amplitude chain under kappa-free bounds (|a kappa alpha i r| <= A alpha i r),
then EVERY spacing shares ONE envelope:

  |Tsum N s (a kappa) (z kappa) i k| <= C i * ((k+1)^smax) * rho^k.

DISTINCTNESS OF THE EIGENVALUES IS NOT LOAD-BEARING (the C101 receipt's
own ruling, honored here): the envelope and arrival machinery treats the
blocks generically - the budget prices atoms, not eigenvalue coincidences
- and no window is burned proving the z alpha distinct. The theorem is
honest for coincident eigenvalues too (the family degenerates cleanly).

THE FAMILY ARRIVAL (r317_arrival): amplitude chains converging channel by
channel per block AND every eigenvalue flowing to its own limit
(z_{m,alpha} -> z_{lim,alpha}, R314's flowed parameter carried forward per
block), lift to family arrival through the per-block budget: each block's
arrival (r315_arrival at its own order and its own flow) lands its
difference under delta/((N+1)), and the (N+1)-shrink closes the family:

  Sum_alpha (block difference) <= N * delta/(N+1) < delta,

the (N+1) slack the whole point (N atoms, N+1 shares), the common witness
unified across the blocks by the house's own r315_maxM_ex - first
principles, no Choice beyond what the per-block convergences already
carry. The k = 0 honesty is inherited per block (r315_arrival's own
flow-blind zero case).

THE BRIDGE BACK (r317_one_eq): the rank-1 family IS the R315 letter,
byte for byte - Tsum 1 s a z i k = L_{s 0}(a 0 i, z 0, k). Nothing new is
smuggled past the sealed engine: the single-block family is the old
stone, the multi-block family is one peel away, and the multi-EIGENVALUE
family is the sum the letter always wanted to be. R315 EMBEDS in R317 the
way R313 embedded in R315.

THE PAYOFF (r317_uv_onecut, r317_continuum): a ladder of multi-eigenvalue
families over the spacing axis - every eigenvalue flowing to its own
limit, every amplitude chain converging channel by channel, all under
the shared gap rho < 1 - lands within epsilon of the continuum
infinite-volume sum, uniformly in the depth, feeding r312_continuum
verbatim (envelope slot r317_env, arrival slot r317_arrival, the
me = smax package with mstar = smax). r317_uv_onecut feeds r312_uv_uniform
the same way: ONE kappa-free cut J for every spacing at once. The torus
configuration-count identification stays HELD under R285 (untouched, as
every window since R285 has held it).

House rules held, as every window:
1. Exact drop-in for YangMills/DualBook/MultiEigen.lean (this file),
   wired by `import YangMills.DualBook.MultiEigen` in FullComposite (the
   132nd module), built on `import YangMills.DualBook.MultiBlock` only.
2. Pure symbolic: zero decide, zero sorry, zero heavy sweeps.
3. The norm vocabulary throughout (|-|, norm_add_le, norm_mul_le,
   norm_nonneg, norm_zero) - the envelope and arrival terms are defeq to
   the engine's Complex.abs, so the r312 call sites unify without
   mechanical rewrites (the R313 receipt's one bridge, Monty-verified at
   131/131).
4. R285 torus configuration-count identification HELD (untouched).
5. The preflight ran first (execute-before-author): r317_preflight.cjs -
   the family recursion against the direct sum, the step identity with
   the zero-order block, the shared-degree envelope (and its degree
   tooth: the bound DIES at degree smax - 2), the rank-1 bridge, the
   (N+1)-shrink budget (and its margin tooth at N ~ 2^40: the uniform
   margin dies, delta/(N+1) < delta * 2^-40), and the family arrival
   ladder.
6. The 22nd fenced window: compile owed to Monty (python3 build_fast.py),
   NOTHING to GitHub before Papa's verification - his order, standing.
-/
import YangMills.DualBook.MultiBlock

namespace MultiEigen

open ScaleFusion TailDecay TsumBound HeadTail TruncError CutFormula CauchyLimit GeneralVolume UVUniform EnvelopeFamily SpectralFlow MultiBlock

/-! ## Section A - the multi-eigenvalue family (defs, all recursive, zero Finset) -/

/-- THE FAMILY LETTER: the finite-rank multi-eigenvalue transfer sum,
Sum_{alpha < N} L_{s alpha} (a alpha i) (z alpha) k, peeled top-first -
each block its own order, its own amplitude chain, its own eigenvalue. -/

def r317_Tsum : ℕ → (ℕ → ℕ) → (ℕ → ℕ → ℕ → ℂ) → (ℕ → ℂ) → ℕ → ℕ → ℂ
  | 0, _, _, _, _, _ => 0
  | N + 1, s, a, z, i, k => r315_L (s N) (a N i) (z N) k + r317_Tsum N s a z i k

theorem r317_Tsum_zero (s : ℕ → ℕ) (a : ℕ → ℕ → ℕ → ℂ) (z : ℕ → ℂ) (i k : ℕ) :
    r317_Tsum 0 s a z i k = 0 := rfl

theorem r317_Tsum_succ (N : ℕ) (s : ℕ → ℕ) (a : ℕ → ℕ → ℕ → ℂ) (z : ℕ → ℂ) (i k : ℕ) :
    r317_Tsum (N + 1) s a z i k
      = r315_L (s N) (a N i) (z N) k + r317_Tsum N s a z i k := rfl

/-- THE EIGENVALUE-WEIGHTED FAMILY SUM: Wsum w s a z i k =
Sum_{alpha < N} w alpha * L_{s alpha} (a alpha i) (z alpha) k - the
weights are the eigenvalues themselves, the multi-eigenvalue structure's
own vocabulary. -/

def r317_wsum : ℕ → (ℕ → ℂ) → (ℕ → ℕ) → (ℕ → ℕ → ℕ → ℂ) → (ℕ → ℂ) → ℕ → ℕ → ℂ
  | 0, _, _, _, _, _, _ => 0
  | N + 1, w, s, a, z, i, k =>
      w N * r315_L (s N) (a N i) (z N) k + r317_wsum N w s a z i k

theorem r317_wsum_zero (w : ℕ → ℂ) (s : ℕ → ℕ) (a : ℕ → ℕ → ℕ → ℂ) (z : ℕ → ℂ) (i k : ℕ) :
    r317_wsum 0 w s a z i k = 0 := rfl

theorem r317_wsum_succ (N : ℕ) (w : ℕ → ℂ) (s : ℕ → ℕ) (a : ℕ → ℕ → ℕ → ℂ) (z : ℕ → ℂ)
    (i k : ℕ) :
    r317_wsum (N + 1) w s a z i k
      = w N * r315_L (s N) (a N i) (z N) k + r317_wsum N w s a z i k := rfl

/-- THE SHARED DEGREE: smax = max of the block orders, peeled top-first -
every block's envelope lifts to the family's one degree. -/

def r317_smax : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | N + 1, s => Nat.max (s N) (r317_smax N s)

theorem r317_smax_zero (s : ℕ → ℕ) : r317_smax 0 s = 0 := rfl

theorem r317_smax_succ (N : ℕ) (s : ℕ → ℕ) :
    r317_smax (N + 1) s = Nat.max (s N) (r317_smax N s) := rfl

/-- THE FAMILY ENVELOPE CONSTANT: C i = Sum_alpha csum_{s alpha} (A alpha i),
the per-block amplitude sums pooled, peeled top-first. -/

def r317_C : ℕ → (ℕ → ℕ) → (ℕ → ℕ → ℕ → ℝ) → ℕ → ℝ
  | 0, _, _, _ => 0
  | N + 1, s, A, i => r315_csum (s N) (A N i) + r317_C N s A i

theorem r317_C_zero (s : ℕ → ℕ) (A : ℕ → ℕ → ℕ → ℝ) (i : ℕ) : r317_C 0 s A i = 0 := rfl

theorem r317_C_succ (N : ℕ) (s : ℕ → ℕ) (A : ℕ → ℕ → ℕ → ℝ) (i : ℕ) :
    r317_C (N + 1) s A i = r315_csum (s N) (A N i) + r317_C N s A i := rfl

/-! ## Section B - the binomial zero and the shared-degree monotonicity -/

/-- The order-0 letter is zero - the degenerate block contributes nothing
to the family, on every depth, at every eigenvalue. -/

theorem r317_L_zero (a : ℕ → ℂ) (z : ℂ) (k : ℕ) : r315_L 0 a z k = 0 := by
  rw [r315_L_eq, r315_shadow_zero, mul_zero]

/-- THE POW MONOTONICITY (first principles): x >= 1 lifts every power -
the shared degree is fed by this alone, no Mathlib cascade. -/

theorem r317_pow_le_pow (x : ℝ) (hx : 1 ≤ x) (n : ℕ) :
    ∀ m : ℕ, n ≤ m → x ^ n ≤ x ^ m := by
  intro m
  induction m with
  | zero =>
      intro h
      have hn : n = 0 := by omega
      rw [hn]
  | succ m ih =>
      intro h
      have hxnn : (0:ℝ) ≤ x := by linarith
      have hsucc : x ^ m ≤ x ^ (m + 1) := by
        have hw := mul_le_mul_of_nonneg_left hx (pow_nonneg hxnn m)
        rw [mul_one] at hw
        rw [pow_succ]
        exact hw
      rcases Nat.lt_or_ge n (m + 1) with hlt | hge
      · have hle : n ≤ m := by omega
        exact le_trans (ih hle) hsucc
      · have heq : n = m + 1 := by omega
        rw [heq]

/-- The family envelope constant is nonneg under nonneg amplitudes. -/

theorem r317_C_nonneg (N : ℕ) (s : ℕ → ℕ) (A : ℕ → ℕ → ℕ → ℝ) (i : ℕ)
    (hAnn : ∀ α i r, 0 ≤ A α i r) : 0 ≤ r317_C N s A i := by
  induction N with
  | zero => rw [r317_C_zero]
  | succ N ih =>
      rw [r317_C_succ]
      exact add_nonneg (r315_csum_nonneg (s N) (A N i) (hAnn N i)) ih

/-! ## Section C - the structural theorem (the eigenvalue-weighted refresh) -/

/-- THE BLOCK-DIAGONAL STEP: the multi-eigenvalue family refreshes through
the EIGENVALUE-WEIGHTED decomposition - the family letter at depth k+1
equals the z-weighted family at depth k plus the z-weighted DOWN family
(orders dropped by one, amplitudes shifted one rung up the chain). The
distinct eigenvalues enter as the weights; each block steps through its
own Jordan chain (r315_step); the order-0 blocks are proven zero on both
sides (r317_L_zero), so the step is honest with no nondegeneracy
hypothesis. -/

theorem r317_step (N : ℕ) (s : ℕ → ℕ) (a : ℕ → ℕ → ℕ → ℂ) (z : ℕ → ℂ) (i k : ℕ) :
    r317_Tsum N s a z i (k + 1)
      = r317_wsum N z s a z i k
        + r317_wsum N z (fun α => s α - 1) (fun α i r => a α i (r + 1)) z i k := by
  induction N with
  | zero =>
      rw [r317_Tsum_zero, r317_wsum_zero, r317_wsum_zero, add_zero]
  | succ N ih =>
      have key : ∀ t : ℕ, r315_L t (a N i) (z N) (k + 1)
          = z N * (r315_L t (a N i) (z N) k
            + r315_L (t - 1) (fun r => a N i (r + 1)) (z N) k) := by
        intro t
        cases t with
        | zero =>
            have h01 : (0 - 1 : ℕ) = 0 := by omega
            rw [h01, r317_L_zero, r317_L_zero, r317_L_zero]
            ring
        | succ t' =>
            have hd : (t' + 1) - 1 = t' := by omega
            rw [hd]
            exact r315_step t' (a N i) (z N) k
      rw [r317_Tsum_succ, r317_wsum_succ, r317_wsum_succ, ih]
      have hb1 : r315_L ((fun α => s α - 1) N) ((fun α i r => a α i (r + 1)) N i) (z N) k
          = r315_L (s N - 1) (fun r => a N i (r + 1)) (z N) k := rfl
      rw [hb1, key (s N)]
      ring

/-! ## Section D - the derived envelope (the shared degree, paid) -/

/-- THE DERIVED FAMILY ENVELOPE: every spectral value under the one shared
gap, every amplitude chain under kappa-FREE bounds, ONE envelope for the
whole multi-eigenvalue family - C i = Sum_alpha csum_{s alpha} (A alpha i),
me = smax = the shared degree. The per-block envelope pays r315_env (the
sealed stone, per block); the degree lift pays r317_pow_le_pow through
the max facts; the sum pays the house's own triangle. -/

theorem r317_env {ι : Type*} (N : ℕ) (s : ℕ → ℕ)
    (a : ι → ℕ → ℕ → ℕ → ℂ) (z : ι → ℕ → ℂ) (A : ℕ → ℕ → ℕ → ℝ)
    (hAnn : ∀ α i r, 0 ≤ A α i r) (ρ : ℝ) (hρnn : 0 ≤ ρ)
    (hz : ∀ κ α, ‖z κ α‖ ≤ ρ) (ha : ∀ κ α i r, ‖a κ α i r‖ ≤ A α i r)
    (κ : ι) (i : ℕ) (k : ℕ) :
    ‖r317_Tsum N s (a κ) (z κ) i k‖
      ≤ r317_C N s A i * (((k:ℝ) + 1) ^ r317_smax N s) * ρ ^ k := by
  induction N with
  | zero =>
      rw [r317_Tsum_zero, norm_zero, r317_C_zero, zero_mul, zero_mul]
  | succ N ih =>
      have hbN := r315_env (s N) (fun _ : ℕ => a κ N) (fun _ : ℕ => z κ N) (A N) (hAnn N) ρ hρnn (fun _ => hz κ N) (fun _ i r => ha κ N i r) 0 i k
      have hk1 : (1:ℝ) ≤ ((k:ℝ) + 1) := by
        have : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
        linarith
      have hle1 : (((k:ℝ) + 1) ^ (s N))
          ≤ (((k:ℝ) + 1) ^ (r317_smax (N + 1) s)) :=
        r317_pow_le_pow ((k:ℝ) + 1) hk1 (s N) (r317_smax (N + 1) s)
          (Nat.le_max_left (s N) (r317_smax N s))
      have hle2 : (((k:ℝ) + 1) ^ (r317_smax N s))
          ≤ (((k:ℝ) + 1) ^ (r317_smax (N + 1) s)) :=
        r317_pow_le_pow ((k:ℝ) + 1) hk1 (r317_smax N s) (r317_smax (N + 1) s)
          (Nat.le_max_right (s N) (r317_smax N s))
      have hcN : (0:ℝ) ≤ r315_csum (s N) (A N i) :=
        r315_csum_nonneg (s N) (A N i) (hAnn N i)
      have hC : (0:ℝ) ≤ r317_C N s A i := r317_C_nonneg N s A i hAnn
      have hρk : (0:ℝ) ≤ ρ ^ k := pow_nonneg hρnn k
      have e1 : r315_csum (s N) (A N i) * (((k:ℝ) + 1) ^ (s N)) * ρ ^ k
          ≤ r315_csum (s N) (A N i) * (((k:ℝ) + 1) ^ (r317_smax (N + 1) s)) * ρ ^ k :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle1 hcN) hρk
      have e2 : r317_C N s A i * (((k:ℝ) + 1) ^ (r317_smax N s)) * ρ ^ k
          ≤ r317_C N s A i * (((k:ℝ) + 1) ^ (r317_smax (N + 1) s)) * ρ ^ k :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle2 hC) hρk
      rw [r317_Tsum_succ, r317_C_succ]
      calc ‖r315_L (s N) (a κ N i) (z κ N) k + r317_Tsum N s (a κ) (z κ) i k‖
          ≤ ‖r315_L (s N) (a κ N i) (z κ N) k‖
              + ‖r317_Tsum N s (a κ) (z κ) i k‖ := norm_add_le _ _
        _ ≤ r315_csum (s N) (A N i) * (((k:ℝ) + 1) ^ (s N)) * ρ ^ k
              + r317_C N s A i * (((k:ℝ) + 1) ^ (r317_smax N s)) * ρ ^ k :=
              add_le_add hbN ih
        _ ≤ r315_csum (s N) (A N i) * (((k:ℝ) + 1) ^ (r317_smax (N + 1) s)) * ρ ^ k
              + r317_C N s A i * (((k:ℝ) + 1) ^ (r317_smax (N + 1) s)) * ρ ^ k :=
              add_le_add e1 e2
        _ = (r315_csum (s N) (A N i) + r317_C N s A i)
              * (((k:ℝ) + 1) ^ (r317_smax (N + 1) s)) * ρ ^ k := by ring

/-! ## Section E - the family arrival (the (N+1)-shrink budget) -/

/-- THE FAMILY DIFFERENCE SUM: N blocks each under b land the family
difference under N * b - the triangle peeled top-first, the budget's
summing arm. -/

theorem r317_diff_le (N : ℕ) (s : ℕ → ℕ) (am al : ℕ → ℕ → ℕ → ℂ) (zm zl : ℕ → ℂ)
    (i k : ℕ) (b : ℝ)
    (hb : ∀ α : ℕ, α < N →
      ‖r315_L (s α) (am α i) (zm α) k - r315_L (s α) (al α i) (zl α) k‖ ≤ b) :
    ‖r317_Tsum N s am zm i k - r317_Tsum N s al zl i k‖ ≤ (N:ℝ) * b := by
  induction N with
  | zero =>
      rw [r317_Tsum_zero, r317_Tsum_zero, sub_self, norm_zero, Nat.cast_zero, zero_mul]
  | succ N ih =>
      have hbN := hb N (Nat.lt_succ_self N)
      have hbN' : ∀ α : ℕ, α < N →
          ‖r315_L (s α) (am α i) (zm α) k - r315_L (s α) (al α i) (zl α) k‖ ≤ b :=
        fun α hα => hb α (Nat.lt_succ_of_lt hα)
      have hih := ih hbN'
      rw [r317_Tsum_succ, r317_Tsum_succ]
      have hreg : r315_L (s N) (am N i) (zm N) k + r317_Tsum N s am zm i k
          - (r315_L (s N) (al N i) (zl N) k + r317_Tsum N s al zl i k)
          = (r315_L (s N) (am N i) (zm N) k - r315_L (s N) (al N i) (zl N) k)
            + (r317_Tsum N s am zm i k - r317_Tsum N s al zl i k) := by ring
      rw [hreg]
      have hcomb := add_le_add hbN hih
      have hcast : ((N:ℝ) + 1) * b = (N:ℝ) * b + b := by ring
      rw [Nat.cast_succ, hcast]
      exact le_trans (norm_add_le _ _) (by linarith)

/-- THE MULTI-EIGENVALUE FLOWED ARRIVAL: amplitude chains converging
channel by channel per block AND every eigenvalue flowing to its own
limit (z_{m,alpha} -> z_{lim,alpha}, the flowed parameter carried forward
PER BLOCK - the multi-eigenvalue lift of R314/R315's single flow), every
spectral value under the shared gap, lift to FAMILY arrival through the
(N+1)-shrink: each block's own r315_arrival (at its own order, its own
flow) lands its difference under delta/((N+1)); the common witness is
unified across the blocks by r315_maxM_ex; the sum pays r317_diff_le and
the (N+1) slack closes N * delta/(N+1) < delta. -/

theorem r317_arrival (N : ℕ) (s : ℕ → ℕ) (hs1 : ∀ α, 1 ≤ s α)
    (a : ℕ → ℕ → ℕ → ℕ → ℂ) (alim : ℕ → ℕ → ℕ → ℂ) (z : ℕ → ℕ → ℂ) (zlim : ℕ → ℂ)
    (A : ℕ → ℕ → ℕ → ℝ) (hAnn : ∀ α i r, 0 ≤ A α i r)
    (ρ : ℝ) (hρnn : 0 ≤ ρ)
    (hzz : ∀ m α, ‖z m α‖ ≤ ρ) (hzl : ∀ α, ‖zlim α‖ ≤ ρ)
    (ha : ∀ m α i r, ‖a m α i r‖ ≤ A α i r)
    (i : ℕ) (k : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hzconv : ∀ α : ℕ, ∀ ε' : ℝ, 0 < ε' → ∃ Mz : ℕ,
      ∀ m : ℕ, Mz ≤ m → ‖z m α - zlim α‖ < ε')
    (haconv : ∀ α i r : ℕ, ∀ ε' : ℝ, 0 < ε' → ∃ Ma : ℕ,
      ∀ m : ℕ, Ma ≤ m → ‖a m α i r - alim α i r‖ < ε') :
    ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m →
      ‖r317_Tsum N s (a m) (z m) i k - r317_Tsum N s alim zlim i k‖ < δ := by
  have hND : (0:ℝ) < (N:ℝ) + 1 := by positivity
  have hbpos : (0:ℝ) < δ / ((N:ℝ) + 1) := div_pos hδ hND
  obtain ⟨M₀, hM₀⟩ := r315_maxM_ex N
    (fun α _ => r315_arrival (s α) (hs1 α) (fun m i r => a m α i r)
      (fun i r => alim α i r) (fun m => z m α) (zlim α) (A α) (hAnn α) ρ hρnn
      (fun m => hzz m α) (hzl α) (fun m i r => ha m α i r) i k _ hbpos
      (hzconv α) (haconv α i))
  refine ⟨M₀, fun m hm => ?_⟩
  have hblocks : ∀ α : ℕ, α < N →
      ‖r315_L (s α) (a m α i) (z m α) k
        - r315_L (s α) (alim α i) (zlim α) k‖ ≤ δ / ((N:ℝ) + 1) :=
    fun α hα => le_of_lt (hM₀ α hα m hm)
  have hsum := r317_diff_le N s (a m) alim (z m) zlim i k _ hblocks
  have hfin : (N:ℝ) * (δ / ((N:ℝ) + 1)) < δ := by
    have hcancel : ((N:ℝ) + 1) * (δ / ((N:ℝ) + 1)) = δ :=
      mul_div_cancel₀ δ hND.ne'
    have hring : (N:ℝ) * (δ / ((N:ℝ) + 1)) + δ / ((N:ℝ) + 1)
        = ((N:ℝ) + 1) * (δ / ((N:ℝ) + 1)) := by ring
    have hkey : (N:ℝ) * (δ / ((N:ℝ) + 1)) + δ / ((N:ℝ) + 1) = δ := by
      rw [hring, hcancel]
    have hlt : (N:ℝ) * (δ / ((N:ℝ) + 1))
        < (N:ℝ) * (δ / ((N:ℝ) + 1)) + δ / ((N:ℝ) + 1) :=
      lt_add_of_pos_right _ hbpos
    rw [hkey] at hlt
    exact hlt
  exact lt_of_le_of_lt hsum hfin

/-! ## Section F - the bridge back and the instantiations -/

/-- THE RANK-1 BRIDGE: the one-block multi-eigenvalue family IS the R315
letter, byte for byte - Tsum 1 s a z i k = L_{s 0}(a 0 i, z 0, k). The
sealed engine's letter is this family's first rung: nothing new is
smuggled past it, and R315 EMBEDS in the family (the single-eigenvalue
stone inside the multi-eigenvalue stone). -/

theorem r317_one_eq (s : ℕ → ℕ) (a : ℕ → ℕ → ℕ → ℂ) (z : ℕ → ℂ) (i k : ℕ) :
    r317_Tsum 1 s a z i k = r315_L (s 0) (a 0 i) (z 0) k := by
  have h1 : (1:ℕ) = 0 + 1 := by omega
  rw [h1, r317_Tsum_succ, r317_Tsum_zero, add_zero]

/-- THE INSTANTIATED ONE-CUT: the multi-eigenvalue family under its
derived envelope gets the kappa-free cut - R312's priced hypothesis paid
on the whole family at once, feeding r312_uv_uniform directly. -/

theorem r317_uv_onecut {ι : Type*} (n N : ℕ) (s : ℕ → ℕ)
    (a : ι → ℕ → ℕ → ℕ → ℂ) (z : ι → ℕ → ℂ) (A : ℕ → ℕ → ℕ → ℝ)
    (hAnn : ∀ α i r, 0 ≤ A α i r)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρlt : ρ < 1)
    (hz : ∀ κ α, ‖z κ α‖ ≤ ρ) (ha : ∀ κ α i r, ‖a κ α i r‖ ≤ A α i r)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ J : ℕ, ∀ κ : ι, ∀ j : ℕ, J ≤ j →
      |∑' k, r310_g n (fun i k => r317_Tsum N s (a κ) (z κ) i k) k
        - ∑' k, r310_book n (fun i k => r317_Tsum N s (a κ) (z κ) i k) j k| < ε :=
  r312_uv_uniform n (fun κ i k => r317_Tsum N s (a κ) (z κ) i k)
    (fun i => r317_C N s A i) (fun _ => r317_smax N s) ρ hρ0 hρlt
    (fun κ i k _ => r317_env N s a z A hAnn ρ (le_of_lt hρ0) hz ha κ i k)
    (r317_smax N s) (fun _ _ => Nat.le_refl _) ε hε

/-- THE MULTI-EIGENVALUE FLOWED DOUBLE LIMIT: a ladder of multi-eigenvalue
families over the spacing axis - every eigenvalue flowing to its own
limit, every amplitude chain converging channel by channel to its
continuum value, all under the shared gap rho < 1 - lands within epsilon
of the continuum infinite-volume sum, uniformly in the depth, feeding
r312_continuum verbatim. R314/R315's flowed parameter is carried forward
on the WHOLE FAMILY: the lift from the single-eigenvalue letter to the
finite-rank multi-eigenvalue transfer family is discharged. -/

theorem r317_continuum (n N : ℕ) (s : ℕ → ℕ) (hs1 : ∀ α, 1 ≤ s α)
    (a : ℕ → ℕ → ℕ → ℕ → ℂ) (alim : ℕ → ℕ → ℕ → ℂ) (z : ℕ → ℕ → ℂ) (zlim : ℕ → ℂ)
    (A : ℕ → ℕ → ℕ → ℝ) (hAnn : ∀ α i r, 0 ≤ A α i r)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρlt : ρ < 1)
    (hzz : ∀ m α, ‖z m α‖ ≤ ρ) (hzlim : ∀ α, ‖zlim α‖ ≤ ρ)
    (hzconv : ∀ α : ℕ, ∀ ε' : ℝ, 0 < ε' → ∃ Mz : ℕ,
      ∀ m : ℕ, Mz ≤ m → ‖z m α - zlim α‖ < ε')
    (ha : ∀ m α i r, ‖a m α i r‖ ≤ A α i r)
    (halim : ∀ α i r, ‖alim α i r‖ ≤ A α i r)
    (haconv : ∀ α i r : ℕ, ∀ ε' : ℝ, 0 < ε' → ∃ Ma : ℕ,
      ∀ m : ℕ, Ma ≤ m → ‖a m α i r - alim α i r‖ < ε')
    (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, ∃ J : ℕ, ∀ m : ℕ, M ≤ m → ∀ j : ℕ, J ≤ j →
      |∑' k, r310_g n (fun i k => r317_Tsum N s alim zlim i k) k
        - ∑' k, r310_book n (fun i k => r317_Tsum N s (a m) (z m) i k) j k| < ε :=
  r312_continuum n (fun m i k => r317_Tsum N s (a m) (z m) i k)
    (fun i k => r317_Tsum N s alim zlim i k)
    (fun i => r317_C N s A i) (fun _ => r317_smax N s) ρ hρ0 hρlt
    (fun m i k _ => r317_env N s a z A hAnn ρ (le_of_lt hρ0) hzz ha m i k)
    (fun i k _ => r317_env N s (fun _ α i r => alim α i r) (fun _ α => zlim α) A hAnn ρ
      (le_of_lt hρ0) (fun _ α => hzlim α) (fun _ α i r => halim α i r) 0 i k)
    (r317_smax N s) (fun _ _ => Nat.le_refl _)
    (fun i k _ δ hδ =>
      r317_arrival N s hs1 a alim z zlim A hAnn ρ (le_of_lt hρ0) hzz hzlim ha
        i k δ hδ hzconv haconv)
    ε hε

/-! ## The notary -/

#print axioms r317_Tsum_zero
#print axioms r317_Tsum_succ
#print axioms r317_wsum_zero
#print axioms r317_wsum_succ
#print axioms r317_smax_zero
#print axioms r317_smax_succ
#print axioms r317_C_zero
#print axioms r317_C_succ
#print axioms r317_L_zero
#print axioms r317_pow_le_pow
#print axioms r317_C_nonneg
#print axioms r317_step
#print axioms r317_env
#print axioms r317_diff_le
#print axioms r317_arrival
#print axioms r317_one_eq
#print axioms r317_uv_onecut
#print axioms r317_continuum

end MultiEigen
