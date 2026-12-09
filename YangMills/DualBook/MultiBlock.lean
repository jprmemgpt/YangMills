/-
R315 - MultiBlock: THE MULTI-BLOCK TRANSFER FAMILY (the single Jordan-block-2
letter lifted to general multi-block / higher-order families).

The border this window discharges (R314, the honest border Gemini named at the
handoff): every constructive letter the engine has carried so far is the ONE
Jordan-block-2 transfer letter - L(k) = z^k * (w + k*u), the shadow of a single
refresh ledger. The named next door was lifting from that single block-2
letter to GENERAL multi-block / higher-order transfer-matrix families: a
letter carrying a whole chain of amplitudes, the shadow of a Jordan block of
any order s, with the torus configuration-count identification held under
R285. This window takes that door in its most irreducible form.

THE FAMILY. A multi-block letter of order s carries an amplitude VECTOR
(a 0, a 1, ..., a (s-1)) and one spectral value z; after k steps it is

  L s a z k = z^k * Shadow s a k,   Shadow s a k = Sum_{r<s} C(k,r) * a r,

the binomial shadow - the general Jordan chain: the block-2 letter is exactly
the s = 2 case (Shadow 2 a k = a 0 + k * a 1, the r313 closed form), the
scalar letter is s = 1, and every higher block is the same one construction.

THE STRUCTURAL THEOREM (r315_step, the constructive content - this is not an
arbitrary polynomial, it IS a transfer-matrix iterate): the Jordan chain
recurrence

  L (s+1) a z (k+1) = z * (L (s+1) a z k + L s (shift a) z k),

proved from the binomial Pascal identity (r315_shadow_pascal): the (s+1)-block
letter at depth k+1 refreshes its own top amplitude through the FULL block and
the shifted family through the s-block, exactly the way the block-2 letter
refreshed through w and u. And the bridge back is sealed: r315_two_eq proves
the s = 2 letter IS r313's letter, byte for byte - nothing new is smuggled
past the sealed engine, the engine's own letter is the family's second rung.

THE DERIVED ENVELOPE (r315_env). If the spectral values sit under one gap
(|z kappa| <= rho) and the amplitude vectors sit under kappa-FREE bounds
(|a kappa i r| <= A i r), then EVERY spacing shares ONE envelope:

  |L s a z k| <= (Sum_{r<s} A i r) * ((k+1)^s) * rho^k,

C i = csum s (A i), me = s, mstar = s - the binomial coefficient C(k,r) <=
(k+1)^r <= (k+1)^s (r315_choose_le, first principles), so the shadow's own
amplitude sum prices the polynomial degree. The envelope deliberately prices
degree s, ONE ABOVE the sharp s-1 (the shadow's top term is C(k,s-1) ~
k^(s-1)/(s-1)! - the preflight walks the sharp constant; the safe degree is
the honest price for a division-free first-principles proof, and the engine
never demanded sharpness).

THE GENERIC BUDGET (r315_budget - the window's other generalization: R313
priced a fixed 4-atom budget, R314 a fixed 3-atom budget, this window prices
N atoms for ANY N): amplitudes x j each under delta/((N+1)*(c j + 1)) land
their weighted sum under delta - closed by the fixed-denominator induction:
the (N+1) is carried through every rung, the per-term telescoping
c j * delta/((N+1)(c j + 1)) = (delta/(N+1)) * (c j/(c j + 1)) is pure field
arithmetic (ring), the fraction sum F(N) <= N (each c/(c+1) <= 1), and the
finish pays the slack: (delta/(N+1)) * N < delta. Division-free at the
finish - only div_pos, div_mul_cancel_zero, and the house's own
mul_le_mul_of_nonneg_left / mul_lt_mul_of_pos_left scaling, exactly the
R313/R314 architecture, now for every arity at once.

THE MULTI-BLOCK ARRIVAL (r315_arrival): amplitude vectors converging channel
by channel AND the spectral value flowing (z m -> zlim, R314's flowed
parameter carried forward) lift to letter arrival through the shadow split

  L_m(k) - L_inf(k) = (z_m^k - zlim^k) * Shadow_m
                      + zlim^k * (Shadow_m - Shadow_inf),

the first factor priced by R314's own spectral flow lemma against the
shadow's envelope, the second by the NEW shadow Lipschitz lemma
(r315_shadow_diff_le: |Shadow a - Shadow b| <= Sum_r C(k,r) |a r - b r|, the
binomial difference priced coefficient by coefficient through
r314_natCast_le). The close is two budgets at delta/2 each: the flow atom
through the 1-atom budget, the s amplitude atoms through the s-atom budget
(r315_maxM_ex supplies the common witness from the per-channel ones, first
principles, no Choice needed beyond what the convergence hypotheses already
carry). The house's own two-piece triangle closes: delta/2 + delta/2 = delta.

THE PAYOFF (r315_continuum): the ladder of multi-block letters over the
spacing axis - spectral parameter flowing, amplitude vectors converging
channel by channel, every spacing under the shared gap rho < 1 - lands within
epsilon of the continuum infinite-volume sum, uniformly in the depth, feeding
r312_continuum verbatim (envelope slot r315_env, arrival slot r315_arrival,
the me = s package with mstar = s). r315_uv_onecut feeds r312_uv_uniform the
same way: ONE kappa-free cut J for every spacing at once.

House rules held, as every window:
1. Exact drop-in for YangMills/DualBook/MultiBlock.lean (this file), wired by
   `import YangMills.DualBook.MultiBlock` in FullComposite (the 131st module).
2. Pure symbolic: zero decide, zero sorry, zero heavy sweeps.
3. The norm vocabulary throughout (|-|, norm_add_le, norm_mul_le, norm_nonneg,
   norm_one, norm_zero) - the envelope and arrival terms are defeq to the
   engine's Complex.abs, so the r312 call sites unify without mechanical
   rewrites (the R313 receipt's one bridge, Monty-verified).
4. R285 torus configuration-count identification HELD (untouched).
5. The preflight ran first (execute-before-author): r315_preflight.cjs,
   ALL CHECKS PASSED (P0-P8, exact rationals) - the shadow recursion against
   the direct binomial sum, the Pascal/step identity, the s=2 bridge against
   the r313 letter, the envelope bound with the sharpness walk of C(k,s-1),
   the generic budget at worst case AND its refutation tooth (the (N+1)
   slack is load-bearing), the multi-block arrival ladder, the (m,j)
   continuum grid on the flowed multi-block family, and BOTH refutation
   teeth (no z-convergence -> no arrival; the degree-(s-2) envelope dies).
-/
import YangMills.DualBook.SpectralFlow

namespace MultiBlock

open ScaleFusion TailDecay TsumBound HeadTail TruncError CutFormula CauchyLimit GeneralVolume UVUniform EnvelopeFamily SpectralFlow

/-! ## Section A - the multi-block letter family (defs, all recursive, zero Finset) -/

/-- THE BINOMIAL SHADOW of a Jordan chain of order s: Shadow s a k =
Sum_{r<s} C(k,r) * a r, built by peeling the top amplitude. -/

def r315_shadow : ℕ → (ℕ → ℂ) → ℕ → ℂ
  | 0, _, _ => 0
  | s + 1, a, k => ((k.choose s : ℕ) : ℂ) * a s + r315_shadow s a k

theorem r315_shadow_zero (a : ℕ → ℂ) (k : ℕ) : r315_shadow 0 a k = 0 := rfl

theorem r315_shadow_succ (s : ℕ) (a : ℕ → ℂ) (k : ℕ) :
    r315_shadow (s + 1) a k = ((k.choose s : ℕ) : ℂ) * a s + r315_shadow s a k := rfl

/-- THE MULTI-BLOCK LETTER: the spectral factor times the binomial shadow. -/

def r315_L (s : ℕ) (a : ℕ → ℂ) (z : ℂ) (k : ℕ) : ℂ := z ^ k * r315_shadow s a k

theorem r315_L_eq (s : ℕ) (a : ℕ → ℂ) (z : ℂ) (k : ℕ) :
    r315_L s a z k = z ^ k * r315_shadow s a k := rfl

/-- The amplitude-sum constant: Sum_{r<s} A r, peeled top-first. -/

def r315_csum : ℕ → (ℕ → ℝ) → ℝ
  | 0, _ => 0
  | s + 1, A => A s + r315_csum s A

theorem r315_csum_zero (A : ℕ → ℝ) : r315_csum 0 A = 0 := rfl

theorem r315_csum_succ (s : ℕ) (A : ℕ → ℝ) : r315_csum (s + 1) A = A s + r315_csum s A := rfl

/-- The binomial-difference sum: Sum_{r<s} C(k,r) * c r, peeled top-first. -/

def r315_dsum : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, _, _ => 0
  | s + 1, c, k => ((k.choose s : ℕ) : ℝ) * c s + r315_dsum s c k

theorem r315_dsum_zero (c : ℕ → ℝ) (k : ℕ) : r315_dsum 0 c k = 0 := rfl

theorem r315_dsum_succ (s : ℕ) (c : ℕ → ℝ) (k : ℕ) :
    r315_dsum (s + 1) c k = ((k.choose s : ℕ) : ℝ) * c s + r315_dsum s c k := rfl

/-- The generic weighted sum: Sum_{j<N} c j * x j, peeled top-first. -/

def r315_bsum : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ
  | 0, _, _ => 0
  | N + 1, c, x => c N * x N + r315_bsum N c x

theorem r315_bsum_zero (c x : ℕ → ℝ) : r315_bsum 0 c x = 0 := rfl

theorem r315_bsum_succ (N : ℕ) (c x : ℕ → ℝ) :
    r315_bsum (N + 1) c x = c N * x N + r315_bsum N c x := rfl

/-! ## Section B - the Pascal identity and the Jordan chain step -/

/-- THE BINOMIAL PASCAL IDENTITY: the shadow of the (s+1)-block at depth k+1
splits into its own value at depth k plus the s-block shadow of the SHIFTED
amplitude family at depth k - the binomial recurrence C(k+1,r) =
C(k,r) + C(k,r-1) run through the shadow. Induction on s with the amplitude
family generalized (the shift demands it). -/

theorem r315_shadow_pascal : ∀ (s : ℕ) (a : ℕ → ℂ) (k : ℕ),
    r315_shadow (s + 1) a (k + 1)
      = r315_shadow (s + 1) a k + r315_shadow s (fun r => a (r + 1)) k := by
  intro s
  induction s with
  | zero =>
      intro a k
      rw [r315_shadow_succ, r315_shadow_succ, r315_shadow_zero, r315_shadow_zero,
          r315_shadow_zero, Nat.choose_zero_right (k + 1), Nat.choose_zero_right k,
          Nat.cast_one, one_mul]
      ring
  | succ s ih =>
      intro a k
      rw [r315_shadow_succ (s + 1) a (k + 1), r315_shadow_succ (s + 1) a k,
          r315_shadow_succ s (fun r => a (r + 1)) k, ih a k,
          Nat.choose_succ_succ k s, Nat.cast_add]
      simp only [Nat.succ_eq_add_one]
      ring

/-- THE JORDAN CHAIN STEP (the structural theorem): the (s+1)-block letter
refreshes through its OWN block and the s-block of the SHIFTED family - the
general transfer-matrix recurrence, the block-2 letter's own step lifted. -/

theorem r315_step (s : ℕ) (a : ℕ → ℂ) (z : ℂ) (k : ℕ) :
    r315_L (s + 1) a z (k + 1)
      = z * (r315_L (s + 1) a z k + r315_L s (fun r => a (r + 1)) z k) := by
  rw [r315_L_eq, r315_L_eq, r315_L_eq, r315_shadow_pascal s a k, pow_succ z k]
  ring

/-! ## Section C - the binomial facts (first principles) -/

/-- C(k,1) = k, first principles (Pascal plus C(k,0) = 1) - no name-bet on a
choose_one lemma, the chain itself is the content. -/

theorem r315_choose_one (k : ℕ) : k.choose 1 = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [show (k + 1).choose 1 = k.choose 0 + k.choose 1 from Nat.choose_succ_succ k 0,
          Nat.choose_zero_right k, ih]
      omega

/-- THE BINOMIAL BOUND: C(k,s) <= ((k:R)+1)^s - first principles, induction on
k with s generalized; the envelope's polynomial degree is the binomial's own. -/

theorem r315_choose_le : ∀ (k s : ℕ), ((k.choose s : ℕ) : ℝ) ≤ ((k : ℝ) + 1) ^ s := by
  intro k
  induction k with
  | zero =>
      intro s
      cases s with
      | zero => rw [Nat.choose_zero_right 0, pow_zero]; norm_num
      | succ s' =>
          rw [Nat.choose_zero_succ s', Nat.cast_zero]
          exact pow_nonneg (by norm_num : (0:ℝ) ≤ (0:ℝ) + 1) (s' + 1)
  | succ k ih =>
      intro s
      cases s with
      | zero => rw [Nat.choose_zero_right (k + 1), pow_zero]; norm_num
      | succ s' =>
          rw [show (k + 1).choose (s' + 1) = k.choose s' + k.choose (s' + 1)
                from Nat.choose_succ_succ k s',
              Nat.cast_add, Nat.cast_succ]
          have h1 := ih s'
          have h2 := ih (s' + 1)
          have hkey : ((k:ℝ) + 1) ^ s' + ((k:ℝ) + 1) ^ (s' + 1)
              ≤ (((k:ℝ) + 1) + 1) ^ (s' + 1) := by
            have hx : (0:ℝ) ≤ (k:ℝ) + 1 := by positivity
            have hle1 : ((k:ℝ) + 1) ^ s' ≤ (((k:ℝ) + 1) + 1) ^ s' :=
              r313_pow_le ((k:ℝ) + 1) (((k:ℝ) + 1) + 1) hx (by linarith) s'
            have hle2 : ((k:ℝ) + 1) * ((k:ℝ) + 1) ^ s'
                ≤ ((k:ℝ) + 1) * (((k:ℝ) + 1) + 1) ^ s' :=
              mul_le_mul_of_nonneg_left hle1 hx
            rw [pow_succ, pow_succ]
            nlinarith
          have hsum := add_le_add h1 h2
          exact le_trans hsum hkey

/-! ## Section D - the shadow bounds (envelope constant, Lipschitz, zero) -/

/-- The amplitude-sum constant is nonneg under nonneg amplitudes. -/

theorem r315_csum_nonneg (s : ℕ) (A : ℕ → ℝ) (hAnn : ∀ r, 0 ≤ A r) :
    0 ≤ r315_csum s A := by
  induction s with
  | zero => rw [r315_csum_zero]
  | succ s ih => rw [r315_csum_succ]; exact add_nonneg (hAnn s) ih

/-- THE SHADOW BOUND: the binomial shadow under the amplitude bounds sits
inside (Sum A r) * ((k+1)^s) - every coefficient C(k,s) <= (k+1)^s, the
amplitude sum prices the whole chain. Direct induction on s; the succ case
is the triangle, the cast bound (r314_natCast_le reused), the binomial bound
(r315_choose_le), and the pure-R key (A s + csum) * ((k+1) * X) =
X * A s + csum * X + k * (A s + csum) * X with the extra term nonneg. -/

theorem r315_shadow_le (s : ℕ) (a : ℕ → ℂ) (A : ℕ → ℝ)
    (hAnn : ∀ r, 0 ≤ A r) (hA : ∀ r, ‖a r‖ ≤ A r) (k : ℕ) :
    ‖r315_shadow s a k‖ ≤ r315_csum s A * (((k:ℝ) + 1) ^ s) := by
  induction s with
  | zero =>
      rw [r315_shadow_zero, norm_zero, r315_csum_zero, zero_mul]
  | succ s ih =>
      have hX : (0:ℝ) ≤ ((k:ℝ) + 1) ^ s := pow_nonneg (by positivity) s
      rw [r315_shadow_succ, r315_csum_succ, pow_succ]
      calc ‖((k.choose s : ℕ) : ℂ) * a s + r315_shadow s a k‖
          ≤ ‖((k.choose s : ℕ) : ℂ) * a s‖ + ‖r315_shadow s a k‖ := norm_add_le _ _
        _ ≤ ((k.choose s : ℕ) : ℝ) * ‖a s‖ + ‖r315_shadow s a k‖ :=
              add_le_add (le_trans (norm_mul_le _ _)
                (mul_le_mul (r314_natCast_le (k.choose s)) (le_refl (‖a s‖))
                  (norm_nonneg (a s)) (Nat.cast_nonneg (k.choose s)))) le_rfl
        _ ≤ ((k.choose s : ℕ) : ℝ) * A s + r315_csum s A * ((k:ℝ) + 1) ^ s :=
              add_le_add (mul_le_mul_of_nonneg_left (hA s) (Nat.cast_nonneg (k.choose s))) ih
        _ ≤ ((k:ℝ) + 1) ^ s * A s + r315_csum s A * ((k:ℝ) + 1) ^ s :=
              add_le_add (mul_le_mul_of_nonneg_right (r315_choose_le k s) (hAnn s)) le_rfl
        _ ≤ (A s + r315_csum s A) * (((k:ℝ) + 1) ^ s * ((k:ℝ) + 1)) := by
              have hsplit : (A s + r315_csum s A) * (((k:ℝ) + 1) ^ s * ((k:ℝ) + 1))
                  = ((k:ℝ) + 1) ^ s * A s + r315_csum s A * ((k:ℝ) + 1) ^ s
                    + ((k:ℝ) * (A s + r315_csum s A) * ((k:ℝ) + 1) ^ s) := by ring
              have hextra : (0:ℝ) ≤ (k:ℝ) * (A s + r315_csum s A) * ((k:ℝ) + 1) ^ s :=
                mul_nonneg (mul_nonneg (Nat.cast_nonneg k)
                  (add_nonneg (hAnn s) (r315_csum_nonneg s A hAnn))) hX
              rw [hsplit]; linarith

/-- The shadow at depth 0 is the leading amplitude, for every nondegenerate
chain (1 <= s). -/

theorem r315_shadow_zero_eq : ∀ (s : ℕ) (a : ℕ → ℂ), 1 ≤ s → r315_shadow s a 0 = a 0 := by
  intro s
  induction s with
  | zero =>
      intro a hs
      exact absurd hs (by omega)
  | succ s ih =>
      intro a hs
      rw [r315_shadow_succ]
      cases s with
      | zero =>
          rw [r315_shadow_zero, Nat.choose_zero_right 0, Nat.cast_one, one_mul, add_zero]
      | succ s' =>
          have hs' : 1 ≤ s' + 1 := by omega
          rw [Nat.choose_zero_succ s', Nat.cast_zero, zero_mul, ih a hs', zero_add]

/-- THE SHADOW LIPSCHITZ LEMMA: the binomial shadow's difference is priced
coefficient by coefficient - |Shadow a - Shadow b| <= Sum_r C(k,r) |a r - b r|,
the difference rewritten as a sum BEFORE the norm, the cast bound
r314_natCast_le reused per coefficient. -/

theorem r315_shadow_diff_le : ∀ (s : ℕ) (a b : ℕ → ℂ) (k : ℕ),
    ‖r315_shadow s a k - r315_shadow s b k‖
      ≤ r315_dsum s (fun r => ‖a r - b r‖) k := by
  intro s
  induction s with
  | zero =>
      intro a b k
      rw [r315_shadow_zero, r315_shadow_zero, r315_dsum_zero, sub_self, norm_zero]
  | succ s ih =>
      intro a b k
      rw [r315_shadow_succ, r315_shadow_succ, r315_dsum_succ]
      have hreg : ((k.choose s : ℕ) : ℂ) * a s + r315_shadow s a k
          - (((k.choose s : ℕ) : ℂ) * b s + r315_shadow s b k)
          = ((k.choose s : ℕ) : ℂ) * (a s - b s)
            + (r315_shadow s a k - r315_shadow s b k) := by ring
      rw [hreg]
      have hca : ‖((k.choose s : ℕ) : ℂ) * (a s - b s)‖
          ≤ ((k.choose s : ℕ) : ℝ) * ‖a s - b s‖ :=
        le_trans (norm_mul_le _ _)
          (mul_le_mul (r314_natCast_le (k.choose s)) (le_refl (‖a s - b s‖))
            (norm_nonneg (a s - b s)) (Nat.cast_nonneg (k.choose s)))
      have h3 := ih a b k
      calc ‖((k.choose s : ℕ) : ℂ) * (a s - b s)
            + (r315_shadow s a k - r315_shadow s b k)‖
          ≤ ‖((k.choose s : ℕ) : ℂ) * (a s - b s)‖
              + ‖r315_shadow s a k - r315_shadow s b k‖ := norm_add_le _ _
        _ ≤ ((k.choose s : ℕ) : ℝ) * ‖a s - b s‖
              + r315_dsum s (fun r => ‖a r - b r‖) k := add_le_add hca h3

/-! ## Section E - the bridge lemmas (dsum to bsum, scaling) -/

/-- The binomial-difference sum IS the generic weighted sum with the binomial
coefficients as weights. -/

theorem r315_dsum_eq_bsum (s : ℕ) (c : ℕ → ℝ) (k : ℕ) :
    r315_dsum s c k = r315_bsum s (fun r => ((k.choose r : ℕ) : ℝ)) c := by
  induction s with
  | zero => rw [r315_dsum_zero, r315_bsum_zero]
  | succ s ih =>
      calc r315_dsum (s + 1) c k
          = ((k.choose s : ℕ) : ℝ) * c s + r315_dsum s c k := rfl
        _ = ((k.choose s : ℕ) : ℝ) * c s
              + r315_bsum s (fun r => ((k.choose r : ℕ) : ℝ)) c := by rw [ih]
        _ = ((fun r => ((k.choose r : ℕ) : ℝ)) s) * c s
              + r315_bsum s (fun r => ((k.choose r : ℕ) : ℝ)) c := rfl
        _ = r315_bsum (s + 1) (fun r => ((k.choose r : ℕ) : ℝ)) c := rfl

/-- A constant scales through the generic weighted sum. -/

theorem r315_bsum_const (t : ℝ) (N : ℕ) (c x : ℕ → ℝ) :
    t * r315_bsum N c x = r315_bsum N (fun j => t * c j) x := by
  induction N with
  | zero => rw [r315_bsum_zero, r315_bsum_zero, mul_zero]
  | succ N ih =>
      calc t * r315_bsum (N + 1) c x
          = t * (c N * x N + r315_bsum N c x) := rfl
        _ = t * c N * x N + t * r315_bsum N c x := by ring
        _ = t * c N * x N + r315_bsum N (fun j => t * c j) x := by rw [ih]
        _ = (fun j => t * c j) N * x N + r315_bsum N (fun j => t * c j) x := rfl
        _ = r315_bsum (N + 1) (fun j => t * c j) x := rfl

/-! ## Section F - the generic budget (N atoms, any arity) -/

/-- The fraction-sum bound: F(N) = Sum_{j<N} c j/(c j + 1) <= N - each
fraction sits under 1, priced by scaling with the positive c j + 1 and
cancelling with div_mul_cancel_zero, the house's own div-free architecture. -/

theorem r315_fsum_le (N : ℕ) (c : ℕ → ℝ) (hc : ∀ j, 0 ≤ c j) :
    r315_bsum N (fun _ => 1) (fun j => c j / (c j + 1)) ≤ (N:ℝ) := by
  induction N with
  | zero => rw [r315_bsum_zero]; norm_num
  | succ N ih =>
      rw [r315_bsum_succ, Nat.cast_succ]
      have hbb : (fun _ => (1:ℝ)) N * (fun j => c j / (c j + 1)) N
          = (1:ℝ) * (c N / (c N + 1)) := rfl
      rw [hbb]
      have hcN := hc N
      have h1 : c N / (c N + 1) ≤ 1 := by
        have hc1 : (0:ℝ) < c N + 1 := by linarith
        have hkey : (c N + 1) * (c N / (c N + 1)) = c N := by
          have hshape : (c N + 1) * (c N / (c N + 1))
              = c N / (c N + 1) * (c N + 1) := by ring
          rw [hshape, div_mul_cancel₀ (c N) hc1.ne']
        have hscaled : (c N + 1) * (c N / (c N + 1)) ≤ (c N + 1) * 1 := by
          rw [hkey, mul_one]
          linarith
        exact le_of_mul_le_mul_left hscaled hc1
      have hA : (1:ℝ) * (c N / (c N + 1)) ≤ 1 * 1 := by
        rw [one_mul, one_mul]
        exact h1
      have hsum := add_le_add hA ih
      linarith

/-- THE GENERIC BUDGET: N atoms, each x j under delta/((N+1)*(c j + 1)), land
their weighted sum under delta - the (N+1) slack is the whole point (N atoms,
N+1 shares). The KEY INDUCTION fixes the (N+1) denominator throughout and
climbs the sum: each rung pays (delta/(N+1)) * (c j/(c j + 1)) - pure field
arithmetic per term - the fraction sum prices the count, and the finish pays
the slack (delta/(N+1)) * N < delta. Division-free at the finish. -/

theorem r315_budget (N : ℕ) (c x : ℕ → ℝ) (hc : ∀ j, 0 ≤ c j) (δ : ℝ) (hδ : 0 < δ)
    (hx : ∀ j : ℕ, j < N → x j < δ / (((N:ℝ) + 1) * (c j + 1))) :
    r315_bsum N c x < δ := by
  have hND : (0:ℝ) < (N:ℝ) + 1 := by positivity
  have hdnpos : (0:ℝ) < δ / ((N:ℝ) + 1) := div_pos hδ hND
  have key : ∀ M : ℕ, (∀ j : ℕ, j < M → x j < δ / (((N:ℝ) + 1) * (c j + 1))) →
      r315_bsum M c x
        ≤ (δ / ((N:ℝ) + 1)) * r315_bsum M (fun _ => 1) (fun j => c j / (c j + 1)) := by
    intro M
    induction M with
    | zero =>
        intro _
        rw [r315_bsum_zero, r315_bsum_zero, mul_zero]
    | succ M ih =>
        intro hyp
        have hypM : ∀ j : ℕ, j < M → x j < δ / (((N:ℝ) + 1) * (c j + 1)) :=
          fun j hj => hyp j (Nat.lt_succ_of_lt hj)
        have hih := ih hypM
        have hxM : x M < δ / (((N:ℝ) + 1) * (c M + 1)) := hyp M (Nat.lt_succ_self M)
        have hcM : 0 ≤ c M := hc M
        have hper : c M * x M ≤ (δ / ((N:ℝ) + 1)) * (c M / (c M + 1)) := by
          have h1 : c M * x M ≤ c M * (δ / (((N:ℝ) + 1) * (c M + 1))) :=
            mul_le_mul_of_nonneg_left (le_of_lt hxM) hcM
          have h2 : c M * (δ / (((N:ℝ) + 1) * (c M + 1)))
              = (δ / ((N:ℝ) + 1)) * (c M / (c M + 1)) := by
            rw [div_mul_div_comm, ← mul_div_assoc]; ring
          exact h1.trans h2.le
        have hbb : r315_bsum (M + 1) (fun _ => 1) (fun j => c j / (c j + 1))
            = (1:ℝ) * (c M / (c M + 1))
              + r315_bsum M (fun _ => 1) (fun j => c j / (c j + 1)) := rfl
        have hR : (δ / ((N:ℝ) + 1)) * r315_bsum (M + 1) (fun _ => 1) (fun j => c j / (c j + 1))
            = (δ / ((N:ℝ) + 1)) * (c M / (c M + 1))
              + (δ / ((N:ℝ) + 1)) * r315_bsum M (fun _ => 1) (fun j => c j / (c j + 1)) := by
          rw [hbb]
          ring
        rw [r315_bsum_succ, hR]
        exact add_le_add hper hih
  have hbn := key N hx
  have hF := r315_fsum_le N c hc
  have hstep2 : (δ / ((N:ℝ) + 1)) * r315_bsum N (fun _ => 1) (fun j => c j / (c j + 1))
      ≤ (δ / ((N:ℝ) + 1)) * (N:ℝ) := mul_le_mul_of_nonneg_left hF (le_of_lt hdnpos)
  have hfin : (δ / ((N:ℝ) + 1)) * (N:ℝ) < δ := by
    have hND' : (δ / ((N:ℝ) + 1)) * (N:ℝ) < (δ / ((N:ℝ) + 1)) * ((N:ℝ) + 1) :=
      mul_lt_mul_of_pos_left (by linarith) hdnpos
    have hcancel : (δ / ((N:ℝ) + 1)) * ((N:ℝ) + 1) = δ := div_mul_cancel₀ δ hND.ne'
    rw [hcancel] at hND'
    exact hND'
  exact lt_of_le_of_lt (le_trans hbn hstep2) hfin

/-- THE COMMON-WITNESS LEMMA: finitely many per-channel convergence witnesses
unify into one (first principles, Nat.max, no Choice beyond the hypotheses). -/

theorem r315_maxM_ex {P : ℕ → ℕ → Prop} (N : ℕ)
    (h : ∀ j : ℕ, j < N → ∃ Mj : ℕ, ∀ m : ℕ, Mj ≤ m → P j m) :
    ∃ M₀ : ℕ, ∀ j : ℕ, j < N → ∀ m : ℕ, M₀ ≤ m → P j m := by
  revert h
  induction N with
  | zero =>
      intro _
      exact ⟨0, fun j hj => absurd hj (by omega)⟩
  | succ N ih =>
      intro h
      obtain ⟨M₁, hM₁⟩ := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
      obtain ⟨M₂, hM₂⟩ := h N (Nat.lt_succ_self N)
      refine ⟨Nat.max M₁ M₂, fun j hj m hm => ?_⟩
      have hm₁ : M₁ ≤ m := Nat.le_trans (Nat.le_max_left M₁ M₂) hm
      have hm₂ : M₂ ≤ m := Nat.le_trans (Nat.le_max_right M₁ M₂) hm
      rcases Nat.lt_or_ge j N with hjN | hjN
      · exact hM₁ j hjN m hm₁
      · have hje : j = N := by omega
        subst hje
        exact hM₂ m hm₂

/-! ## Section G - the derived envelope (the priced hypothesis, paid) -/

/-- THE DERIVED ENVELOPE: spectral values under one gap, amplitude vectors
under kappa-FREE bounds, ONE envelope for every spacing - C i = csum s (A i),
me = s, mstar = s. The letter's norm is the spectral power's norm times the
shadow's bound; the spectral power pays r313_abs_pow_le + r313_pow_le, the
shadow pays r315_shadow_le. -/

theorem r315_env {ι : Type*} (s : ℕ) (a : ι → ℕ → ℕ → ℂ) (z : ι → ℂ) (A : ℕ → ℕ → ℝ)
    (hAnn : ∀ i r, 0 ≤ A i r) (ρ : ℝ) (hρnn : 0 ≤ ρ)
    (hz : ∀ κ, ‖z κ‖ ≤ ρ) (ha : ∀ κ i r, ‖a κ i r‖ ≤ A i r) (κ : ι) (i : ℕ) (k : ℕ) :
    ‖r315_L s (a κ i) (z κ) k‖
      ≤ r315_csum s (A i) * (((k:ℝ) + 1) ^ s) * ρ ^ k := by
  have h2 : ‖z κ ^ k‖ ≤ ρ ^ k :=
    le_trans (r313_abs_pow_le (z κ) k) (r313_pow_le ‖z κ‖ ρ (norm_nonneg (z κ)) (hz κ) k)
  have h3 : ‖r315_shadow s (a κ i) k‖ ≤ r315_csum s (A i) * (((k:ℝ) + 1) ^ s) :=
    r315_shadow_le s (a κ i) (A i) (hAnn i) (ha κ i) k
  calc ‖r315_L s (a κ i) (z κ) k‖
      = ‖z κ ^ k * r315_shadow s (a κ i) k‖ := by rw [r315_L_eq]
    _ ≤ ‖z κ ^ k‖ * ‖r315_shadow s (a κ i) k‖ := norm_mul_le _ _
    _ ≤ ρ ^ k * (r315_csum s (A i) * (((k:ℝ) + 1) ^ s)) :=
          mul_le_mul h2 h3 (norm_nonneg (r315_shadow s (a κ i) k)) (pow_nonneg hρnn k)
    _ = r315_csum s (A i) * (((k:ℝ) + 1) ^ s) * ρ ^ k := by ring

/-! ## Section H - the multi-block flowed arrival (the payoff's engine slot) -/

/-- THE MULTI-BLOCK FLOWED ARRIVAL: amplitude vectors converging channel by
channel AND the spectral value flowing (z m -> zlim, R314's relaxation carried
forward), every spectral value under the shared gap, lift to letter arrival
through the shadow split. The flow factor pays R314's own spectral flow lemma
against the shadow's envelope; the amplitude factor pays the shadow
Lipschitz lemma, bridged to the generic weighted sum (dsum_eq_bsum +
bsum_const), and closed by the GENERIC BUDGET at arity s. The flow atom
closes through the 1-atom budget; the two pieces meet at delta/2 + delta/2.
The k = 0 case is flow-blind (L(0) = a 0 for every z, honest at 1 <= s). -/

theorem r315_arrival (s : ℕ) (hs1 : 1 ≤ s)
    (a : ℕ → ℕ → ℕ → ℂ) (alim : ℕ → ℕ → ℂ) (z : ℕ → ℂ) (zlim : ℂ)
    (A : ℕ → ℕ → ℝ) (hAnn : ∀ i r, 0 ≤ A i r)
    (ρ : ℝ) (hρnn : 0 ≤ ρ)
    (hzz : ∀ m, ‖z m‖ ≤ ρ) (hzl : ‖zlim‖ ≤ ρ)
    (ha : ∀ m i r, ‖a m i r‖ ≤ A i r)
    (i : ℕ) (k : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hzconv : ∀ ε' : ℝ, 0 < ε' → ∃ Mz : ℕ,
      ∀ m : ℕ, Mz ≤ m → ‖z m - zlim‖ < ε')
    (haconv : ∀ r : ℕ, ∀ ε' : ℝ, 0 < ε' → ∃ Ma : ℕ,
      ∀ m : ℕ, Ma ≤ m → ‖a m i r - alim i r‖ < ε') :
    ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m →
      ‖r315_L s (a m i) (z m) k - r315_L s (alim i) zlim k‖ < δ := by
  cases k with
  | zero =>
      obtain ⟨Ma, hMa⟩ := haconv 0 δ hδ
      refine ⟨Ma, fun m hm => ?_⟩
      have hm0 : r315_L s (a m i) (z m) 0 = a m i 0 := by
        rw [r315_L_eq, pow_zero, one_mul, r315_shadow_zero_eq s (a m i) hs1]
      have hl0 : r315_L s (alim i) zlim 0 = alim i 0 := by
        rw [r315_L_eq, pow_zero, one_mul, r315_shadow_zero_eq s (alim i) hs1]
      rw [hm0, hl0]
      exact hMa m hm
  | succ k' =>
      have hρk : 0 ≤ ρ ^ k' := pow_nonneg hρnn k'
      have hρk1 : 0 ≤ ρ ^ (k' + 1) := pow_nonneg hρnn (k' + 1)
      have hcsc : 0 ≤ r315_csum s (A i) := r315_csum_nonneg s (A i) (hAnn i)
      have hkR1 : (0:ℝ) ≤ ((k' : ℝ) + 1) := by positivity
      have hXnn : (0:ℝ) ≤ (((k' + 1 : ℕ) : ℝ) + 1) := by positivity
      have hXs : (0:ℝ) ≤ (((k' + 1 : ℕ) : ℝ) + 1) ^ s := pow_nonneg hXnn s
      have hc_flow : ∀ j : ℕ,
          0 ≤ ((k' : ℝ) + 1) * ρ ^ k' * r315_csum s (A i) * (((k' + 1 : ℕ) : ℝ) + 1) ^ s :=
        fun _ => mul_nonneg (mul_nonneg (mul_nonneg hkR1 hρk) hcsc) hXs
      have hc_amp : ∀ j : ℕ, 0 ≤ ρ ^ (k' + 1) * (((k' + 1).choose j : ℕ) : ℝ) :=
        fun j => mul_nonneg hρk1 (Nat.cast_nonneg (((k' + 1).choose j : ℕ)))
      have h2pos : (0:ℝ) < 2 := by norm_num
      have hδ2 : 0 < δ / 2 := div_pos hδ h2pos
      have hND1 : (0:ℝ) < (s:ℝ) + 1 := by positivity
      have h1pos : (0:ℝ) < (1:ℝ) + 1 := by norm_num
      have hflow1 : (0:ℝ) < ((k' : ℝ) + 1) * ρ ^ k' * r315_csum s (A i)
          * (((k' + 1 : ℕ) : ℝ) + 1) ^ s + 1 := by
        have := hc_flow 0
        linarith
      obtain ⟨Mz, hMz⟩ := hzconv
        ((δ / 2) / (((1:ℝ) + 1) * (((k' : ℝ) + 1) * ρ ^ k' * r315_csum s (A i)
          * (((k' + 1 : ℕ) : ℝ) + 1) ^ s + 1)))
        (div_pos hδ2 (mul_pos h1pos hflow1))
      obtain ⟨Mamp, hMamp⟩ := r315_maxM_ex s
        (fun j _ => haconv j
          ((δ / 2) / (((s:ℝ) + 1) * (ρ ^ (k' + 1) * (((k' + 1).choose j : ℕ) : ℝ) + 1)))
          (div_pos hδ2 (mul_pos hND1 (by have := hc_amp j; linarith))))
      refine ⟨Nat.max Mz Mamp, fun m hm => ?_⟩
      have hmz : Mz ≤ m := Nat.le_trans (Nat.le_max_left Mz Mamp) hm
      have hma : Mamp ≤ m := Nat.le_trans (Nat.le_max_right Mz Mamp) hm
      have hbud_flow : r315_bsum 1
            (fun _ => ((k' : ℝ) + 1) * ρ ^ k' * r315_csum s (A i)
              * (((k' + 1 : ℕ) : ℝ) + 1) ^ s)
            (fun _ => ‖z m - zlim‖) < δ / 2 := by
        refine r315_budget 1
          (fun _ => ((k' : ℝ) + 1) * ρ ^ k' * r315_csum s (A i)
            * (((k' + 1 : ℕ) : ℝ) + 1) ^ s)
          (fun _ => ‖z m - zlim‖) hc_flow (δ / 2) hδ2 ?_
        intro j hj
        have hj0 : j = 0 := by omega
        subst hj0
        exact hMz m hmz
      have hbud_amp : r315_bsum s
            (fun j => ρ ^ (k' + 1) * (((k' + 1).choose j : ℕ) : ℝ))
            (fun j => ‖a m i j - alim i j‖) < δ / 2 := by
        refine r315_budget s
          (fun j => ρ ^ (k' + 1) * (((k' + 1).choose j : ℕ) : ℝ))
          (fun j => ‖a m i j - alim i j‖) hc_amp (δ / 2) hδ2 ?_
        intro j hj
        exact hMamp j hj m hma
      have hsplit : r315_L s (a m i) (z m) (k' + 1) - r315_L s (alim i) zlim (k' + 1)
          = (z m ^ (k' + 1) - zlim ^ (k' + 1)) * r315_shadow s (a m i) (k' + 1)
            + zlim ^ (k' + 1) * (r315_shadow s (a m i) (k' + 1)
              - r315_shadow s (alim i) (k' + 1)) := by
        rw [r315_L_eq, r315_L_eq]; ring
      have hflow := r314_spectral_flow (z m) zlim ρ hρnn (hzz m) hzl k'
      have hshad_m : ‖r315_shadow s (a m i) (k' + 1)‖
          ≤ r315_csum s (A i) * (((k' + 1 : ℕ) : ℝ) + 1) ^ s :=
        r315_shadow_le s (a m i) (A i) (hAnn i) (ha m i) (k' + 1)
      have hzl_pow : ‖zlim ^ (k' + 1)‖ ≤ ρ ^ (k' + 1) :=
        le_trans (r313_abs_pow_le zlim (k' + 1))
          (r313_pow_le ‖zlim‖ ρ (norm_nonneg zlim) hzl (k' + 1))
      have hdiff : ‖r315_shadow s (a m i) (k' + 1) - r315_shadow s (alim i) (k' + 1)‖
          ≤ r315_dsum s (fun r => ‖a m i r - alim i r‖) (k' + 1) :=
        r315_shadow_diff_le s (a m i) (alim i) (k' + 1)
      rw [hsplit]
      have hbb1 : r315_bsum 1
            (fun _ => ((k' : ℝ) + 1) * ρ ^ k' * r315_csum s (A i)
              * (((k' + 1 : ℕ) : ℝ) + 1) ^ s)
            (fun _ => ‖z m - zlim‖)
          = ((k' : ℝ) + 1) * ρ ^ k' * r315_csum s (A i)
              * (((k' + 1 : ℕ) : ℝ) + 1) ^ s * ‖z m - zlim‖ + 0 := rfl
      have hb1 : r315_bsum 1
            (fun _ => ((k' : ℝ) + 1) * ρ ^ k' * r315_csum s (A i)
              * (((k' + 1 : ℕ) : ℝ) + 1) ^ s)
            (fun _ => ‖z m - zlim‖)
          = ((k' : ℝ) + 1) * ρ ^ k' * r315_csum s (A i)
              * (((k' + 1 : ℕ) : ℝ) + 1) ^ s * ‖z m - zlim‖ := by
        rw [hbb1]; ring
      have hfp : ((k' : ℝ) + 1) * ρ ^ k' * r315_csum s (A i)
          * (((k' + 1 : ℕ) : ℝ) + 1) ^ s * ‖z m - zlim‖ < δ / 2 := by
        rw [← hb1]; exact hbud_flow
      calc ‖(z m ^ (k' + 1) - zlim ^ (k' + 1)) * r315_shadow s (a m i) (k' + 1)
            + zlim ^ (k' + 1) * (r315_shadow s (a m i) (k' + 1)
              - r315_shadow s (alim i) (k' + 1))‖
          ≤ ‖(z m ^ (k' + 1) - zlim ^ (k' + 1)) * r315_shadow s (a m i) (k' + 1)‖
              + ‖zlim ^ (k' + 1) * (r315_shadow s (a m i) (k' + 1)
                - r315_shadow s (alim i) (k' + 1))‖ := norm_add_le _ _
        _ ≤ ‖z m ^ (k' + 1) - zlim ^ (k' + 1)‖ * ‖r315_shadow s (a m i) (k' + 1)‖
              + ‖zlim ^ (k' + 1)‖ * ‖r315_shadow s (a m i) (k' + 1)
                - r315_shadow s (alim i) (k' + 1)‖ :=
              add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ ≤ ((k' : ℝ) + 1) * ρ ^ k' * ‖z m - zlim‖
              * (r315_csum s (A i) * (((k' + 1 : ℕ) : ℝ) + 1) ^ s)
              + ρ ^ (k' + 1) * r315_dsum s (fun r => ‖a m i r - alim i r‖) (k' + 1) := by
                have e1 := mul_le_mul hflow hshad_m
                  (norm_nonneg (r315_shadow s (a m i) (k' + 1)))
                  (by positivity)
                have e2 := mul_le_mul hzl_pow hdiff
                  (norm_nonneg (r315_shadow s (a m i) (k' + 1) - r315_shadow s (alim i) (k' + 1)))
                  hρk1
                exact add_le_add e1 e2
        _ = ((k' : ℝ) + 1) * ρ ^ k' * r315_csum s (A i)
              * (((k' + 1 : ℕ) : ℝ) + 1) ^ s * ‖z m - zlim‖
              + r315_bsum s (fun j => ρ ^ (k' + 1) * (((k' + 1).choose j : ℕ) : ℝ))
                (fun j => ‖a m i j - alim i j‖) := by
                have hA : ρ ^ (k' + 1) * r315_dsum s (fun r => ‖a m i r - alim i r‖) (k' + 1)
                    = ρ ^ (k' + 1) * r315_bsum s (fun r => (((k' + 1).choose r : ℕ) : ℝ))
                      (fun r => ‖a m i r - alim i r‖) := by rw [r315_dsum_eq_bsum]
                have hB := r315_bsum_const (ρ ^ (k' + 1)) s
                  (fun r => (((k' + 1).choose r : ℕ) : ℝ)) (fun j => ‖a m i j - alim i j‖)
                have hstep1 : ρ ^ (k' + 1) * r315_dsum s (fun r => ‖a m i r - alim i r‖) (k' + 1)
                    = r315_bsum s (fun j => ρ ^ (k' + 1) * (((k' + 1).choose j : ℕ) : ℝ))
                      (fun j => ‖a m i j - alim i j‖) := hA.trans hB
                rw [hstep1]
                ring
        _ < δ := by
                have hcomb := add_lt_add hfp hbud_amp
                have hsplitδ : δ / 2 + δ / 2 = δ := by ring
                rw [hsplitδ] at hcomb
                exact hcomb

/-! ## Section I - the bridge back and the instantiations (the border discharged) -/

/-- THE s = 2 BRIDGE: the two-block multi-letter IS R313's Jordan-block-2
letter, byte for byte - Shadow 2 a k = a 0 + k * a 1 through C(k,1) = k, and
the r313 closed form is the same expression. The sealed engine's letter is
this family's second rung: nothing new is smuggled past it. -/

theorem r315_two_eq (a : ℕ → ℂ) (z : ℂ) (k : ℕ) :
    r315_L 2 a z k = r313_L (a 0) (a 1) z k := by
  rw [r315_L_eq, r313_closed]
  have hs2 : r315_shadow 2 a k = a 0 + ((k:ℂ) * a 1) := by
    rw [r315_shadow_succ, r315_shadow_succ, r315_shadow_zero,
        r315_choose_one k, Nat.choose_zero_right k, Nat.cast_one, one_mul]
    ring
  rw [hs2]

/-- THE INSTANTIATED ONE-CUT: the multi-block family under its derived
envelope gets the kappa-free cut - R312's priced hypothesis paid on the
general family, feeding r312_uv_uniform directly. Holds for every order s
(the envelope never needed the nondegeneracy margin; the continuum's
1 <= s lives with the arrival, where it is load-bearing). -/

theorem r315_uv_onecut {ι : Type*} (n s : ℕ)
    (a : ι → ℕ → ℕ → ℂ) (z : ι → ℂ) (A : ℕ → ℕ → ℝ) (hAnn : ∀ i r, 0 ≤ A i r)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρlt : ρ < 1)
    (hz : ∀ κ, ‖z κ‖ ≤ ρ) (ha : ∀ κ i r, ‖a κ i r‖ ≤ A i r)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ J : ℕ, ∀ κ : ι, ∀ j : ℕ, J ≤ j →
      |∑' k, r310_g n (fun i k => r315_L s (a κ i) (z κ) k) k
        - ∑' k, r310_book n (fun i k => r315_L s (a κ i) (z κ) k) j k| < ε :=
  r312_uv_uniform n (fun κ i k => r315_L s (a κ i) (z κ) k)
    (fun i => r315_csum s (A i)) (fun _ => s) ρ hρ0 hρlt
    (fun κ i k _ => r315_env s a z A hAnn ρ (le_of_lt hρ0) hz ha κ i k)
    s (fun _ _ => Nat.le_refl s) ε hε

/-- THE MULTI-BLOCK FLOWED DOUBLE LIMIT: a ladder of multi-block letters over
the spacing axis - spectral parameter flowing (z m -> zlim), amplitude
vectors converging channel by channel to their continuum values, every
spectral value under the shared gap rho < 1 - lands within epsilon of the
continuum infinite-volume sum, uniformly in the depth, feeding
r312_continuum verbatim. R314's flowed parameter is carried forward on the
GENERAL family: the lift from the single Jordan-block-2 letter to
multi-block / higher-order transfer-matrix families is discharged. -/

theorem r315_continuum (n s : ℕ) (hs1 : 1 ≤ s)
    (a : ℕ → ℕ → ℕ → ℂ) (alim : ℕ → ℕ → ℂ) (z : ℕ → ℂ) (zlim : ℂ)
    (A : ℕ → ℕ → ℝ) (hAnn : ∀ i r, 0 ≤ A i r)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρlt : ρ < 1)
    (hzz : ∀ m, ‖z m‖ ≤ ρ) (hzlim : ‖zlim‖ ≤ ρ)
    (hzconv : ∀ ε' : ℝ, 0 < ε' → ∃ Mz : ℕ,
      ∀ m : ℕ, Mz ≤ m → ‖z m - zlim‖ < ε')
    (ha : ∀ m i r, ‖a m i r‖ ≤ A i r)
    (halim : ∀ i r, ‖alim i r‖ ≤ A i r)
    (haconv : ∀ i r : ℕ, ∀ ε' : ℝ, 0 < ε' → ∃ Ma : ℕ,
      ∀ m : ℕ, Ma ≤ m → ‖a m i r - alim i r‖ < ε')
    (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, ∃ J : ℕ, ∀ m : ℕ, M ≤ m → ∀ j : ℕ, J ≤ j →
      |∑' k, r310_g n (fun i k => r315_L s (alim i) zlim k) k
        - ∑' k, r310_book n (fun i k => r315_L s (a m i) (z m) k) j k| < ε :=
  r312_continuum n (fun m i k => r315_L s (a m i) (z m) k)
    (fun i k => r315_L s (alim i) zlim k)
    (fun i => r315_csum s (A i)) (fun _ => s) ρ hρ0 hρlt
    (fun m i k _ => r315_env s a z A hAnn ρ (le_of_lt hρ0) hzz ha m i k)
    (fun i k _ => r315_env s (fun _ => alim) (fun _ => zlim) A hAnn ρ (le_of_lt hρ0)
      (fun _ => hzlim) (fun _ i r => halim i r) 0 i k)
    s (fun _ _ => Nat.le_refl s)
    (fun i k _ δ hδ =>
      r315_arrival s hs1 a alim z zlim A hAnn ρ (le_of_lt hρ0) hzz hzlim ha
        i k δ hδ hzconv (haconv i))
    ε hε

/-! ## The notary -/

#print axioms r315_shadow_zero
#print axioms r315_shadow_succ
#print axioms r315_L_eq
#print axioms r315_csum_zero
#print axioms r315_csum_succ
#print axioms r315_dsum_zero
#print axioms r315_dsum_succ
#print axioms r315_bsum_zero
#print axioms r315_bsum_succ
#print axioms r315_shadow_pascal
#print axioms r315_step
#print axioms r315_choose_one
#print axioms r315_choose_le
#print axioms r315_csum_nonneg
#print axioms r315_shadow_le
#print axioms r315_shadow_zero_eq
#print axioms r315_shadow_diff_le
#print axioms r315_dsum_eq_bsum
#print axioms r315_bsum_const
#print axioms r315_fsum_le
#print axioms r315_budget
#print axioms r315_maxM_ex
#print axioms r315_env
#print axioms r315_arrival
#print axioms r315_two_eq
#print axioms r315_uv_onecut
#print axioms r315_continuum

end MultiBlock
