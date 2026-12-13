/-
  R329 — THE WILSON CHARACTER-EXPANSION POSITIVITY (THE OS KERNEL STONE).

  The standing card R328 named at its close: the character expansion of
  the Wilson weight itself (Wilson's expansion, nonnegative
  coefficients) is NOT claimed there — it is claimed HERE, in its most
  irreducible form.

  THE IRREDUCIBLE CUT: no representation theory of the compact group is
  needed. The single-plaquette OS kernel

      K(P, Q) = exp (t * ((P * Q†).trace + (Q * P†).trace))     (t = β/2)

  (for unitary links this is exp (β * Re tr (P Q†)), the Wilson
  Boltzmann kernel up to the constant exp (β N)) is expanded over
  MONOMIAL CHANNELS — the power-series channels of the exponential,
  indexed by (total degree n, a split k ≤ n, a k-word α of matrix
  entries, an (n-k)-word β). Every channel coefficient

      rcoef t n k = t ^ n * n.choose k / n!

  is nonnegative, and the channel functions

      G_{k,α,β}(P) = mono k α P * conj (mono (n-k) β P)

  are complex monomials in the matrix entries. The kernel is then a
  NONNEGATIVE CHANNEL SUM in the Gram form K(P,Q) = Σ c G(P) conj (G(Q)),
  and the OS quadratic form collapses to a sum of squared moduli:

      Σ_{a,b} conj (c a) * c b * K (U a) (U b)
        = Σ'_{n,k,α,β} rcoef * |Σ_i conj (c i) * G (U i)|²  ≥ 0.

  This is the kernel-level positivity the OS reflection-positivity
  assembly invokes through R328's `r328_char_gram` (there stated for
  real channels; here the complex-channel analogue is proven directly).
  The reflection-positivity ASSEMBLY (R328's `r328_action_refl` feeding
  a slice-kernel instance of this theorem) is the next card, not claimed
  here. Infinite volume remains a standing caveat since R324.

  Standing caveats unchanged: OS reflection positivity is NOT claimed
  whole; this stone is the single-plaquette kernel positivity.

  NOTE: kernel reality (im (K(P,P)) = 0 for unitary links) is not
  needed for this stone and is deliberately omitted; the channel
  expansion and the Gram collapse below hold for ARBITRARY complex
  matrices, no unitarity hypotheses anywhere.
-/

import YangMills.DualBook.TimeReflection

set_option maxHeartbeats 1000000

noncomputable section
namespace WilsonChannel
open Matrix
open scoped Nat
local notation "conj" => starRingEnd ℂ

/-! ### The monomial channels -/

/-- The degree-`a` monomial channel: the product of the entries `U`
    reads along the word `σ`. -/
def mono {N : ℕ} (a : ℕ) (σ : Fin a → Fin N × Fin N)
    (U : Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  ∏ k : Fin a, U (σ k).1 (σ k).2

/-- Every degree-0 monomial is 1 (the empty product). -/
theorem mono_zero {N : ℕ} (σ : Fin 0 → Fin N × Fin N)
    (U : Matrix (Fin N) (Fin N) ℂ) : mono 0 σ U = 1 := by
  simp [mono]

/-- The `snoc` recursion: appending one entry to a word multiplies the
    channel by that entry. -/
theorem mono_snoc {N a : ℕ} (τ : Fin a → Fin N × Fin N)
    (d : Fin N × Fin N) (U : Matrix (Fin N) (Fin N) ℂ) :
    mono (a + 1) (Fin.snoc τ d) U = mono a τ U * U d.1 d.2 := by
  rw [mono, mono, Fin.prod_univ_castSucc, Fin.snoc_last]
  exact congrArg (fun p => p * U d.1 d.2)
    (Finset.prod_congr rfl fun i _ => by rw [Fin.snoc_castSucc])

/-- The word equivalence: a word of length `a + 1` IS a word of length
    `a` plus one letter. Hand-rolled so no `Fin`-equiv name rides the
    module. -/
private def snocEquiv {N a : ℕ} :
    ((Fin a → Fin N × Fin N) × (Fin N × Fin N)) ≃ (Fin (a + 1) → Fin N × Fin N) where
  toFun p := Fin.snoc p.1 p.2
  invFun σ := (fun i => σ (Fin.castSucc i), σ (Fin.last a))
  left_inv := fun p => by
    cases p with
    | mk τ d =>
      dsimp only
      rw [Prod.mk.injEq]
      exact ⟨funext fun i => by rw [Fin.snoc_castSucc], by rw [Fin.snoc_last]⟩
  right_inv := fun σ => by
    funext k
    dsimp only
    by_cases hk : k = Fin.last a
    · rw [hk, Fin.snoc_last]
    · have hk' : k.val < a := by
        have hlt := k.isLt
        have hne : k.val ≠ a := fun hv => hk (Fin.ext (hv.trans (Fin.val_last a).symm))
        omega
      have hk2 : k = Fin.castSucc (⟨k.val, hk'⟩ : Fin a) := (Fin.ext rfl).symm
      rw [hk2, Fin.snoc_castSucc]

/-- The empty word: a function out of `Fin 0` is uniquely nothing. -/
private def emptyPiEquiv {N : ℕ} :
    (Fin 0 → Fin N × Fin N) ≃ PUnit.{1} where
  toFun _ := PUnit.unit
  invFun _ := fun k => nomatch k
  left_inv _ := funext fun k => nomatch k
  right_inv _ := rfl

/-! ### The trace as a monomial-pair sum -/

/-- The conjugate-paired trace: the trace of `U V†` is the sum of `U`'s
    entries against the conjugates of `V`'s entries. -/
theorem r329_trace_pair {N : ℕ} (U V : Matrix (Fin N) (Fin N) ℂ) :
    (U * (conjTranspose V)).trace
      = ∑ p : Fin N × Fin N, U p.1 p.2 * conj (V p.1 p.2) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def]
  rw [← Fintype.sum_prod_type (f := fun p : Fin N × Fin N => U p.1 p.2 * conj (V p.1 p.2))]

/-- The channel expansion of a power of the paired trace: `(U V†)`'s
    trace to the `a` is the sum over all `a`-words of the monomial in
    `U` against the conjugate monomial in `V`. -/
theorem r329_pow_channels {N : ℕ} (a : ℕ) (U V : Matrix (Fin N) (Fin N) ℂ) :
    ((U * (conjTranspose V)).trace) ^ a
      = ∑ σ : Fin a → Fin N × Fin N, mono a σ U * conj (mono a σ V) := by
  induction a with
  | zero =>
    rw [pow_zero]
    have h : ∑ σ : Fin 0 → Fin N × Fin N, mono 0 σ U * conj (mono 0 σ V)
        = 1 := by
      calc ∑ σ : Fin 0 → Fin N × Fin N, mono 0 σ U * conj (mono 0 σ V)
          = ∑ _ : PUnit.{1}, (1 : ℂ) :=
            Fintype.sum_equiv (emptyPiEquiv)
              (fun σ => mono 0 σ U * conj (mono 0 σ V)) (fun _ => 1)
              (fun σ => by rw [mono_zero, mono_zero, map_one, mul_one])
        _ = 1 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_punit, one_smul]
    exact h.symm
  | succ a ih =>
    rw [pow_succ, ih, r329_trace_pair U V, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Fintype.sum_prod_type (f := fun q : (Fin a → Fin N × Fin N) × (Fin N × Fin N) =>
      (mono a q.1 U * conj (mono a q.1 V)) * (U q.2.1 q.2.2 * conj (V q.2.1 q.2.2)))]
    refine Fintype.sum_equiv snocEquiv _ _ fun q => ?_
    simp only [snocEquiv, Equiv.coe_fn_mk]
    rw [mono_snoc, mono_snoc, map_mul]
    ring

/-! ### The kernel and its channel series -/

/-- The exponential's argument: `t` times the conjugate-paired trace
    sum. Kept as a definition so the series statements match
    syntactically. -/
def kernArg {N : ℕ} (t : ℝ) (P Q : Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  ((t : ℂ) * ((P * (conjTranspose Q)).trace + (Q * (conjTranspose P)).trace))

/-- The single-plaquette OS kernel. -/
def r329_kernel {N : ℕ} (t : ℝ) (P Q : Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  Complex.exp (kernArg t P Q)

/-- The nonnegative channel coefficient `t ^ n * n.choose k / n!`. -/
def rcoef (t : ℝ) (n k : ℕ) : ℝ := t ^ n * ((n.choose k : ℕ) : ℝ) / ((n ! : ℕ) : ℝ)

theorem rcoef_nonneg (t : ℝ) (ht : 0 ≤ t) (n k : ℕ) : 0 ≤ rcoef t n k :=
  div_nonneg (mul_nonneg (pow_nonneg ht n) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

/-- The exponential series of the kernel, as a `HasSum`. -/
theorem r329_kernel_series {N : ℕ} (t : ℝ) (P Q : Matrix (Fin N) (Fin N) ℂ) :
    HasSum (fun n : ℕ => kernArg t P Q ^ n / ((n ! : ℕ) : ℂ)) (r329_kernel t P Q) := by
  rw [r329_kernel, Complex.exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp (kernArg t P Q)

/-- The `n`-th channel slice of the kernel: a sum over the split `k`,
    the `k`-word `α` (P-side), and the `(n-k)`-word `β` (Q-side), each
    summand a nonnegative coefficient times the P-side monomial against
    the conjugate Q-side monomial. -/
def r329_channelTerm {N : ℕ} (t : ℝ) (P Q : Matrix (Fin N) (Fin N) ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1),
    ∑ α : Fin k → Fin N × Fin N,
      ∑ β : Fin (n - k) → Fin N × Fin N,
        ((rcoef t n k : ℝ) : ℂ) * (mono k α P * conj (mono (n - k) β P))
          * conj (mono k α Q * conj (mono (n - k) β Q))

/-- The per-degree equality: each exponential-series slice of the kernel
    IS its channel slice. The binomial step splits `(A + B)^n` by the
    binomial theorem and expands both trace powers by
    `r329_pow_channels`; the coefficient collapses to the cast of
    `rcoef`. -/
theorem r329_kernArg_expansion {N : ℕ} (t : ℝ)
    (P Q : Matrix (Fin N) (Fin N) ℂ) (n : ℕ) :
    kernArg t P Q ^ n / ((n ! : ℕ) : ℂ) = r329_channelTerm t P Q n := by
  rw [kernArg, mul_pow, add_pow, Finset.mul_sum, Finset.sum_div, r329_channelTerm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hcoef : ∀ A2 B2 : ℂ,
      ((t : ℂ) ^ n * (A2 * B2 * ((n.choose k : ℕ) : ℂ)) / ((n ! : ℕ) : ℂ))
        = ((rcoef t n k : ℝ) : ℂ) * A2 * B2 := by
    intro A2 B2
    rw [rcoef, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow]
    push_cast
    ring
  rw [hcoef, r329_pow_channels k P Q, r329_pow_channels (n - k) Q P, Finset.mul_sum]
  calc ∑ β : Fin (n - k) → Fin N × Fin N,
        (((rcoef t n k : ℝ) : ℂ) * ∑ α : Fin k → Fin N × Fin N, mono k α P * conj (mono k α Q))
          * (mono (n - k) β Q * conj (mono (n - k) β P))
      = ∑ β : Fin (n - k) → Fin N × Fin N, ∑ α : Fin k → Fin N × Fin N,
        (((rcoef t n k : ℝ) : ℂ) * (mono k α P * conj (mono k α Q)))
          * (mono (n - k) β Q * conj (mono (n - k) β P)) := by
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ α : Fin k → Fin N × Fin N, ∑ β : Fin (n - k) → Fin N × Fin N,
        (((rcoef t n k : ℝ) : ℂ) * (mono k α P * conj (mono k α Q)))
          * (mono (n - k) β Q * conj (mono (n - k) β P)) := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
        simp only [map_mul, Complex.conj_conj]
        ring

/-- The channel series of the kernel: the exponential series repackaged
    over monomial channels. -/
theorem r329_kernel_channel_series {N : ℕ} (t : ℝ) (P Q : Matrix (Fin N) (Fin N) ℂ) :
    HasSum (fun n : ℕ => r329_channelTerm t P Q n) (r329_kernel t P Q) := by
  have hfun : (fun n : ℕ => kernArg t P Q ^ n / ((n ! : ℕ) : ℂ))
      = (fun n : ℕ => r329_channelTerm t P Q n) :=
    funext fun n => r329_kernArg_expansion t P Q n
  have h := r329_kernel_series t P Q
  rw [hfun] at h
  exact h

/-! ### The Gram collapse -/

/-- Conjugation commutes with finite sums (hand-rolled via star). -/
private theorem conj_sum' {ι : Type} [Fintype ι] (A : ι → ℂ) :
    conj (∑ i : ι, A i) = ∑ i : ι, conj (A i) := by
  rw [← Complex.star_def, star_sum]

/-- The Gram identity per channel: the pairwise c-weighted product of
    one channel function equals the modulus square of the weighted sum
    of that channel function. -/
private theorem channel_gram {N : ℕ} {S : Type} [Fintype S] (c : S → ℂ)
    (U : S → Matrix (Fin N) (Fin N) ℂ) (m kk : ℕ)
    (α : Fin m → Fin N × Fin N) (β : Fin kk → Fin N × Fin N) :
    (∑ p : S × S, conj (c p.1) * c p.2
        * (mono m α (U p.1) * conj (mono kk β (U p.1)))
        * conj (mono m α (U p.2) * conj (mono kk β (U p.2))))
      = (∑ i : S, conj (c i) * (mono m α (U i) * conj (mono kk β (U i))))
        * conj (∑ i : S, conj (c i) * (mono m α (U i) * conj (mono kk β (U i)))) := by
  rw [conj_sum', Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hpair := Fintype.sum_prod_type (f := fun p : S × S =>
    conj (c p.1) * c p.2 * (mono m α (U p.1) * conj (mono kk β (U p.1)))
      * conj (mono m α (U p.2) * conj (mono kk β (U p.2))))
  rw [hpair]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [map_mul, Complex.conj_conj]
  ring

/-- The per-degree Gram collapse: the c-weighted kernel-slice sum equals
    the sum over all channels of the nonnegative coefficient times the
    modulus square of the c-weighted channel sum. -/
theorem r329_gram_channels {N : ℕ} {S : Type} [Fintype S] (t : ℝ)
    (c : S → ℂ) (U : S → Matrix (Fin N) (Fin N) ℂ) (n : ℕ) :
    ∑ p : S × S, conj (c p.1) * c p.2 * r329_channelTerm t (U p.1) (U p.2) n
      = ∑ k ∈ Finset.range (n + 1),
          ∑ α : Fin k → Fin N × Fin N,
            ∑ β : Fin (n - k) → Fin N × Fin N,
              ((rcoef t n k : ℝ) : ℂ)
                * (∑ i : S, conj (c i) * (mono k α (U i) * conj (mono (n - k) β (U i))))
                * conj (∑ i : S, conj (c i)
                    * (mono k α (U i) * conj (mono (n - k) β (U i)))) := by
  have h_lhs : ∑ p : S × S, conj (c p.1) * c p.2 * r329_channelTerm t (U p.1) (U p.2) n
      = ∑ p : S × S, ∑ k ∈ Finset.range (n + 1),
          ∑ α : Fin k → Fin N × Fin N, ∑ β : Fin (n - k) → Fin N × Fin N,
            (conj (c p.1) * c p.2)
              * (((rcoef t n k : ℝ) : ℂ)
                * (mono k α (U p.1) * conj (mono (n - k) β (U p.1)))
                * conj (mono k α (U p.2) * conj (mono (n - k) β (U p.2)))) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    simp_rw [r329_channelTerm, Finset.mul_sum]
  rw [h_lhs]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  have hbody : ∀ p : S × S,
      (conj (c p.1) * c p.2)
        * (((rcoef t n k : ℝ) : ℂ)
          * (mono k α (U p.1) * conj (mono (n - k) β (U p.1)))
          * conj (mono k α (U p.2) * conj (mono (n - k) β (U p.2))))
      = ((rcoef t n k : ℝ) : ℂ)
        * (conj (c p.1) * c p.2
          * (mono k α (U p.1) * conj (mono (n - k) β (U p.1)))
          * conj (mono k α (U p.2) * conj (mono (n - k) β (U p.2)))) := by
    intro p
    ring
  rw [Finset.sum_congr rfl (fun p _ => hbody p), ← Finset.mul_sum, channel_gram]
  ring

/-- Positivity of each degree slice: every Gram-collapsed degree of the
    quadratic form has nonnegative real part. -/
theorem r329_inner_nonneg {N : ℕ} {S : Type} [Fintype S] (t : ℝ) (ht : 0 ≤ t)
    (c : S → ℂ) (U : S → Matrix (Fin N) (Fin N) ℂ) (n : ℕ) :
    0 ≤ (∑ p : S × S, conj (c p.1) * c p.2
        * r329_channelTerm t (U p.1) (U p.2) n).re := by
  rw [r329_gram_channels]
  simp only [Complex.re_sum]
  refine Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun α _ =>
    Finset.sum_nonneg fun β _ => ?_
  have hre : (((rcoef t n k : ℝ) : ℂ)
      * (∑ i : S, conj (c i) * (mono k α (U i) * conj (mono (n - k) β (U i))))
      * conj (∑ i : S, conj (c i) * (mono k α (U i) * conj (mono (n - k) β (U i)))))
      = ((rcoef t n k : ℝ) : ℂ)
        * ((∑ i : S, conj (c i) * (mono k α (U i) * conj (mono (n - k) β (U i))))
          * conj (∑ i : S, conj (c i)
              * (mono k α (U i) * conj (mono (n - k) β (U i))))) := by
    ring
  rw [hre, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.mul_conj, Complex.ofReal_re]
  exact mul_nonneg (rcoef_nonneg t ht n k) (Complex.normSq_nonneg _)

/-! ### The OS positivity stone -/

/-- THE WILSON CHARACTER-EXPANSION POSITIVITY: for any finite family of
    complex matrices `U a` with coefficients `c a`, the OS quadratic
    form of the single-plaquette Wilson kernel has nonnegative real
    part, for every `t = β/2 ≥ 0`. No unitarity is assumed: the kernel
    is a nonnegative channel sum in Gram form for arbitrary complex
    matrices. -/
theorem r329_os_pos {N : ℕ} {S : Type} [Fintype S] (t : ℝ) (ht : 0 ≤ t)
    (c : S → ℂ) (U : S → Matrix (Fin N) (Fin N) ℂ) :
    0 ≤ (∑ a : S, ∑ b : S, conj (c a) * c b * r329_kernel t (U a) (U b)).re := by
  have hpair : (∑ a : S, ∑ b : S, conj (c a) * c b * r329_kernel t (U a) (U b))
      = ∑ p : S × S, conj (c p.1) * c p.2 * r329_kernel t (U p.1) (U p.2) :=
    (Fintype.sum_prod_type (f := fun p =>
      conj (c p.1) * c p.2 * r329_kernel t (U p.1) (U p.2))).symm
  rw [hpair]
  have hps : ∀ p : S × S,
      HasSum (fun n : ℕ => conj (c p.1) * c p.2
          * r329_channelTerm t (U p.1) (U p.2) n)
        (conj (c p.1) * c p.2 * r329_kernel t (U p.1) (U p.2)) :=
    fun p => HasSum.mul_left (conj (c p.1) * c p.2)
      (r329_kernel_channel_series t (U p.1) (U p.2))
  have htot : HasSum (fun n : ℕ =>
      ∑ p : S × S, conj (c p.1) * c p.2 * r329_channelTerm t (U p.1) (U p.2) n)
      (∑ p : S × S, conj (c p.1) * c p.2 * r329_kernel t (U p.1) (U p.2)) :=
    hasSum_sum (fun p _ => hps p)
  have hre : HasSum (fun n : ℕ =>
      (∑ p : S × S, conj (c p.1) * c p.2 * r329_channelTerm t (U p.1) (U p.2) n).re)
      ((∑ p : S × S, conj (c p.1) * c p.2 * r329_kernel t (U p.1) (U p.2)).re) :=
    Complex.reCLM.hasSum htot
  rw [← HasSum.tsum_eq hre]
  exact tsum_nonneg (fun n => r329_inner_nonneg t ht c U n)

end WilsonChannel
end
