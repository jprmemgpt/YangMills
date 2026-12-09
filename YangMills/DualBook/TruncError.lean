/-
R306 — THE QUANTITATIVE TRUNCATION (TruncError_R306.lean, the 271st ask window).

THE SEAM (Gemini's green handoff, baseline 47d4dc2, 121/121 green on Monty):
R305 sealed the head+tail decomposition — every summable book splits at
every cut, the tail is itself a book, the head obeys the same cap. The seam
Gemini named from its own close: QUANTITATIVE TRUNCATION / effective
head-to-tsum error control — fuse `r305_fused_split` with `r304_tail_tsum`
so the truncation error (∑'_k − ∑_{k<N}) inherits the explicit geometric
tail rate, and/or the ε-threshold N existence. This window crosses it.

THE SPINE, most irreducible:
* r306_trunc_err      — THE ERROR IS THE TAIL: for every summable book and
                        every cut, ∑' k, g k − ∑_{k<N} g k = ∑' j, g (N+j) —
                        the R305 decomposition read as an ERROR identity.
                        ZERO name-bets: the split consumed once, then ring.
* r306_trunc_abs      — THE UNSIGNED ERROR (nonneg books): |∑' − head| is
                        exactly the tail. The sign rides the patch-attested
                        le_of_tendsto + hasSum.tendsto_sum_nat +
                        Eventually.of_forall triple (the same zero-name
                        route R305's head-le rode) plus abs_of_nonneg.
* r306_fused_trunc    — THE FUSED TRUNCATION RATE: under the R301
                        hypothesis list (carried VERBATIM), ∃ D, ∀ N,
                        (1−ρ)^mstar · |∑' − head N| ≤ D ρ^N (N+1)^(mstar−1)
                        (mstar−1)! — r304_tail_tsum consumed THROUGH the
                        identity, ZERO new name-bets.
* r306_scale_trunc    — THE PER-SCALE TWIN: every scale's own truncation
                        error sits under the SAME geometric rate (the
                        singleton comparison at the shifted book through
                        the house-green comparison bridge, plus
                        r305_tail_summable for the shifted summability).
* r306_eps_threshold  — THE EFFECTIVE TRUNCATION: for every summable book
                        and every tolerance ε > 0 there EXISTS a cut N with
                        the truncation error under ε — counting is an
                        effective method for the whole book. Name-bet R1
                        (Metric.tendsto_atTop, the ε-N extraction) isolated
                        in one line; fallbacks in the receipt.
* r306_eps_fused      — the ε-threshold at the fused book under the same
                        hypothesis list — the ∃-cut Phase 3 consumes.
* The teeth: r306_N0_tooth (at N = 0 the error IS the whole book, simp),
                        r306_witness_trunc (at R302's witness the fused
                        truncation error obeys the witness's own rate,
                        r304_witness_tail consumed through the identity).

HONEST BORDERS (named, never smuggled):
1. The ε-threshold names EXISTENCE, not the RATE: the explicit N(ε)
   formula (walking the geometric rate to a closed-form cut) is not
   claimed here and is the natural next seam (R307 candidate).
2. The abs identity wants NONNEG and says so in its hypothesis — the
   alternating book pins the border in the preflight (its odd-cut tails
   are negative: |error| = −tail ≠ tail there); the unsigned identity
   r306_trunc_err holds for EVERY summable book, nonneg never assumed.
3. ρ < 1 stays load-bearing the R302/R303/R304/R305 way on every
   hypothesis-list theorem (the growth refutation stands behind the line).
4. The (1−ρ)^mstar factor rides the rate statements the R304 way — ZERO
   division (the factor is pulled after the cap, never divided out).
5. The head's VALUE is still not computed (rate, not evaluation) —
   R304's honest border #4 stands unclaimed.
ZERO decide, ZERO norm_num, ZERO sorry, the notary inside the namespace,
end TruncError LAST. Compile card: R1–R10 in TruncError_R306_receipt.txt.

Wire-up: import YangMills.DualBook.TruncError after HeadTail in
YangMills/FullComposite.lean; file drops to YangMills/DualBook/TruncError.lean.
-/
import YangMills.DualBook.HeadTail

/-!
# R306 — the quantitative truncation
-/

namespace TruncError

open BlockBridge MultiToll ScaleFusion TailDecay TsumBound HeadTail

/-! ## Section A — the identity layer (zero name-bets) -/

/-- THE ERROR IS THE TAIL: for every summable book and every cut N, the
difference between the whole book and its counted head is exactly the
shifted tail — the R305 decomposition read as an error identity. This is
the whole window in one line: the seam Gemini named is the observation
that a decomposition IS an error bound. ZERO new names (the r305 split
consumed once, then ring). -/
theorem r306_trunc_err (g : ℕ → ℝ) (hg : Summable g) (N : ℕ) :
    ∑' k, g k - ∑ k ∈ Finset.range N, g k = ∑' j, g (N + j) := by
  rw [r305_tsum_split g hg N]
  ring

/-- THE UNSIGNED ERROR: for a nonneg book the absolute truncation error is
the tail itself. The sign rides the patch-attested le_of_tendsto +
hasSum.tendsto_sum_nat + Eventually.of_forall triple (the same zero-name
route R305's head-le rode); `abs_of_nonneg` is the only elementary name
beyond it. The nonneg hypothesis is LOAD-BEARING and said so — the
alternating book's odd-cut tails are negative (preflight border #2). -/
theorem r306_trunc_abs (g : ℕ → ℝ) (hg0 : ∀ k, 0 ≤ g k) (hg : Summable g)
    (N : ℕ) :
    |∑' k, g k - ∑ k ∈ Finset.range N, g k| = ∑' j, g (N + j) := by
  have h0 : 0 ≤ ∑' j, g (N + j) :=
    ge_of_tendsto (r305_tail_summable g hg N).hasSum.tendsto_sum_nat
      (Filter.Eventually.of_forall
        (fun m => Finset.sum_nonneg (fun j _ => hg0 (N + j))))
  rw [r306_trunc_err g hg N]
  exact abs_of_nonneg h0

/-! ## Section B — the geometric truncation rate (the fused book) -/

/-- THE FUSED TRUNCATION RATE: under the R301 hypothesis list (carried
VERBATIM from the green sources), the truncation error of the fused book
inherits R304's geometric tail rate — ∃ D, ∀ N,
`(1−ρ)^mstar · |∑' − head N| ≤ D ρ^N (N+1)^(mstar−1) (mstar−1)!`.
ZERO new name-bets: `r304_tail_tsum` consumed once, the identity once —
the fusion Gemini named is exactly this composition. -/
theorem r306_fused_trunc (d M : ℕ → ℕ) (c : ℕ → ℕ → ℂ) (L : ℕ → List (ℂ × ℕ))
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
    ∃ D : ℝ, ∀ N : ℕ,
      (1 - ρ) ^ mstar
        * |∑' k, ∑ i ∈ Finset.range n, ‖f i k‖
            - ∑ k ∈ Finset.range N, ∑ i ∈ Finset.range n, ‖f i k‖|
      ≤ D * ρ ^ N * ((N : ℝ) + 1) ^ (mstar - 1) * fac (mstar - 1) := by
  obtain ⟨D, hD⟩ := r304_tail_tsum d M c L v f ρ hρ hρlt hroots hdist hν
    hf hpr hnil hmu hρv hM n mstar hm1 hmax
  refine ⟨D, fun N => ?_⟩
  have hId : |∑' k, ∑ i ∈ Finset.range n, ‖f i k‖
      - ∑ k ∈ Finset.range N, ∑ i ∈ Finset.range n, ‖f i k‖|
      = ∑' j, ∑ i ∈ Finset.range n, ‖f i (N + j)‖ :=
    r306_trunc_abs (fun k => ∑ i ∈ Finset.range n, ‖f i k‖)
      (fun k => Finset.sum_nonneg (fun i _ => norm_nonneg (f i k)))
      (r303_summable_fused d M c L v f ρ hρ hρlt hroots hdist hν hf hpr
        hnil hmu hρv hM n mstar hm1 hmax) N
  rw [hId]
  exact hD N

/-- THE PER-SCALE TRUNCATION RATE: every scale's own truncation error sits
under the SAME geometric rate (the same ∃ D shape, one cut per book) —
the singleton comparison at the SHIFTED book through the house-green
comparison bridge, with `r305_tail_summable` opening the shifted-summability
door. ZERO new name-bets. -/
theorem r306_scale_trunc (d M : ℕ → ℕ) (c : ℕ → ℕ → ℂ) (L : ℕ → List (ℂ × ℕ))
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
    (hmax : ∀ i, i < n → M i ≤ mstar)
    (i : ℕ) (hi : i < n) :
    ∃ D : ℝ, ∀ N : ℕ,
      (1 - ρ) ^ mstar
        * |∑' k, ‖f i k‖ - ∑ k ∈ Finset.range N, ‖f i k‖|
      ≤ D * ρ ^ N * ((N : ℝ) + 1) ^ (mstar - 1) * fac (mstar - 1) := by
  obtain ⟨D, hD⟩ := r304_tail_tsum d M c L v f ρ hρ hρlt hroots hdist hν
    hf hpr hnil hmu hρv hM n mstar hm1 hmax
  refine ⟨D, fun N => ?_⟩
  have hId : |∑' k, ‖f i k‖ - ∑ k ∈ Finset.range N, ‖f i k‖|
      = ∑' j, ‖f i (N + j)‖ :=
    r306_trunc_abs (fun k => ‖f i k‖) (fun k => norm_nonneg (f i k))
      (r303_summable_scale d M c L v f ρ hρ hρlt hroots hdist hν hf hpr
        hnil hmu hρv hM n mstar hm1 hmax i hi) N
  have hle : ∑' j, ‖f i (N + j)‖
      ≤ ∑' j, ∑ i' ∈ Finset.range n, ‖f i' (N + j)‖ :=
    r304_tsum_mono (fun j => norm_nonneg (f i (N + j)))
      (fun j => Finset.single_le_sum
        (fun i' _ => norm_nonneg (f i' (N + j))) (Finset.mem_range.mpr hi))
      (r305_tail_summable (fun k => ∑ i' ∈ Finset.range n, ‖f i' k‖)
        (r303_summable_fused d M c L v f ρ hρ hρlt hroots hdist hν hf hpr
          hnil hmu hρv hM n mstar hm1 hmax) N)
  rw [hId]
  calc (1 - ρ) ^ mstar * ∑' j, ‖f i (N + j)‖
      ≤ (1 - ρ) ^ mstar
          * ∑' j, ∑ i' ∈ Finset.range n, ‖f i' (N + j)‖ :=
        mul_le_mul_of_nonneg_left hle (pow_nonneg (by linarith) mstar)
    _ ≤ D * ρ ^ N * ((N : ℝ) + 1) ^ (mstar - 1) * fac (mstar - 1) :=
        hD N

/-! ## Section C — the effective truncation (the ε-threshold cut exists) -/

/-- THE EFFECTIVE TRUNCATION: for every summable book and every tolerance
ε > 0 there EXISTS a cut N with the truncation error under ε — counting
is an effective method for the whole book, whatever the book's rate.
Name-bet R1 (`Metric.tendsto_atTop`, the ε-N extraction) isolated in one
line; every fallback spelled in the receipt. The convergence names it
rides (`Summable.hasSum` + `hasSum.tendsto_sum_nat`) are LIVE-attested
through R305's own Monty patch. NONNEG IS NOT NEEDED here — summability
alone is the whole engine. -/
theorem r306_eps_threshold (g : ℕ → ℝ) (hg : Summable g)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ,
      |∑' k, g k - ∑ k ∈ Finset.range N, g k| < ε := by
  have hT := hg.hasSum.tendsto_sum_nat
  rw [Metric.tendsto_atTop] at hT
  obtain ⟨N, hN⟩ := hT ε hε
  have hNN := hN N (le_refl N)
  rw [Real.dist_eq, abs_sub_comm] at hNN
  exact ⟨N, hNN⟩

/-- THE FUSED EFFECTIVE TRUNCATION: under the R301 hypothesis list
(verbatim), the fused book's ε-threshold cut exists — the ∃-cut form
Phase 3 consumes (name the tolerance, receive the cut). Consumes the
threshold at the fused book; ZERO new names. -/
theorem r306_eps_fused (d M : ℕ → ℕ) (c : ℕ → ℕ → ℂ) (L : ℕ → List (ℂ × ℕ))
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
    (hmax : ∀ i, i < n → M i ≤ mstar)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ,
      |∑' k, ∑ i ∈ Finset.range n, ‖f i k‖
          - ∑ k ∈ Finset.range N, ∑ i ∈ Finset.range n, ‖f i k‖|
      < ε :=
  r306_eps_threshold (fun k => ∑ i ∈ Finset.range n, ‖f i k‖)
    (r303_summable_fused d M c L v f ρ hρ hρlt hroots hdist hν hf hpr
      hnil hmu hρv hM n mstar hm1 hmax) ε hε

/-! ## Section D — the teeth (all symbolic, no decide) -/

/-- THE N = 0 TOOTH: at N = 0 the truncation error IS the whole book —
the head is empty (range_zero + sum_empty + sub_zero fold by simp; the
equality-teeth law, the same N = 0 fold the R304/R305 teeth rode).
Summability is not even needed — the empty head is the identity at any
book. -/
theorem r306_N0_tooth (g : ℕ → ℝ) :
    ∑' k, g k - ∑ k ∈ Finset.range 0, g k = ∑' k, g k := by
  simp

/-- THE WITNESS TRUNCATION: at R302's witness (D = 7, mstar = 2, ρ = 1/2)
the fused book's truncation error obeys the witness's own geometric rate
— `(1/2)³ · |∑' − head N| ≤ 7·(1/2)^N·(N+1)²·2!`, `r304_witness_tail`
consumed through the identity (the preflight measured the witness book's
true whole at 60 under the mass cap 112; the rate tooth is the same
witness, the error layer). `fac 2` stays symbolic (the house discipline).
-/
theorem r306_witness_trunc (N : ℕ) :
    (1 - 1 / 2 : ℝ) ^ 3
        * |∑' k, ∑ i ∈ Finset.range 2, ‖w302 i k‖
            - ∑ k ∈ Finset.range N, ∑ i ∈ Finset.range 2, ‖w302 i k‖|
      ≤ 7 * (1 / 2 : ℝ) ^ N * ((N : ℝ) + 1) ^ 2 * fac 2 := by
  have hId : |∑' k, ∑ i ∈ Finset.range 2, ‖w302 i k‖
      - ∑ k ∈ Finset.range N, ∑ i ∈ Finset.range 2, ‖w302 i k‖|
      = ∑' j, ∑ i ∈ Finset.range 2, ‖w302 i (N + j)‖ :=
    r306_trunc_abs (fun k => ∑ i ∈ Finset.range 2, ‖w302 i k‖)
      (fun k => Finset.sum_nonneg (fun i _ => norm_nonneg (w302 i k)))
      r305_witness_summable N
  rw [hId]
  exact r304_witness_tail N

/-! ## Notary — standard axioms only, printed for every theorem -/

#print axioms r306_trunc_err
#print axioms r306_trunc_abs
#print axioms r306_fused_trunc
#print axioms r306_scale_trunc
#print axioms r306_eps_threshold
#print axioms r306_eps_fused
#print axioms r306_N0_tooth
#print axioms r306_witness_trunc

end TruncError
