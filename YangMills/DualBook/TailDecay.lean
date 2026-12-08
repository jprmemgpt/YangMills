/-
R303 — THE TAIL DECAY (TailDecay_R303.lean, the 268th ask window).

THE SEAM (Gemini's green handoff, baseline 2365e3a, 118/118 green):
R302 sealed the finite-K total-mass cap. R303 lifts it into the first
genuinely analytic statement of the DualBook line: the fused book's
TAIL BEYOND N decays geometrically in N, UNIFORM in K, and the whole
fused book (and each scale separately) is SUMMABLE.

THE SPINE, most irreducible:
* psum_range        — the bridge from the own psum recursion to
                      Finset.range sums (one induction, sum_range_succ).
* r303_shift        — the shift-split kernel: (N+j+1)^m ≤ (N+1)^m (j+1)^m
                      exactly over the naturals (N+j+1 ≤ (N+1)(j+1),
                      one nlinarith on 0 ≤ N·j), no division anywhere.
* r303_tail_book    — the reindexed tail factors: tailPower(N,K) ≤
                      ρ^N (N+1)^m · psum power K (elementwise shift +
                      sum_le_sum + mul_sum + the bridge).
* r303_tail_cap     — THE EXPLICIT GEOMETRIC TAIL CAP:
                      (1−ρ)^(m+1) · tailPower(N,K) ≤ ρ^N (N+1)^m · m!,
                      geometric decay in N, uniform in K — the theorem
                      Phase 3 sums against. R302's pow_pgsum_bound
                      consumed exactly once.
* r303_fused_tail   — the fused capstone at the abstract domination:
                      (1−ρ)^(mstar+1) · fused-tail(N,K) ≤
                      D · ρ^N (N+1)^mstar · mstar!.
* r303_uniform_tail — the capstone under the R301 hypothesis list
                      (verbatim, signature-grepped from the green
                      ScaleFusion source), exponent (mstar − 1), factor
                      (1−ρ)^mstar, via r301_uniform_in_L + r302_fused_bound.
* r303_summable_fused — THE SUMMABILITY LIFT: the sealed r302_total_mass
                      (∀K, psum ≤ T) becomes Summable of the fused book
                      through the psum_range bridge (one Mathlib name-bet,
                      R1 in the receipt with fallback chain).
* r303_summable_scale — per-scale summability by singleton comparison
                      (sum_le_sum_of_subset route, second name-bet R2).

HONEST BORDERS (named, never smuggled):
1. ρ = 1: the cap's (1−ρ)^(m+1) factor is the whole engine — at ρ = 1
   the tail does NOT decay (P5 refutation in the preflight: at ρ=1,
   m=1, N=0 the raw tail ∑(j+1) = 66 > (N+1)^m·1 at K=10). The uniform
   theorems carry the load-bearing contraction ρ < 1 explicitly.
2. hmax load-bearing the R302 way (P6 growth refutation: me = 3 under
   mstar = 2 admits no D).
3. The tsum VALUE statement is NOT claimed here — it is the next seam
   (one tsum_le theorem beyond Summable on certified names).
ZERO decide, ZERO norm_num, the notary inside the namespace,
end TailDecay LAST. Compile card: R1–R10 in TailDecay_R303_receipt.txt.

Wire-up: import YangMills.DualBook.TailDecay after ScaleFusion in
YangMills/FullComposite.lean; file drops to YangMills/DualBook/TailDecay.lean.
-/
import YangMills.DualBook.ScaleFusion

/-!
# R303 — the tail decay and the summability lift
-/

namespace TailDecay

open BlockBridge MultiToll ScaleFusion

/-! ## Section A — the range bridge and the shift-split kernel -/

/-- The bridge: the own `psum` recursion IS the `Finset.range (K+1)`
sum (one induction, `Finset.sum_range_succ` consumed once). This is the
only door between the sealed books and the analytic machinery. -/
theorem psum_range (g : ℕ → ℝ) (K : ℕ) :
    psum g K = ∑ k ∈ Finset.range (K + 1), g k := by
  induction K with
  | zero =>
      rw [psum_zero, Finset.range_one, Finset.sum_singleton]
  | succ K ih =>
      rw [psum_succ, Finset.sum_range_succ, ih]

/-- OWN power monotonicity (the R300 own-lemma discipline: no Mathlib
name-bet where six own lines kill the risk class): for nonneg reals,
`a ≤ b → a ^ m ≤ b ^ m`, by induction on m. -/
theorem r303_pow_mono {a b : ℝ} (m : ℕ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a ≤ b) : a ^ m ≤ b ^ m := by
  induction m with
  | zero => exact le_of_eq rfl
  | succ m ih =>
      calc a ^ (m + 1) = a ^ m * a := by rw [pow_succ]
        _ ≤ b ^ m * a := mul_le_mul_of_nonneg_right ih ha
        _ ≤ b ^ m * b := mul_le_mul_of_nonneg_left hab (pow_nonneg hb m)
        _ = b ^ (m + 1) := by rw [pow_succ]

/-- THE SHIFT-SPLIT KERNEL: the power weight of the tail term factors
exactly, `(N+j+1)^m ≤ (N+1)^m · (j+1)^m`, because over the naturals
`N+j+1 ≤ (N+1)(j+1)` (the difference is `N·j ≥ 0`). No division, no
subtraction: the tail is reindexed, never split at a moving boundary. -/
theorem r303_shift (N j m : ℕ) :
    ((N + j : ℝ) + 1) ^ m ≤ ((N : ℝ) + 1) ^ m * ((j : ℝ) + 1) ^ m := by
  have hNJ : 0 ≤ (N : ℝ) * (j : ℝ) :=
    mul_nonneg (Nat.cast_nonneg N) (Nat.cast_nonneg j)
  have hbase : ((N + j : ℝ) + 1) ≤ ((N : ℝ) + 1) * ((j : ℝ) + 1) := by
    nlinarith [hNJ]
  have h0a : 0 ≤ ((N + j : ℝ) + 1) := by positivity
  have h0b : 0 ≤ ((N : ℝ) + 1) * ((j : ℝ) + 1) := by positivity
  calc ((N + j : ℝ) + 1) ^ m
      ≤ (((N : ℝ) + 1) * ((j : ℝ) + 1)) ^ m :=
          r303_pow_mono m h0a h0b hbase
    _ = ((N : ℝ) + 1) ^ m * ((j : ℝ) + 1) ^ m := mul_pow _ _ _

/-! ## Section B — the reindexed tail book -/

/-- THE TAIL BOOK: summing the reindexed tail against the shift-split
kernel, the tail of the power-weighted geometric book is dominated by
`ρ^N (N+1)^m` times the SAME partial book R302 already capped:
`tailPower(N,K) ≤ ρ^N (N+1)^m · psum power K`. -/
theorem r303_tail_book (ρ : ℝ) (m N K : ℕ) (hρ0 : 0 ≤ ρ) :
    ∑ j ∈ Finset.range (K + 1), ((N + j : ℝ) + 1) ^ m * ρ ^ (N + j)
      ≤ ρ ^ N * ((N : ℝ) + 1) ^ m
          * psum (fun k => ((k : ℝ) + 1) ^ m * ρ ^ k) K := by
  have hterm : ∀ j : ℕ, ((N + j : ℝ) + 1) ^ m * ρ ^ (N + j)
      ≤ ρ ^ N * ((N : ℝ) + 1) ^ m * (((j : ℝ) + 1) ^ m * ρ ^ j) := by
    intro j
    have hs := r303_shift N j m
    have hp : ρ ^ (N + j) = ρ ^ N * ρ ^ j := pow_add ρ N j
    have hnn : 0 ≤ ρ ^ N * ρ ^ j :=
      mul_nonneg (pow_nonneg hρ0 N) (pow_nonneg hρ0 j)
    rw [hp]
    calc ((N + j : ℝ) + 1) ^ m * (ρ ^ N * ρ ^ j)
        ≤ ((N : ℝ) + 1) ^ m * ((j : ℝ) + 1) ^ m * (ρ ^ N * ρ ^ j) :=
            mul_le_mul_of_nonneg_right hs hnn
      _ = ρ ^ N * ((N : ℝ) + 1) ^ m * (((j : ℝ) + 1) ^ m * ρ ^ j) := by
            ring
  calc ∑ j ∈ Finset.range (K + 1), ((N + j : ℝ) + 1) ^ m * ρ ^ (N + j)
      ≤ ∑ j ∈ Finset.range (K + 1),
          ρ ^ N * ((N : ℝ) + 1) ^ m * (((j : ℝ) + 1) ^ m * ρ ^ j) :=
          Finset.sum_le_sum (fun j _ => hterm j)
    _ = ρ ^ N * ((N : ℝ) + 1) ^ m
          * ∑ j ∈ Finset.range (K + 1), (((j : ℝ) + 1) ^ m * ρ ^ j) := by
            rw [Finset.mul_sum]
    _ = ρ ^ N * ((N : ℝ) + 1) ^ m
          * psum (fun k => ((k : ℝ) + 1) ^ m * ρ ^ k) K := by
            rw [psum_range]

/-- THE EXPLICIT GEOMETRIC TAIL CAP: `(1−ρ)^(m+1) · tailPower(N,K) ≤
ρ^N (N+1)^m · m!` — the tail beyond N decays geometrically in N,
UNIFORM in K. R302's `pow_pgsum_bound` consumed exactly once; the
`(1−ρ)` factor is the whole engine (at ρ = 1 it is vacuous — the
uniform theorems carry `ρ < 1` explicitly, honest border #1). -/
theorem r303_tail_cap (ρ : ℝ) (m N K : ℕ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    (1 - ρ) ^ (m + 1)
      * ∑ j ∈ Finset.range (K + 1), ((N + j : ℝ) + 1) ^ m * ρ ^ (N + j)
      ≤ ρ ^ N * ((N : ℝ) + 1) ^ m * fac m := by
  have h1 := r303_tail_book ρ m N K hρ0
  have h2 : 0 ≤ (1 - ρ) ^ (m + 1) := pow_nonneg (by linarith) (m + 1)
  have h3 : 0 ≤ ρ ^ N * ((N : ℝ) + 1) ^ m :=
    mul_nonneg (pow_nonneg hρ0 N) (by positivity)
  calc (1 - ρ) ^ (m + 1)
        * ∑ j ∈ Finset.range (K + 1), ((N + j : ℝ) + 1) ^ m * ρ ^ (N + j)
      ≤ (1 - ρ) ^ (m + 1)
          * (ρ ^ N * ((N : ℝ) + 1) ^ m
            * psum (fun k => ((k : ℝ) + 1) ^ m * ρ ^ k) K) :=
          mul_le_mul_of_nonneg_left h1 h2
    _ = ρ ^ N * ((N : ℝ) + 1) ^ m
        * ((1 - ρ) ^ (m + 1)
          * psum (fun k => ((k : ℝ) + 1) ^ m * ρ ^ k) K) := by ring
    _ ≤ ρ ^ N * ((N : ℝ) + 1) ^ m * fac m :=
          mul_le_mul_of_nonneg_left (pow_pgsum_bound ρ m K hρ0 hρ1) h3

/-! ## Section C — the fused tail capstone -/

/-- THE FUSED TAIL (abstract domination in): from R302's fused single-
sequence domination, the fused book's tail beyond N decays geometrically:
`(1−ρ)^(mstar+1) · fused-tail(N,K) ≤ D · ρ^N (N+1)^mstar · mstar!`,
uniform in K and N. `0 ≤ D` is DERIVED (the k = 0 tooth), never
assumed — R302's own discipline. -/
theorem r303_fused_tail (n : ℕ) (f : ℕ → ℕ → ℂ) (C : ℕ → ℝ) (me : ℕ → ℕ)
    (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hb : ∀ i k, i < n → ‖f i k‖
      ≤ C i * (((k : ℝ) + 1) ^ (me i)) * ρ ^ k)
    (mstar : ℕ) (hmax : ∀ i, i < n → me i ≤ mstar) :
    ∃ D : ℝ, ∀ N K,
      (1 - ρ) ^ (mstar + 1)
        * ∑ j ∈ Finset.range (K + 1),
            ∑ i ∈ Finset.range n, ‖f i (N + j)‖
      ≤ D * ρ ^ N * ((N : ℝ) + 1) ^ mstar * fac mstar := by
  obtain ⟨D, hD⟩ := r302_fused_bound n f C me ρ hρ0 hb mstar hmax
  have hsum0 : 0 ≤ ∑ i ∈ Finset.range n, ‖f i 0‖ :=
    Finset.sum_nonneg (fun i _ => norm_nonneg (f i 0))
  have hD0 : 0 ≤ D := by
    have h := hD 0
    simp only [Nat.cast_zero, zero_add, one_pow, pow_zero, mul_one] at h
    exact le_trans hsum0 h
  refine ⟨D, fun N K => ?_⟩
  have h2 : 0 ≤ (1 - ρ) ^ (mstar + 1) :=
    pow_nonneg (by linarith) (mstar + 1)
  have hsum : ∑ j ∈ Finset.range (K + 1),
      ∑ i ∈ Finset.range n, ‖f i (N + j)‖
      ≤ D * ∑ j ∈ Finset.range (K + 1),
          ((N + j : ℝ) + 1) ^ mstar * ρ ^ (N + j) := by
    calc ∑ j ∈ Finset.range (K + 1),
          ∑ i ∈ Finset.range n, ‖f i (N + j)‖
        ≤ ∑ j ∈ Finset.range (K + 1),
            D * (((N + j : ℝ) + 1) ^ mstar * ρ ^ (N + j)) := by
              apply Finset.sum_le_sum
              intro j _
              have hw := hD (N + j); push_cast at hw
              calc ∑ i ∈ Finset.range n, ‖f i (N + j)‖
                  ≤ D * (((N + j : ℝ) + 1) ^ mstar) * ρ ^ (N + j) := hw
                _ = D * (((N + j : ℝ) + 1) ^ mstar * ρ ^ (N + j)) := by
                      ring
      _ = D * ∑ j ∈ Finset.range (K + 1),
          ((N + j : ℝ) + 1) ^ mstar * ρ ^ (N + j) :=
              (Finset.mul_sum _ _ _).symm
  calc (1 - ρ) ^ (mstar + 1)
        * ∑ j ∈ Finset.range (K + 1),
            ∑ i ∈ Finset.range n, ‖f i (N + j)‖
      ≤ (1 - ρ) ^ (mstar + 1)
          * (D * ∑ j ∈ Finset.range (K + 1),
              ((N + j : ℝ) + 1) ^ mstar * ρ ^ (N + j)) :=
          mul_le_mul_of_nonneg_left hsum h2
    _ = D * ((1 - ρ) ^ (mstar + 1)
          * ∑ j ∈ Finset.range (K + 1),
              ((N + j : ℝ) + 1) ^ mstar * ρ ^ (N + j)) := by ring
    _ ≤ D * (ρ ^ N * ((N : ℝ) + 1) ^ mstar * fac mstar) :=
          mul_le_mul_of_nonneg_left (r303_tail_cap ρ mstar N K hρ0 hρ1) hD0
    _ = D * ρ ^ N * ((N : ℝ) + 1) ^ mstar * fac mstar := by ring

/-- THE CAPSTONE TAIL under the R301 hypothesis list (copied VERBATIM
from the green ScaleFusion source): the fused book's tail beyond N
obeys `(1−ρ)^mstar · fused-tail(N,K) ≤ D · ρ^N (N+1)^(mstar−1) ·
(mstar−1)!`, geometric in N, uniform in K. The contraction `ρ < 1` is
an explicit load-bearing hypothesis (honest border #1: at ρ = 1 the
tail does not decay — P5 refutation). -/
theorem r303_uniform_tail (d M : ℕ → ℕ) (c : ℕ → ℕ → ℂ) (L : ℕ → List (ℂ × ℕ))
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
    ∃ D : ℝ, ∀ N K,
      (1 - ρ) ^ mstar
        * ∑ j ∈ Finset.range (K + 1),
            ∑ i ∈ Finset.range n, ‖f i (N + j)‖
      ≤ D * ρ ^ N * ((N : ℝ) + 1) ^ (mstar - 1) * fac (mstar - 1) := by
  obtain ⟨C, hC⟩ := r301_uniform_in_L (ι := ℕ) d M c L v f ρ hρ hroots
    hdist hν hf hpr hnil hmu hρv hM
  have hρ0 : 0 ≤ ρ := le_of_lt hρ
  obtain ⟨D, hDT⟩ := r303_fused_tail n f C (fun i => M i - 1) ρ hρ0
    (le_of_lt hρlt) (fun i k _ => hC i k) (mstar - 1)
    (fun i hi => by have := hmax i hi; omega)
  refine ⟨D, fun N K => ?_⟩
  have h := hDT N K
  rw [Nat.sub_add_cancel hm1] at h
  exact h

/-! ## Section D — the summability lift (the analytic seam) -/

/-- THE SUMMABILITY LIFT, fused: under the same hypotheses the fused
book is SUMMABLE — the first genuinely infinite statement of the
DualBook line. The sealed `r302_total_mass` (∀ K, psum ≤ T) rides the
`psum_range` bridge into `summable_of_sum_range_le` (name-bet R1,
fallback chain in the receipt). `0 ≤ T` is derived from the K = 0
tooth of the mass cap itself, never assumed. -/
theorem r303_summable_fused (d M : ℕ → ℕ) (c : ℕ → ℕ → ℂ) (L : ℕ → List (ℂ × ℕ))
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
    Summable (fun k => ∑ i ∈ Finset.range n, ‖f i k‖) := by
  obtain ⟨T, hT⟩ := r302_total_mass d M c L v f ρ hρ hρlt hroots hdist
    hν hf hpr hnil hmu hρv hM n mstar hm1 hmax
  have hsum0 : 0 ≤ ∑ i ∈ Finset.range n, ‖f i 0‖ :=
    Finset.sum_nonneg (fun i _ => norm_nonneg (f i 0))
  have hT0 : 0 ≤ T := le_trans hsum0 (hT 0)
  have hbound : ∀ K : ℕ, ∑ k ∈ Finset.range K,
      ∑ i ∈ Finset.range n, ‖f i k‖ ≤ T := by
    intro K
    cases K with
    | zero => simp; exact hT0
    | succ K' =>
        rw [← psum_range]
        exact hT K'
  exact summable_of_sum_range_le (fun k => Finset.sum_nonneg (fun i _ => norm_nonneg (f i k))) hbound

/-- THE SUMMABILITY LIFT, per scale: each single scale is summable,
by the singleton comparison (a nonneg term never exceeds the fused
sum over its own range). Name-bet R2
(`summable_of_nonneg_of_le`), fallback chain in the receipt. -/
theorem r303_summable_scale (d M : ℕ → ℕ) (c : ℕ → ℕ → ℂ) (L : ℕ → List (ℂ × ℕ))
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
    Summable (fun k => ‖f i k‖) := by
  have hle : ∀ k, ‖f i k‖
      ≤ ∑ i' ∈ Finset.range n, ‖f i' k‖ := fun k =>
    Finset.single_le_sum (fun i' _ => norm_nonneg (f i' k)) (Finset.mem_range.mpr hi)
  exact Summable.of_nonneg_of_le (fun k => norm_nonneg (f i k)) hle
    (r303_summable_fused d M c L v f ρ hρ hρlt hroots hdist hν hf hpr
      hnil hmu hρv hM n mstar hm1 hmax)

/-! ## Section E — the teeth (all symbolic, no decide) -/

/-- THE N = 0 COLLAPSE (equality tooth on the bridge): at N = 0 the
tail book IS the full book — the reindex is the identity, verified
exact, not up to inequality (the equality-teeth law). -/
theorem r303_tail_N0 (ρ : ℝ) (m K : ℕ) :
    ∑ j ∈ Finset.range (K + 1), ((0 + j : ℝ) + 1) ^ m * ρ ^ (0 + j)
      = psum (fun k => ((k : ℝ) + 1) ^ m * ρ ^ k) K := by
  rw [psum_range]
  exact Finset.sum_congr rfl (fun j _ => by rw [Nat.zero_add]; simp)

/-- THE WITNESS TAIL TOOTH: at R302's witness (D = 7, mstar = 2,
ρ = 1/2) the tail cap is concrete:
`(1/2)^3 · ∑_{j≤K} ∑_{i<2} |w302 i (N+j)| ≤ 7 (1/2)^N (N+1)^2 · 2!`.
`fac 2` stays symbolic (the preflight computes 2). -/
theorem r303_witness_tail (N K : ℕ) :
    (1 - 1 / 2) ^ 3 * ∑ j ∈ Finset.range (K + 1),
      ∑ i ∈ Finset.range 2, ‖w302 i (N + j)‖
      ≤ 7 * (1 / 2) ^ N * ((N : ℝ) + 1) ^ 2 * fac 2 := by
  have hρ0 : (0:ℝ) ≤ 1 / 2 := by simp
  have hρ1 : (1 / 2:ℝ) ≤ 1 := by linarith
  have hhalf : (1:ℝ) - 1 / 2 = 1 / 2 := by ring
  have hcap := r303_tail_cap (1 / 2) 2 N K hρ0 hρ1
  rw [show (2 + 1 : ℕ) = 3 from rfl, hhalf] at hcap
  have hsum : ∑ j ∈ Finset.range (K + 1),
      ∑ i ∈ Finset.range 2, ‖w302 i (N + j)‖
      ≤ 7 * ∑ j ∈ Finset.range (K + 1),
          ((N + j : ℝ) + 1) ^ 2 * (1 / 2) ^ (N + j) := by
    calc ∑ j ∈ Finset.range (K + 1),
          ∑ i ∈ Finset.range 2, ‖w302 i (N + j)‖
        ≤ ∑ j ∈ Finset.range (K + 1),
            7 * (((N + j : ℝ) + 1) ^ 2 * (1 / 2) ^ (N + j)) := by
              apply Finset.sum_le_sum
              intro j _
              have hw := r302_witness_fused (N + j); push_cast at hw
              calc ∑ i ∈ Finset.range 2, ‖w302 i (N + j)‖
                  ≤ 7 * (((N + j : ℝ) + 1) ^ 2) * (1 / 2) ^ (N + j) := hw
                _ = 7 * (((N + j : ℝ) + 1) ^ 2 * (1 / 2) ^ (N + j)) := by
                      ring
      _ = 7 * ∑ j ∈ Finset.range (K + 1),
          ((N + j : ℝ) + 1) ^ 2 * (1 / 2) ^ (N + j) :=
              (Finset.mul_sum _ _ _).symm
  have h73 : (0:ℝ) ≤ 7 := by simp
  have h13 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ 3 := pow_nonneg (by simp) 3
  rw [hhalf]
  calc (1 / 2) ^ 3 * ∑ j ∈ Finset.range (K + 1),
        ∑ i ∈ Finset.range 2, ‖w302 i (N + j)‖
      ≤ (1 / 2) ^ 3 * (7 * ∑ j ∈ Finset.range (K + 1),
          ((N + j : ℝ) + 1) ^ 2 * (1 / 2) ^ (N + j)) :=
          mul_le_mul_of_nonneg_left hsum h13
    _ = 7 * ((1 / 2) ^ 3 * ∑ j ∈ Finset.range (K + 1),
          ((N + j : ℝ) + 1) ^ 2 * (1 / 2) ^ (N + j)) := by ring
    _ ≤ 7 * ((1 / 2) ^ N * ((N : ℝ) + 1) ^ 2 * fac 2) :=
          mul_le_mul_of_nonneg_left hcap h73
    _ = 7 * (1 / 2) ^ N * ((N : ℝ) + 1) ^ 2 * fac 2 := by ring

/-- THE SHARPNESS TOOTH: the exact value of the capped tail at
ρ = 1/2, m = 1, N = 1, K = 0 is 1/4 — an equality tooth on the tail
book (the preflight's equality-teeth law: exact teeth catch def slips
that inequality checks let through). -/
theorem r303_sharp_tooth :
    (1 - 1 / 2) ^ 2 * ∑ j ∈ Finset.range 1,
        (((1 : ℕ) + j : ℝ) + 1) ^ 1 * (1 / 2) ^ ((1 : ℕ) + j) = 1 / 4 := by
  rw [Finset.range_one, Finset.sum_singleton]
  push_cast
  ring

/-! ## Notary — standard axioms only, printed for every theorem -/

#print axioms psum_range
#print axioms r303_pow_mono
#print axioms r303_shift
#print axioms r303_tail_book
#print axioms r303_tail_cap
#print axioms r303_fused_tail
#print axioms r303_uniform_tail
#print axioms r303_summable_fused
#print axioms r303_summable_scale
#print axioms r303_tail_N0
#print axioms r303_witness_tail
#print axioms r303_sharp_tooth

end TailDecay
