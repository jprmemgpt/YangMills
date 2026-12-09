/-
R309 — THE INFINITE-VOLUME SEAM (VolumeLimit_R309.lean, the 274th-ask window).

THE SEAM (Gemini's green handoff, baseline 1fe0711, 124/124 green on Monty):
R308 sealed the limit interchange — the wrapper that lets sequences of books
pass their bounds cleanly to a limit under ONE shared rate package. Gemini's
named door for this window: "wire a concrete family of fused books (the
lattice-to-continuum / infinite-volume step) into the R308 limit-interchange
and pair-beam engine." This window crosses it in its most irreducible form:
the family is the FINITE-VOLUME APPROXIMANTS of the R302 witness book — the
book truncated at depth j, its letters carried whole below the depth and
dropped at and past it. The infinite-volume limit is the witness book itself,
and every theorem below consumes only sealed stones plus first principles.

THE SPINE, most irreducible:
* r309_book          — the family itself: r309_book j k = w k if k < j, else 0,
                        where w is the witness book (R302's fused absolutes).
                        THE PHYSICS: depth j is a finite volume — every letter
                        inside is carried exactly, nothing outside exists.
* r309_book_nonneg   — the family is nonneg (norms, zero).
* r309_book_le       — the family sits under the limit book, letter by letter.
* r309_head_below    — below the depth the heads AGREE with the limit book's:
                        counting the same first N letters counts the same sum.
* r309_ptw           — POINTWISE ARRIVAL, exact: past depth k+1 the j-th book
                        carries the limit book's k-th letter verbatim. The
                        arrival hypothesis of r308_interchange, discharged by
                        construction — J = k + 1, |difference| = 0.
* r309_book_summable — the family is summable, dominated by the limit book
                        (the witness's own summability, R305's stone).
* r309_tsum_eq       — THE FINITE-VOLUME TOTAL IS A COUNT: the j-th book's
                        tsum is exactly the limit book's head at depth j —
                        the whole book, counted, is the counted head. The
                        identity the torus configuration-count identification
                        (held under R285) will one day ride.
* r309_rate          — THE UNIFORM RATE: every member of the family obeys the
                        witness's own truncation rate (D = 7, ρ = 1/2,
                        mstar = 3) — the tail of a truncated book is a partial
                        tail of the limit book's own tail, and partial tails
                        of a nonneg book never exceed the whole. THE KEY: the
                        rate package is SHARED, letter-for-letter the same
                        (7, 1/2, 3) for every depth — the price of uniformity
                        R308 named, paid here by domination, never by
                        assumption.
* r309_interchange   — THE ENGINE CONSUMED: the finite-volume sums arrive to
                        the infinite-volume sum — ∃ J, ∀ j ≥ J,
                        |tsum w − tsum (book j)| < ε, straight through
                        r308_interchange with every hypothesis discharged.
* r309_explicit      — THE ADDRESS FORM: the witness J(ε) is CLOSED-FORM —
                        the R307 cut at ε/3 — and every j past it lands within
                        ε. Proven through the pair beam: at the common cut
                        the heads agree EXACTLY (difference 0 < ε/3), so the
                        three priced pieces collapse to two tails under ε/3
                        each. No search, no existence: an address.
* r309_pair          — THE BEAM'S FAMILY TOOTH: two depths past the common
                        cut have tsums within ε — the lattice-to-continuum
                        beam fired between two finite volumes.

HONEST BORDERS (named, never smuggled):
1. The family is CONSTRUCTIVE — no hypothesis of the interchange is assumed:
   pointwise arrival is exact equality past the depth, the rate is dominated
   letter-by-letter, summability is the witness's own. Nothing is carried in
   that the sealed stones did not already pay for.
2. The rate is the whole engine, R307/R308's own law held — no summability in
   the rate statement's consumption (r306_trunc_abs carries it once, inside),
   no nonneg smuggled past its named home.
3. The witness J in r309_interchange is the ENGINE's own (r308_head_ptw's
   composed max); r309_explicit is the SHARPENED closed form — the engine's
   J is not claimed to be the closed form, the closed form is proven
   separately through the pair beam.
4. The torus configuration-count identification stays HELD under R285
   (refute-before-author standing); r309_tsum_eq is the identity it will
   ride, not the identification itself.
5. The closed form trades tightness for closedness (R307's own honest price,
   +1 slack measured across four decades in the preflight).

ZERO decide, ZERO norm_num, ZERO sorry, the notary inside the namespace,
end VolumeLimit LAST. Compile card: R1–R10 in VolumeLimit_R309_receipt.txt.

Wire-up: import YangMills.DualBook.VolumeLimit after CauchyLimit in
YangMills/FullComposite.lean (the 125th module); file drops to
YangMills/DualBook/VolumeLimit.lean.
-/
import YangMills.DualBook.CauchyLimit

/-!
# R309 — the infinite-volume seam
-/

namespace VolumeLimit

open ScaleFusion TailDecay TsumBound HeadTail TruncError CutFormula CauchyLimit

/-! ## Section A — the finite-volume family -/

/-- THE FAMILY: the witness book truncated at depth j — the letter is carried
whole below the depth, dropped at and past it. Depth j is a finite volume:
every letter inside is the limit book's own letter, verbatim; nothing outside
exists. The witness book is R302's fused absolute value, the same book every
R30x tooth has ridden since its own window. -/
noncomputable def r309_book (j k : ℕ) : ℝ :=
  if k < j then ∑ i ∈ Finset.range 2, ‖w302 i k‖ else 0

/-- The family is nonneg — norms below the depth, zero at and past it. -/
theorem r309_book_nonneg (j : ℕ) : ∀ k, 0 ≤ r309_book j k := by
  intro k
  show (0:ℝ) ≤ (if k < j then ∑ i ∈ Finset.range 2, ‖w302 i k‖ else (0:ℝ))
  by_cases hk : k < j
  · simp only [hk, ↓reduceIte]
    exact Finset.sum_nonneg (fun i _ => norm_nonneg (w302 i k))
  · simp [hk]

/-- The family sits under the limit book, letter by letter — the domination
that pays for summability and the rate in one stroke. -/
theorem r309_book_le (j : ℕ) :
    ∀ k, r309_book j k ≤ ∑ i ∈ Finset.range 2, ‖w302 i k‖ := by
  intro k
  show (if k < j then ∑ i ∈ Finset.range 2, ‖w302 i k‖ else (0:ℝ))
      ≤ ∑ i ∈ Finset.range 2, ‖w302 i k‖
  by_cases hk : k < j
  · simp [hk]
  · simp only [hk, ↓reduceIte]
    exact Finset.sum_nonneg (fun i _ => norm_nonneg (w302 i k))

/-- Below the depth the heads AGREE with the limit book's: counting the same
first N letters counts the same sum. The arrival engine's atom — two books
whose heads match at a rung — discharged by construction, zero new names. -/
theorem r309_head_below (j N : ℕ) (hN : N ≤ j) :
    ∑ k ∈ Finset.range N, r309_book j k
      = ∑ k ∈ Finset.range N, ∑ i ∈ Finset.range 2, ‖w302 i k‖ := by
  refine Finset.sum_congr rfl ?_
  intro k hk
  have hkj : k < j := lt_of_lt_of_le (Finset.mem_range.mp hk) hN
  show (if k < j then ∑ i ∈ Finset.range 2, ‖w302 i k‖ else (0:ℝ))
      = ∑ i ∈ Finset.range 2, ‖w302 i k‖
  simp [hkj]

/-- POINTWISE ARRIVAL, exact: past depth k+1 the j-th book carries the limit
book's k-th letter VERBATIM — the difference is zero, the witness J = k+1.
The interchange's arrival hypothesis, discharged by construction. -/
theorem r309_ptw (k : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
      |r309_book j k - ∑ i ∈ Finset.range 2, ‖w302 i k‖| < δ := by
  refine ⟨k + 1, fun j hj => ?_⟩
  have hkj : k < j := lt_of_lt_of_le (Nat.lt_succ_self k) hj
  show |(if k < j then ∑ i ∈ Finset.range 2, ‖w302 i k‖ else (0:ℝ))
      - ∑ i ∈ Finset.range 2, ‖w302 i k‖| < δ
  simp [hkj, hδ]

/-- The family is summable, dominated by the limit book's own summability
(R305's stone) — the comparison is the house-green `Summable.of_nonneg_of_le`,
carried by R304's comparison bridge since its own window. -/
theorem r309_book_summable (j : ℕ) : Summable (fun k => r309_book j k) :=
  Summable.of_nonneg_of_le (r309_book_nonneg j) (r309_book_le j)
    r305_witness_summable

/-- THE FINITE-VOLUME TOTAL IS A COUNT: the j-th book's tsum is exactly the
limit book's head at depth j — past the depth the tail is identically zero
(`if_neg` + `omega`), so the whole book equals its counted head (R306's
signed error identity at the depth cut, `tsum_zero` once). The identity the
torus configuration-count identification (held under R285) will one day ride:
the whole of a finite volume IS its count. -/
theorem r309_tsum_eq (j : ℕ) :
    ∑' k, r309_book j k
      = ∑ k ∈ Finset.range j, ∑ i ∈ Finset.range 2, ‖w302 i k‖ := by
  have h1 : ∑' k, r309_book j k
      - ∑ k ∈ Finset.range j, r309_book j k
      = ∑' m, r309_book j (j + m) :=
    r306_trunc_err (fun k => r309_book j k) (r309_book_summable j) j
  have hz : ∀ m, r309_book j (j + m) = 0 := by
    intro m
    show (if j + m < j then ∑ i ∈ Finset.range 2, ‖w302 i (j + m)‖ else (0:ℝ))
        = 0
    simp
  have hfun : (fun m => r309_book j (j + m)) = fun _ => (0:ℝ) := funext hz
  rw [hfun, tsum_zero] at h1
  have h2 : ∑' k, r309_book j k
      = ∑ k ∈ Finset.range j, r309_book j k := by linarith
  rw [h2, r309_head_below j j (le_refl j)]

/-! ## Section B — the uniform rate (the price of uniformity, paid) -/

/-- THE UNIFORM RATE: every member of the family obeys the witness's own
truncation rate — the SAME package (D = 7, ρ = 1/2, mstar = 3) at every
depth. The chain: the truncated book's tail error IS its shifted tail (R306's
unsigned identity, the family's own summability); a partial tail of a
nonneg book never exceeds the whole tail (R304's comparison bridge,
letter-by-letter domination); the limit book's tail error is its own shifted
tail (R306 again); and the witness rate (r306_witness_trunc) closes. The
(1−ρ)^mstar factor rides the statements the R304 way — zero division. -/
theorem r309_rate (j N : ℕ) :
    (1 - 1 / 2 : ℝ) ^ 3 *
        |∑' k, r309_book j k - ∑ k ∈ Finset.range N, r309_book j k|
      ≤ 7 * (1 / 2 : ℝ) ^ N * ((N : ℝ) + 1) ^ 2 * fac 2 := by
  have habsw :
      |∑' k, r309_book j k - ∑ k ∈ Finset.range N, r309_book j k|
        = ∑' m, r309_book j (N + m) :=
    r306_trunc_abs (fun k => r309_book j k) (r309_book_nonneg j)
      (r309_book_summable j) N
  have htailw :
      |∑' k, ∑ i ∈ Finset.range 2, ‖w302 i k‖
          - ∑ k ∈ Finset.range N, ∑ i ∈ Finset.range 2, ‖w302 i k‖|
        = ∑' m, ∑ i ∈ Finset.range 2, ‖w302 i (N + m)‖ :=
    r306_trunc_abs (fun k => ∑ i ∈ Finset.range 2, ‖w302 i k‖)
      (fun k => Finset.sum_nonneg (fun i _ => norm_nonneg (w302 i k)))
      r305_witness_summable N
  have hmono : ∑' m, r309_book j (N + m)
      ≤ ∑' m, ∑ i ∈ Finset.range 2, ‖w302 i (N + m)‖ :=
    r304_tsum_mono (fun m => r309_book_nonneg j (N + m))
      (fun m => r309_book_le j (N + m))
      (r305_tail_summable (fun k => ∑ i ∈ Finset.range 2, ‖w302 i k‖)
        r305_witness_summable N)
  have hC : (0:ℝ) ≤ (1 - 1 / 2 : ℝ) ^ 3 := pow_nonneg (by linarith) 3
  rw [habsw]
  calc (1 - 1 / 2 : ℝ) ^ 3 * ∑' m, r309_book j (N + m)
      ≤ (1 - 1 / 2 : ℝ) ^ 3
          * ∑' m, ∑ i ∈ Finset.range 2, ‖w302 i (N + m)‖ :=
        mul_le_mul_of_nonneg_left hmono hC
    _ = (1 - 1 / 2 : ℝ) ^ 3
          * |∑' k, ∑ i ∈ Finset.range 2, ‖w302 i k‖
              - ∑ k ∈ Finset.range N, ∑ i ∈ Finset.range 2, ‖w302 i k‖| := by
          rw [htailw]
    _ ≤ 7 * (1 / 2 : ℝ) ^ N * ((N : ℝ) + 1) ^ 2 * fac 2 := r306_witness_trunc N

/-! ## Section C — the engine consumed (the infinite-volume limit) -/

/-- THE ENGINE CONSUMED: the finite-volume sums arrive to the infinite-volume
sum — ∃ J, ∀ j ≥ J, |tsum w − tsum (book j)| < ε. Every hypothesis of
r308_interchange is discharged by construction: the family's rate is r309_rate
(the shared package), the limit book's rate is the witness's own sealed rate,
the pointwise arrival is exact past the depth. The infinite tails never break
what the finite cut proves — and here the finite cut is a finite VOLUME. -/
theorem r309_interchange (ε : ℝ) (hε : 0 < ε) :
    ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
      |∑' k, ∑ i ∈ Finset.range 2, ‖w302 i k‖
        - ∑' k, r309_book j k| < ε :=
  r308_interchange (fun j k => r309_book j k)
    (fun k => ∑ i ∈ Finset.range 2, ‖w302 i k‖)
    (1 / 2) (by simp) (by linarith) 3 7 (by simp)
    (fun j N => r309_rate j N) r306_witness_trunc r309_ptw ε hε

/-- THE ADDRESS FORM: the witness is CLOSED-FORM — the R307 cut at ε/3 — and
every depth past it lands within ε of the infinite-volume sum. Proven through
the pair beam: at the common cut the heads agree EXACTLY (both are the limit
book's head below the depth, difference 0 < ε/3), so the three priced pieces
collapse to two tails under ε/3 each. No search, no existence: an address
you evaluate — R307's own law, held. -/
theorem r309_explicit (ε : ℝ) (hε : 0 < ε) (j : ℕ)
    (hj : (Nat.ceil ((Real.log (7 * r307_K (1 / 2) 2 * fac 2)
        - Real.log ((ε / 3) * (1 - 1 / 2 : ℝ) ^ 3))
        / Real.log (1 / r307_tau (1 / 2))) + 1) ≤ j) :
    |∑' k, ∑ i ∈ Finset.range 2, ‖w302 i k‖
        - ∑' k, r309_book j k| < ε := by
  have h3pos : (0:ℝ) < 3 := by linarith
  have hε3 : 0 < ε / 3 := div_pos hε h3pos
  have hclose :
      |∑ k ∈ Finset.range (Nat.ceil ((Real.log (7 * r307_K (1 / 2) 2 * fac 2)
          - Real.log ((ε / 3) * (1 - 1 / 2 : ℝ) ^ 3))
          / Real.log (1 / r307_tau (1 / 2))) + 1),
          ∑ i ∈ Finset.range 2, ‖w302 i k‖
        - ∑ k ∈ Finset.range (Nat.ceil ((Real.log (7 * r307_K (1 / 2) 2 * fac 2)
          - Real.log ((ε / 3) * (1 - 1 / 2 : ℝ) ^ 3))
          / Real.log (1 / r307_tau (1 / 2))) + 1), r309_book j k| < ε / 3 := by
    rw [r309_head_below j _ hj, sub_self, abs_zero]
    exact hε3
  exact r308_pair_close (fun k => ∑ i ∈ Finset.range 2, ‖w302 i k‖)
    (fun k => r309_book j k) (1 / 2) (by simp) (by linarith) 3 7 (by simp)
    r306_witness_trunc (r309_rate j) ε hε
    ((Nat.ceil ((Real.log (7 * r307_K (1 / 2) 2 * fac 2)
      - Real.log ((ε / 3) * (1 - 1 / 2 : ℝ) ^ 3))
      / Real.log (1 / r307_tau (1 / 2))) + 1)) hclose (le_refl _)

/-- THE BEAM'S FAMILY TOOTH: two depths past the common cut have tsums within
ε — the lattice-to-continuum beam fired between two FINITE volumes. At the
common cut both heads are the limit book's head (difference 0 < ε/3), both
tails are under ε/3 by the shared rate: the two finite totals differ by less
than ε without either ever being compared to the infinite volume. The beam
between approximants — R308's own promise, made concrete. -/
theorem r309_pair (ε : ℝ) (hε : 0 < ε) (j1 j2 : ℕ)
    (hj1 : (Nat.ceil ((Real.log (7 * r307_K (1 / 2) 2 * fac 2)
        - Real.log ((ε / 3) * (1 - 1 / 2 : ℝ) ^ 3))
        / Real.log (1 / r307_tau (1 / 2))) + 1) ≤ j1)
    (hj2 : (Nat.ceil ((Real.log (7 * r307_K (1 / 2) 2 * fac 2)
        - Real.log ((ε / 3) * (1 - 1 / 2 : ℝ) ^ 3))
        / Real.log (1 / r307_tau (1 / 2))) + 1) ≤ j2) :
    |∑' k, r309_book j1 k - ∑' k, r309_book j2 k| < ε := by
  have h3pos : (0:ℝ) < 3 := by linarith
  have hε3 : 0 < ε / 3 := div_pos hε h3pos
  have hclose :
      |∑ k ∈ Finset.range (Nat.ceil ((Real.log (7 * r307_K (1 / 2) 2 * fac 2)
          - Real.log ((ε / 3) * (1 - 1 / 2 : ℝ) ^ 3))
          / Real.log (1 / r307_tau (1 / 2))) + 1), r309_book j1 k
        - ∑ k ∈ Finset.range (Nat.ceil ((Real.log (7 * r307_K (1 / 2) 2 * fac 2)
          - Real.log ((ε / 3) * (1 - 1 / 2 : ℝ) ^ 3))
          / Real.log (1 / r307_tau (1 / 2))) + 1), r309_book j2 k| < ε / 3 := by
    rw [r309_head_below j1 _ hj1, r309_head_below j2 _ hj2, sub_self, abs_zero]
    exact hε3
  exact r308_pair_close (fun k => r309_book j1 k) (fun k => r309_book j2 k)
    (1 / 2) (by simp) (by linarith) 3 7 (by simp) (r309_rate j1) (r309_rate j2)
    ε hε
    ((Nat.ceil ((Real.log (7 * r307_K (1 / 2) 2 * fac 2)
      - Real.log ((ε / 3) * (1 - 1 / 2 : ℝ) ^ 3))
      / Real.log (1 / r307_tau (1 / 2))) + 1)) hclose (le_refl _)

/-! ## Notary — standard axioms only, printed for every theorem -/

#print axioms r309_book_nonneg
#print axioms r309_book_le
#print axioms r309_head_below
#print axioms r309_ptw
#print axioms r309_book_summable
#print axioms r309_tsum_eq
#print axioms r309_rate
#print axioms r309_interchange
#print axioms r309_explicit
#print axioms r309_pair

end VolumeLimit
