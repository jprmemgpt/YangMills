/-
R305 — THE HEAD+TAIL DECOMPOSITION (HeadTail_R305.lean, the 270th ask window).

THE SEAM (Gemini's green handoff, baseline a990d79, 120/120 green on Monty):
R304 sealed the tsum value/bound layer — the infinite tsum bounded by the
same constant T as R302's finite cap, and the infinite tail beyond N decaying
geometrically in N. R304's own honest border #3 named this window: the
HEAD+TAIL DECOMPOSITION (∑'_k = ∑_{k<N} + ∑'_j shift(N+j)) needs the
range-partition reindex and is the natural next seam. This window crosses it.

THE SPINE, most irreducible:
* r305_head_add_tail  — THE DECOMPOSITION: for every summable book and every
                        cut N, the whole tsum splits into the counted head and
                        the shifted tail. Name-bet R1
                        (Summable.sum_add_tsum_nat_add — the range-partition
                        reindex, LIVE-verified in the R246 coeffExtract
                        machine on this very vintage) isolated in one line;
                        the orientation bridge (the series writes g (N + j),
                        the Mathlib reindex states g (j + N)) is own-lemma
                        funext + Nat.add_comm — zero further names.
* r305_tsum_split     — the .symm rider, the direction the Phase 3 bridge
                        reads: the whole ON THE LEFT, the split on the right.
* r305_tail_summable  — THE SHIFT IS A BOOK: the tail of a summable book is
                        itself summable. Name-bet R2 (summable_nat_add_iff,
                        LIVE-verified in the R246 powFamily machine) isolated
                        in one line; fallbacks in the receipt.
* r305_head_le / r305_tail_le — what the cut never changes: for a nonneg
                        book the head and the tail each sit under the whole.
                        ZERO name-bets: the tail's sign rides the
                        patch-note-attested le_of_tendsto +
                        HasSum.tendsto_sum_nat + Filter.Eventually.of_forall
                        route (the same triple R304's own R1 fix landed).
* r305_fused_split    — the fused book splits at every cut, under the R301
                        hypothesis list carried VERBATIM (r303_summable_fused
                        consumed at the Summable slot).
* r305_scale_split    — every scale's own book splits at the cut
                        (r303_summable_scale consumed).
* r305_head_mass      — THE HEAD OBEYS THE SAME CAP: the counted part at
                        every cut sits under the same constant T as the whole
                        tsum (r304_mass_tsum consumed through r305_head_le;
                        the unused finite-cap binder dropped by the dash).
* The teeth: r305_N0_tooth (at N = 0 the head is empty and the tail IS the
                        whole — simp, the R304 Monty patch note's own proven
                        form for the 0 + j fold),
                        r305_witness_range_bound + r305_witness_summable
                        (the witness IS a book: the R304 witness cap feeding
                        the LIVE two-arg summable_of_sum_range_le),
                        r305_witness_split (the witness book decomposes at
                        every cut — the window's concrete equality tooth).

HONEST BORDERS (named, never smuggled):
1. The decomposition needs ONLY summability — nonneg is not assumed for the
   split itself; only the head/tail-≤-whole comparisons want it, and they
   carry it as an explicit hypothesis (the house law: never smuggle).
2. ρ < 1 stays load-bearing the R302/R303/R304 way on every hypothesis-list
   theorem (the growth refutation stands behind the whole line).
3. The head's VALUE is not computed — the split is a decomposition, not an
   evaluation; the value layer stays R304's honest border #4.
4. The per-scale TAIL books are summable by r305_tail_summable applied at
   each scale's own book (not restated per-scale — the general theorem at
   g := the scale's book is the honest shape).
ZERO decide, ZERO norm_num, ZERO sorry, the notary inside the namespace,
end HeadTail LAST. Compile card: R1–R10 in HeadTail_R305_receipt.txt.

Wire-up: import YangMills.DualBook.HeadTail after TsumBound in
YangMills/FullComposite.lean; file drops to YangMills/DualBook/HeadTail.lean.
-/
import YangMills.DualBook.TsumBound

/-!
# R305 — the head+tail decomposition
-/

namespace HeadTail

open BlockBridge MultiToll ScaleFusion TailDecay TsumBound

/-! ## Section A — the decomposition itself (each name-bet isolated in one line) -/

/-- THE HEAD+TAIL DECOMPOSITION (name-bet R1: `Summable.sum_add_tsum_nat_add`,
the range-partition reindex R304's honest border #3 named, LIVE-verified in
the R246 coeffExtract machine on this vintage; every fallback spelled in
the receipt). For every summable book and every cut N, the whole tsum
splits into the counted head and the shifted tail. The orientation bridge
is own-lemma funext + Nat.add_comm — zero further names. -/
theorem r305_head_add_tail (g : ℕ → ℝ) (hg : Summable g) (N : ℕ) :
    (∑ k ∈ Finset.range N, g k) + ∑' j, g (N + j) = ∑' k, g k := by
  have h2 : (fun j => g (N + j)) = (fun j => g (j + N)) := by
    apply funext
    intro j
    show g (N + j) = g (j + N)
    rw [Nat.add_comm]
  rw [h2]
  exact hg.sum_add_tsum_nat_add N

/-- THE SPLIT, the direction the bridge reads: the whole book ON THE LEFT
splits at the cut — `∑' k, g k = (∑ k < N, g k) + ∑' j, g (N + j)`. The
.symm rider; no new names, no new bets. -/
theorem r305_tsum_split (g : ℕ → ℝ) (hg : Summable g) (N : ℕ) :
    ∑' k, g k = (∑ k ∈ Finset.range N, g k) + ∑' j, g (N + j) :=
  (r305_head_add_tail g hg N).symm

/-- THE SHIFT IS A BOOK (name-bet R2: `summable_nat_add_iff`,
LIVE-verified in the R246 powFamily machine on this vintage; fallbacks
spelled in the receipt). The tail of a summable book is itself summable —
the door every future tail-layer window walks through. -/
theorem r305_tail_summable (g : ℕ → ℝ) (hg : Summable g) (N : ℕ) :
    Summable (fun j => g (N + j)) := by
  have h2 : (fun j => g (N + j)) = (fun j => g (j + N)) :=
    funext fun j => congrArg g (Nat.add_comm N j)
  rw [h2]
  exact (summable_nat_add_iff N).mpr hg

/-! ## Section B — what the cut never changes (zero name-bets) -/

/-- THE HEAD NEVER EXCEEDS THE WHOLE: for a nonneg book, the counted part
sits under the total — the head is a partial sum of the same tsum it feeds.
The tail's sign rides the patch-note-attested le_of_tendsto route (zero
new names: the same triple R304's own Monty R1 fix landed). -/
theorem r305_head_le (g : ℕ → ℝ) (hg0 : ∀ k, 0 ≤ g k) (hg : Summable g)
    (N : ℕ) :
    ∑ k ∈ Finset.range N, g k ≤ ∑' k, g k := by
  have h0 : 0 ≤ ∑' j, g (N + j) :=
    ge_of_tendsto (r305_tail_summable g hg N).hasSum.tendsto_sum_nat
      (Filter.Eventually.of_forall
        (fun m => Finset.sum_nonneg (fun j _ => hg0 (N + j))))
  rw [← r305_head_add_tail g hg N]
  linarith

/-- THE TAIL NEVER EXCEEDS THE WHOLE: the not-yet-counted part sits under
the total too — both sides of the cut answer to the same book. -/
theorem r305_tail_le (g : ℕ → ℝ) (hg0 : ∀ k, 0 ≤ g k) (hg : Summable g)
    (N : ℕ) :
    ∑' j, g (N + j) ≤ ∑' k, g k := by
  have h0 : 0 ≤ ∑ k ∈ Finset.range N, g k :=
    Finset.sum_nonneg (fun k _ => hg0 k)
  rw [← r305_head_add_tail g hg N]
  linarith

/-! ## Section C — the fused book and every scale split at the cut -/

/-- THE FUSED SPLIT: under the R301 hypothesis list (carried VERBATIM from
the green sources, the ‖·‖ bridge R304's Monty patch note installed), the
fused book splits at every cut N — the Phase 3 analytic bridge consumes
the same-constant layers head and tail, one cut, one total. -/
theorem r305_fused_split (d M : ℕ → ℕ) (c : ℕ → ℕ → ℂ) (L : ℕ → List (ℂ × ℕ))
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
    (N : ℕ) :
    ∑' k, ∑ i ∈ Finset.range n, ‖f i k‖
      = (∑ k ∈ Finset.range N, ∑ i ∈ Finset.range n, ‖f i k‖)
        + ∑' j, ∑ i ∈ Finset.range n, ‖f i (N + j)‖ :=
  r305_tsum_split _ (r303_summable_fused d M c L v f ρ hρ hρlt hroots
    hdist hν hf hpr hnil hmu hρv hM n mstar hm1 hmax) N

/-- THE PER-SCALE SPLIT: every scale's own book splits at the cut — the
tail book of each scale is that scale's alone (r303_summable_scale consumed
at the Summable slot; the singleton comparison R303 sealed now carries
the decomposition too). -/
theorem r305_scale_split (d M : ℕ → ℕ) (c : ℕ → ℕ → ℂ) (L : ℕ → List (ℂ × ℕ))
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
    (i : ℕ) (hi : i < n) (N : ℕ) :
    ∑' k, ‖f i k‖
      = (∑ k ∈ Finset.range N, ‖f i k‖) + ∑' j, ‖f i (N + j)‖ :=
  r305_tsum_split _ (r303_summable_scale d M c L v f ρ hρ hρlt hroots
    hdist hν hf hpr hnil hmu hρv hM n mstar hm1 hmax i hi) N

/-- THE HEAD OBEYS THE SAME CAP: the counted part at every cut sits under
the SAME constant T as the whole tsum (r304_mass_tsum consumed through
r305_head_le — the uniform finite-head bound, the ∃-form Phase 3 reads).
The unused finite-cap binder is dropped by the dash (the obtain-dash law,
zero warnings). -/
theorem r305_head_mass (d M : ℕ → ℕ) (c : ℕ → ℕ → ℂ) (L : ℕ → List (ℂ × ℕ))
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
    ∃ T : ℝ, ∀ N : ℕ,
      ∑ k ∈ Finset.range N, ∑ i ∈ Finset.range n, ‖f i k‖ ≤ T := by
  obtain ⟨T, -, hsum⟩ := r304_mass_tsum d M c L v f ρ hρ hρlt hroots
    hdist hν hf hpr hnil hmu hρv hM n mstar hm1 hmax
  refine ⟨T, fun N => ?_⟩
  exact le_trans
    (r305_head_le (fun k => ∑ i ∈ Finset.range n, ‖f i k‖)
      (fun k => Finset.sum_nonneg (fun i _ => norm_nonneg (f i k)))
      (r303_summable_fused d M c L v f ρ hρ hρlt hroots hdist hν hf hpr
        hnil hmu hρv hM n mstar hm1 hmax) N) hsum

/-! ## Section D — the teeth (all symbolic, no decide) -/

/-- THE N = 0 CUT IS THE IDENTITY: at N = 0 the head is empty and the tail
IS the whole book — verified by `simp` (Nat.add reduces on the right, so
`0 + j` folds to `j`; the equality-teeth law, the exact form the R304 Monty
patch note proved for its own N = 0 tooth). -/
theorem r305_N0_tooth (g : ℕ → ℝ) :
    (∑ k ∈ Finset.range 0, g k) + ∑' j, g (0 + j) = ∑' k, g k := by
  simp

/-- THE WITNESS RANGE BOUND: the fused witness book's finite heads are
uniformly bounded by R304's own witness cap `7 · fac 2 / (1−1/2)³` — the
comparison route R304's witness mass tooth rode, factored as its own lemma
so the summability tooth below can consume it (the own-lemma discipline:
zero new name-bets, every consumed name green on Monty through the R304
patch). -/
theorem r305_witness_range_bound (m : ℕ) :
    ∑ k ∈ Finset.range m, ∑ i ∈ Finset.range 2, ‖w302 i k‖
      ≤ 7 * fac 2 / (1 - 1 / 2) ^ 3 := by
  have hX0 : 0 ≤ 7 * fac 2 / (1 - 1 / 2) ^ 3 :=
    div_nonneg (mul_nonneg (by simp) (fac_nonneg 2))
      (pow_nonneg (by linarith) 3)
  cases m with
  | zero => rw [Finset.range_zero, Finset.sum_empty]; exact hX0
  | succ K' =>
      have hle : ∑ k ∈ Finset.range (K' + 1),
          ∑ i ∈ Finset.range 2, ‖w302 i k‖
          ≤ 7 * psum (fun k => ((k : ℝ) + 1) ^ 2 * (1 / 2) ^ k) K' := by
        calc ∑ k ∈ Finset.range (K' + 1),
              ∑ i ∈ Finset.range 2, ‖w302 i k‖
            ≤ ∑ k ∈ Finset.range (K' + 1),
                7 * (((k : ℝ) + 1) ^ 2 * (1 / 2) ^ k) := by
              apply Finset.sum_le_sum
              intro k _
              have hw := r302_witness_fused k
              calc ∑ i ∈ Finset.range 2, ‖w302 i k‖
                  ≤ 7 * (((k : ℝ) + 1) ^ 2) * (1 / 2) ^ k := hw
                _ = 7 * (((k : ℝ) + 1) ^ 2 * (1 / 2) ^ k) := by ring
          _ = 7 * ∑ k ∈ Finset.range (K' + 1),
                (((k : ℝ) + 1) ^ 2 * (1 / 2) ^ k) :=
                (Finset.mul_sum _ _ _).symm
          _ = 7 * psum (fun k => ((k : ℝ) + 1) ^ 2 * (1 / 2) ^ k) K' :=
                by rw [psum_range]
      have hpg := pow_pgsum_bound (1 / 2) 2 K' (by simp) (by linarith)
      rw [show (2 + 1 : ℕ) = 3 from rfl] at hpg
      have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
      have hpos : 0 < (1 - 1 / 2 : ℝ) ^ 3 := by
        rw [hhalf]; exact pow_pos (by simp) 3
      have hple : psum (fun k => ((k : ℝ) + 1) ^ 2 * (1 / 2) ^ k) K'
          ≤ fac 2 / (1 - 1 / 2) ^ 3 :=
        (le_div_iff₀ hpos).mpr (by rw [mul_comm]; exact hpg)
      calc ∑ k ∈ Finset.range (K' + 1),
            ∑ i ∈ Finset.range 2, ‖w302 i k‖
          ≤ 7 * psum (fun k => ((k : ℝ) + 1) ^ 2 * (1 / 2) ^ k) K' := hle
        _ ≤ 7 * (fac 2 / (1 - 1 / 2) ^ 3) :=
            mul_le_mul_of_nonneg_left hple (by simp)
        _ = 7 * fac 2 / (1 - 1 / 2) ^ 3 := by ring

/-- THE WITNESS IS A BOOK: at R302's witness the fused witness sequence is
summable — the range bound above feeding the LIVE two-arg
`summable_of_sum_range_le` (nonneg + uniformly bounded range-sums; the
exact call-shape R304's Monty patch note attests). -/
theorem r305_witness_summable :
    Summable (fun k => ∑ i ∈ Finset.range 2, ‖w302 i k‖) :=
  summable_of_sum_range_le
    (fun k => Finset.sum_nonneg (fun i _ => norm_nonneg (w302 i k)))
    r305_witness_range_bound

/-- THE WITNESS SPLITS AT EVERY CUT: the fused witness book decomposes
head + tail at every N — the window's concrete equality tooth, exact at the
witness R302 has carried since its own window (one cut, one total, at the
book whose true weight R304's preflight measured at 60 under the cap 112). -/
theorem r305_witness_split (N : ℕ) :
    (∑ k ∈ Finset.range N, ∑ i ∈ Finset.range 2, ‖w302 i k‖)
        + ∑' j, ∑ i ∈ Finset.range 2, ‖w302 i (N + j)‖
      = ∑' k, ∑ i ∈ Finset.range 2, ‖w302 i k‖ :=
  r305_head_add_tail _ r305_witness_summable N

/-! ## Notary — standard axioms only, printed for every theorem -/

#print axioms r305_head_add_tail
#print axioms r305_tsum_split
#print axioms r305_tail_summable
#print axioms r305_head_le
#print axioms r305_tail_le
#print axioms r305_fused_split
#print axioms r305_scale_split
#print axioms r305_head_mass
#print axioms r305_N0_tooth
#print axioms r305_witness_range_bound
#print axioms r305_witness_summable
#print axioms r305_witness_split

end HeadTail
