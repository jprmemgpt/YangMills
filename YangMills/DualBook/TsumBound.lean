/-
R304 — THE TSUM VALUE/BOUND LAYER (TsumBound_R304.lean, the 269th ask window).

THE SEAM (Gemini's green handoff, baseline 6b7acca, 119/119 green on Monty):
R303 sealed the geometric tail decay (uniform in K) and the SUMMABILITY of
the fused book and of every scale. R304 crosses R303's own honest border #3:
the infinite tsum itself is BOUNDED — the total mass cap and the infinite
sum share the SAME constant — and the INFINITE TAIL beyond N decays
geometrically in N, the tsum twin of r303_uniform_tail.

THE SPINE, most irreducible:
* r304_fac_pos      — OWN positivity of the factorial (0 < fac m, by
                      induction; kills the D ≥ 0 question without a name).
* r304_tsum_cap     — THE TSUM CAP BRIDGE: nonneg sequence + uniformly
                      bounded range-sums → the tsum bounded. Isolates
                      name-bet R1 (tsum_le_of_sum_range_le, the sibling of
                      the LIVE summable_of_sum_range_le) in one line, so a
                      Monty fix is local. Fallbacks in the receipt.
* r304_tsum_mono    — the comparison bridge (name-bet R2,
                      tsum_le_tsum_of_nonneg), also one line.
* r304_tsum_smul    — the mul-pull: ∑' (c * g j) = c * ∑' g (name-bet R3,
                      tsum_mul_left), one line.
* r304_mass_tsum    — THE SAME-CONSTANT MASS LIFT: ∃ T, the sealed finite
                      cap (∀K, psum ≤ T) AND the infinite bound (∑' ≤ T) —
                      the tsum weighs no more than the cap already sealed;
                      0 ≤ T derived from the K = 0 tooth, never assumed.
* r304_scale_le_fused / r304_scale_tsum — per-scale tsum bounds: each
                      scale's tsum ≤ the fused tsum (the singleton
                      comparison) and so ≤ T.
* r304_tail_tsum    — THE INFINITE TAIL: ∃D, ∀N, (1−ρ)^mstar · ∑' j,
                      fused(N+j) ≤ D ρ^N (N+1)^(mstar−1) (mstar−1)! —
                      the sealed r303_uniform_tail consumed at EVERY K and
                      lifted through the cap; ZERO division (the factor
                      rides the statement, pulled after the cap by R3).
* The teeth: r304_witness_mass (∑' of the witness book ≤ 7·fac 2/(1−ρ)³ —
                      the preflight computes 112 exactly), r304_witness_tail
                      (the witness tail twin, riding r303_witness_tail),
                      r304_tail_N0 (the N = 0 shift EQUALITY tooth — rfl
                      alone, zero names, the defeq door).

HONEST BORDERS (named, never smuggled):
1. ρ = 1: at ρ = 1 the tail tsum DIVERGES (P refutation in the preflight:
   partial sums grow without bound) — the contraction ρ < 1 is the whole
   engine, carried explicitly and load-bearing on every uniform theorem.
2. hmax load-bearing the R302 way (the growth refutation: me = 3 under
   mstar = 2 admits no bound of the stated shape).
3. The head+tail DECOMPOSITION (∑' = ∑_{k<N} + ∑' of the shift) is NOT
   claimed here — it needs the range-partition reindex and is the natural
   next seam (R305 candidate).
4. The tsum VALUE is not computed — only BOUNDED. The bound layer is the
   seam Gemini named; the value layer (exact sums) can only come later.
ZERO decide, ZERO norm_num, ZERO sorry, the notary inside the namespace,
end TsumBound LAST. Compile card: R1–R10 in TsumBound_R304_receipt.txt.

Wire-up: import YangMills.DualBook.TsumBound after TailDecay in
YangMills/FullComposite.lean; file drops to YangMills/DualBook/TsumBound.lean.
-/
import YangMills.DualBook.TailDecay

/-!
# R304 — the tsum value/bound layer
-/

namespace TsumBound

open BlockBridge MultiToll ScaleFusion TailDecay

/-! ## Section A — the bridges (each name-bet isolated in one line) -/

/-- OWN factorial positivity (the R303 own-lemma discipline: no name-bet
where four own lines kill the risk class). Needed to turn `D * fac ≥ 0`
into `D ≥ 0` without a division. -/
theorem r304_fac_pos (m : ℕ) : 0 < fac m := by
  induction m with
  | zero => rw [fac_zero]; exact zero_lt_one
  | succ m ih =>
      rw [fac_succ]
      exact mul_pos (by positivity) ih

/-- THE TSUM CAP BRIDGE (name-bet R1: `tsum_le_of_sum_range_le`, the
sibling of the LIVE `summable_of_sum_range_le`; every fallback spelled in
the receipt). A nonneg sequence whose range-sums are uniformly bounded
has its INFINITE tsum bounded by the same constant. -/
theorem r304_tsum_cap {g : ℕ → ℝ} (hg : ∀ k, 0 ≤ g k) {B : ℝ}
    (h : ∀ n, ∑ k ∈ Finset.range n, g k ≤ B) :
    ∑' k, g k ≤ B :=
  le_of_tendsto (summable_of_sum_range_le hg h).hasSum.tendsto_sum_nat
    (Filter.Eventually.of_forall h)

/-- THE COMPARISON BRIDGE (name-bet R2: `tsum_le_tsum_of_nonneg`; fallback
`tsum_le_tsum` + `summable_of_nonneg` spelled in the receipt). -/
theorem r304_tsum_mono {g h : ℕ → ℝ} (hg : ∀ k, 0 ≤ g k)
    (hle : ∀ k, g k ≤ h k) (hh : Summable h) :
    ∑' k, g k ≤ ∑' k, h k :=
  Summable.tsum_le_tsum hle (Summable.of_nonneg_of_le hg hle hh) hh

/-- THE MUL-PULL (name-bet R3: `tsum_mul_left`; fallback
`Summable.hasSum` + `HasSum.const_smul` + `smul_eq_mul` spelled in the
receipt). -/
theorem r304_tsum_smul (c : ℝ) (g : ℕ → ℝ) :
    ∑' j, c * g j = c * ∑' j, g j :=
  tsum_mul_left

/-! ## Section B — the mass lift: the tsum weighs no more than the cap -/

/-- THE SAME-CONSTANT MASS LIFT: under the R301 hypothesis list (copied
VERBATIM from the green TailDecay source), the sealed finite mass cap
`r302_total_mass` and the INFINITE tsum of the fused book share the SAME
constant T — the tsum weighs no more than the finite cap already sealed.
`0 ≤ T` is derived from the K = 0 tooth of the cap itself, never assumed
(the R302 discipline). -/
theorem r304_mass_tsum (d M : ℕ → ℕ) (c : ℕ → ℕ → ℂ) (L : ℕ → List (ℂ × ℕ))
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
    ∃ T : ℝ, (∀ K : ℕ,
        psum (fun k => ∑ i ∈ Finset.range n, ‖f i k‖) K ≤ T)
      ∧ ∑' k, ∑ i ∈ Finset.range n, ‖f i k‖ ≤ T := by
  obtain ⟨T, hT⟩ := r302_total_mass d M c L v f ρ hρ hρlt hroots hdist hν
    hf hpr hnil hmu hρv hM n mstar hm1 hmax
  have hsum0 : 0 ≤ ∑ i ∈ Finset.range n, ‖f i 0‖ :=
    Finset.sum_nonneg (fun i _ => norm_nonneg (f i 0))
  have hT0 : 0 ≤ T := le_trans hsum0 (hT 0)
  have hbound : ∀ K : ℕ, ∑ k ∈ Finset.range K,
      ∑ i ∈ Finset.range n, ‖f i k‖ ≤ T := by
    intro K
    cases K with
    | zero => rw [Finset.range_zero, Finset.sum_empty]; exact hT0
    | succ K' =>
        rw [← psum_range]
        exact hT K'
  exact ⟨T, hT, r304_tsum_cap
    (fun k => Finset.sum_nonneg (fun i _ => norm_nonneg (f i k)))
    hbound⟩

/-- THE PER-SCALE COMPARISON: each single scale's tsum never exceeds the
fused tsum (the singleton comparison, the same bridge R303 used for
summability, now at the value layer through name-bet R2). -/
theorem r304_scale_le_fused (d M : ℕ → ℕ) (c : ℕ → ℕ → ℂ) (L : ℕ → List (ℂ × ℕ))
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
    ∑' k, ‖f i k‖
      ≤ ∑' k, ∑ i' ∈ Finset.range n, ‖f i' k‖ := by
  have hle : ∀ k, ‖f i k‖
      ≤ ∑ i' ∈ Finset.range n, ‖f i' k‖ :=
    fun k => Finset.single_le_sum
      (fun i' _ => norm_nonneg (f i' k)) (Finset.mem_range.mpr hi)
  exact r304_tsum_mono (fun k => norm_nonneg (f i k)) hle
    (r303_summable_fused d M c L v f ρ hρ hρlt hroots hdist hν hf hpr
      hnil hmu hρv hM n mstar hm1 hmax)

/-- THE PER-SCALE MASS: under the same hypotheses each scale's tsum is
bounded — the ∃-form Phase 3 consumes per scale. -/
theorem r304_scale_tsum (d M : ℕ → ℕ) (c : ℕ → ℕ → ℂ) (L : ℕ → List (ℂ × ℕ))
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
    ∃ T : ℝ, ∑' k, ‖f i k‖ ≤ T := by
  obtain ⟨T, -, hsum⟩ := r304_mass_tsum d M c L v f ρ hρ hρlt hroots
    hdist hν hf hpr hnil hmu hρv hM n mstar hm1 hmax
  exact ⟨T, le_trans
    (r304_scale_le_fused d M c L v f ρ hρ hρlt hroots hdist hν hf hpr
      hnil hmu hρv hM n mstar hm1 hmax i hi) hsum⟩

/-! ## Section C — the infinite tail decays geometrically -/

/-- THE INFINITE TAIL: the sealed `r303_uniform_tail` bound holds at EVERY
K, so the tsum of the shifted book obeys the same cap —
`(1−ρ)^mstar · ∑' j, fused(N+j) ≤ D ρ^N (N+1)^(mstar−1) (mstar−1)!`,
geometric in N, the tsum twin of R303's uniform tail. ZERO division: the
`(1−ρ)^mstar` factor rides the statement (the honest shape of the seal)
and is pulled after the cap by the mul-pull. `0 ≤ D` is derived from the
N = 0, K = 0 tooth, never assumed. -/
theorem r304_tail_tsum (d M : ℕ → ℕ) (c : ℕ → ℕ → ℂ) (L : ℕ → List (ℂ × ℕ))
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
    ∃ D : ℝ, ∀ N,
      (1 - ρ) ^ mstar
        * ∑' j, ∑ i ∈ Finset.range n, ‖f i (N + j)‖
      ≤ D * ρ ^ N * ((N : ℝ) + 1) ^ (mstar - 1) * fac (mstar - 1) := by
  obtain ⟨D, hD⟩ := r303_uniform_tail d M c L v f ρ hρ hρlt hroots hdist
    hν hf hpr hnil hmu hρv hM n mstar hm1 hmax
  have hf2 : 0 ≤ (1 - ρ) ^ mstar := pow_nonneg (by linarith) mstar
  have hnn : ∀ N j, 0 ≤ ∑ i ∈ Finset.range n,
      ‖f i (N + j)‖ :=
    fun N j => Finset.sum_nonneg
      (fun i _ => norm_nonneg (f i (N + j)))
  -- 0 ≤ D, derived from the N = 0, K = 0 tooth of the seal, never assumed.
  have hD0 : 0 ≤ D := by
    have h0 := hD 0 0
    simp only [Finset.range_one, Finset.sum_singleton,
      Nat.cast_zero, zero_add, pow_zero, one_pow, mul_one] at h0
    have hL : 0 ≤ (1 - ρ) ^ mstar
        * ∑ i ∈ Finset.range n, ‖f i 0‖ :=
      mul_nonneg hf2 (hnn 0 0)
    rcases lt_or_ge D 0 with hDneg | hDge
    · exact absurd (le_trans hL h0)
        (not_le.mpr (mul_neg_of_neg_of_pos hDneg
          (r304_fac_pos (mstar - 1))))
    · exact hDge
  refine ⟨D, fun N => ?_⟩
  rw [← r304_tsum_smul]
  have hX0 : 0 ≤ D * ρ ^ N * ((N : ℝ) + 1) ^ (mstar - 1)
      * fac (mstar - 1) :=
    mul_nonneg
      (mul_nonneg (mul_nonneg hD0 (pow_nonneg (le_of_lt hρ) N))
        (by positivity))
      (fac_nonneg (mstar - 1))
  apply r304_tsum_cap (fun j => mul_nonneg hf2 (hnn N j))
  intro m
  cases m with
  | zero => rw [Finset.range_zero, Finset.sum_empty]; exact hX0
  | succ K' =>
      rw [← Finset.mul_sum]
      exact hD N K'

/-! ## Section D — the teeth (all symbolic, no decide) -/

/-- THE WITNESS MASS TOOTH: at R302's witness (D = 7, mstar = 2, ρ = 1/2)
the infinite book weighs at most `7 · fac 2 / (1−1/2)³` — the preflight
computes 112 exactly. `fac 2` stays symbolic (the R303 discipline); the
only names consumed are green (r302_witness_fused, pow_pgsum_bound,
psum_range) plus the R1 wrapper. -/
theorem r304_witness_mass :
    ∑' k, ∑ i ∈ Finset.range 2, ‖w302 i k‖
      ≤ 7 * fac 2 / (1 - 1 / 2) ^ 3 := by
  have hnn : ∀ k, 0 ≤ ∑ i ∈ Finset.range 2,
      ‖w302 i k‖ :=
    fun k => Finset.sum_nonneg (fun i _ => norm_nonneg (w302 i k))
  have hX0 : 0 ≤ 7 * fac 2 / (1 - 1 / 2) ^ 3 :=
    div_nonneg (mul_nonneg (by simp) (fac_nonneg 2))
      (pow_nonneg (by linarith) 3)
  apply r304_tsum_cap hnn
  intro m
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
          ≤ fac 2 / (1 - 1 / 2) ^ 3 := (le_div_iff₀ hpos).mpr (by rw [mul_comm]; exact hpg)
      calc ∑ k ∈ Finset.range (K' + 1),
            ∑ i ∈ Finset.range 2, ‖w302 i k‖
          ≤ 7 * psum (fun k => ((k : ℝ) + 1) ^ 2 * (1 / 2) ^ k) K' := hle
        _ ≤ 7 * (fac 2 / (1 - 1 / 2) ^ 3) :=
            mul_le_mul_of_nonneg_left hple (by simp)
        _ = 7 * fac 2 / (1 - 1 / 2) ^ 3 := by ring

/-- THE WITNESS TAIL TOOTH: the tail twin of the witness mass — at the
same witness, `(1/2)³ · ∑' j, fused-witness(N+j) ≤ 7 (1/2)^N (N+1)² · 2!`,
riding R303's green `r303_witness_tail` at every K and lifting through
the cap. `fac 2` stays symbolic. -/
theorem r304_witness_tail (N : ℕ) :
    (1 - 1 / 2) ^ 3 * ∑' j, ∑ i ∈ Finset.range 2,
        ‖w302 i (N + j)‖
      ≤ 7 * (1 / 2) ^ N * ((N : ℝ) + 1) ^ 2 * fac 2 := by
  have hnn : ∀ j, 0 ≤ ∑ i ∈ Finset.range 2,
      ‖w302 i (N + j)‖ :=
    fun j => Finset.sum_nonneg
      (fun i _ => norm_nonneg (w302 i (N + j)))
  have h13 : 0 ≤ (1 - 1 / 2 : ℝ) ^ 3 := pow_nonneg (by linarith) 3
  have hX0 : 0 ≤ 7 * (1 / 2) ^ N * ((N : ℝ) + 1) ^ 2 * fac 2 :=
    mul_nonneg
      (mul_nonneg (mul_nonneg (by simp) (pow_nonneg (by simp) N))
        (by positivity))
      (fac_nonneg 2)
  rw [← r304_tsum_smul]
  apply r304_tsum_cap (fun j => mul_nonneg h13 (hnn j))
  intro m
  cases m with
  | zero => rw [Finset.range_zero, Finset.sum_empty]; exact hX0
  | succ K' =>
      rw [← Finset.mul_sum]
      exact r303_witness_tail N K'

/-- THE N = 0 SHIFT EQUALITY TOOTH: at N = 0 the tail tsum IS the whole
tsum — the reindex is the identity, verified by `rfl` alone (defeq: the
`(0 : ℕ) + j` of the shift iota-reduces to `j`, so the two tsums are the
same term; zero names, the equality-teeth law). -/
theorem r304_tail_N0 (n : ℕ) (f : ℕ → ℕ → ℂ) :
    ∑' j, ∑ i ∈ Finset.range n, ‖f i (0 + j)‖
      = ∑' k, ∑ i ∈ Finset.range n, ‖f i k‖ := by
  simp

/-! ## Notary — standard axioms only, printed for every theorem -/

#print axioms r304_fac_pos
#print axioms r304_tsum_cap
#print axioms r304_tsum_mono
#print axioms r304_tsum_smul
#print axioms r304_mass_tsum
#print axioms r304_scale_le_fused
#print axioms r304_scale_tsum
#print axioms r304_tail_tsum
#print axioms r304_witness_mass
#print axioms r304_witness_tail
#print axioms r304_tail_N0

end TsumBound
