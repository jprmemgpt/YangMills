/-
R308 — THE LIMIT INTERCHANGE (CauchyLimit_R308.lean, the 273rd-ask window).

THE SEAM (Gemini's green handoff, baseline 773901e, 123/123 green on Monty):
R307 sealed the explicit cut — the closed-form N(ε) that turns a geometric
truncation rate into an address you evaluate. Gemini's named seam for this
window: "uniform-in-scale / Cauchy / limit-interchange control for families
of books (preparing the lattice-to-continuum limit)" — the wrapper on top of
CutFormula so sequences of lattice books pass their bounds cleanly to a
limit. This window seals it in its most irreducible form: the rate is the
whole engine (R307's own law held — no summability, no nonneg), and every
theorem below consumes only the sealed stones plus first principles.

THE SPINE, most irreducible:
* r308_tau_mono — the absorbed geometric is monotone past any rung:
                      N0 ≤ N → τ^N ≤ τ^N0 (the pow_add route, zero new
                      names beyond R307's own pow_le_one family).
* r308_past_cut — THE UNIFORM PAST-CUT CONTROL: under the R307 rate
                      hypothesis, EVERY rung past the closed-form cut N(ε)
                      meets the tolerance — rate → absorb → mono → the
                      geometric cut; the tolerance ε·(1−ρ)^mstar is scaled UP
                      and cancelled once at the end (R306 border #4's law).
* r308_sum_conv — the heads CONVERGE to the tsum: ∀ ε > 0 ∃ N0 ∀ N ≥ N0,
                      |tsum − head_N| < ε, N0 the closed form.
* r308_cauchy — the heads are CAUCHY: at the closed-form cut(ε/2) any two
                      heads differ by less than ε — both errors < ε/2, the
                      triangle through the sum, abs_add + add_lt_add.
* r308_pair_close — TWO BOOKS, ONE PACKAGE: books g and h sharing the
                      uniform rate (same ρ, mstar, D) whose heads at the
                      COMMON cut differ by less than ε/3 have tsums within
                      ε — three priced pieces, the lattice-to-continuum
                      beam's atom.
* r308_head_ptw — pointwise arrival → head convergence at every FIXED cut
                      (finite-range induction, range_succ + sum_insert).
* r308_interchange — THE LIMIT INTERCHANGE (the head theorem): a sequence
                      of books arriving pointwise to a limit book, all
                      under one uniform rate package, has sums arriving to
                      the limit book's sum — the infinite tails never
                      break what the finite cut proves.
* The teeth: r308_witness_conv + r308_witness_cauchy — the R302 witness
                      book through the new theorems, zero new data teeth.

HONEST BORDERS (named, never smuggled):
1. The rate hypothesis is the whole engine — NO summability, NO nonneg: an
   alternating book rides the past-cut control the hour it carries a rate.
2. The family must share ONE rate package (uniform ρ, mstar, D): the price
   of uniformity, named in the statements — pair_close and interchange both
   demand it, and the demand is load-bearing (a book with a farther cut
   would smuggle its unseen past the comparison).
3. The interchange is sequential — the ε-∀ form, not the filter form;
   Phase 3 can wrap filters on top without re-proving a word.
4. (1−ρ)^mstar never divides: tolerances scale UP by multiplication and
   cancel once at the end (the R306/R307 law, held).
5. The torus configuration-count identification stays HELD under R285
   (refute-before-author standing).

ZERO decide, ZERO norm_num, ZERO sorry, the notary inside the namespace,
end CauchyLimit LAST. Compile card: R1-R10 in CauchyLimit_R308_receipt.txt.

Wire-up: import YangMills.DualBook.CauchyLimit after CutFormula in
YangMills/FullComposite.lean (the 124th module); file drops to
YangMills/DualBook/CauchyLimit.lean.
-/
import YangMills.DualBook.CutFormula

/-!
# R308 — the limit interchange
-/

namespace CauchyLimit

open ScaleFusion TailDecay TsumBound HeadTail TruncError CutFormula

/-! ## Section A — the monotone geometric past any rung -/

/-- THE MONO: the absorbed geometric only falls as the rung grows — for
N0 ≤ N the power τ^N sits under τ^N0. The pow_add route, zero name-bets
beyond R307's own family (pow_le_one, pow_nonneg, Nat.add_sub_cancel'). -/
theorem r308_tau_mono (ρ : ℝ) (hρ : 0 < ρ) (hρlt : ρ < 1) (N0 N : ℕ)
    (hN : N0 ≤ N) :
    (r307_tau ρ) ^ N ≤ (r307_tau ρ) ^ N0 := by
  have hτ0 : (0:ℝ) < r307_tau ρ := by
    show (0:ℝ) < (1 + ρ) / 2
    linarith
  have hτ1 : r307_tau ρ ≤ 1 := by
    show (1 + ρ) / 2 ≤ 1
    linarith
  have hsplit : (r307_tau ρ) ^ N = (r307_tau ρ) ^ (N0 + (N - N0)) := by
    rw [Nat.add_sub_cancel' hN]
  have hle : (r307_tau ρ) ^ (N - N0) ≤ 1 :=
    pow_le_one₀ hτ0.le hτ1
  rw [hsplit, pow_add]
  have h1 : (r307_tau ρ) ^ N0 * (r307_tau ρ) ^ (N - N0)
      ≤ (r307_tau ρ) ^ N0 * 1 :=
    mul_le_mul_of_nonneg_left hle (pow_nonneg hτ0.le _)
  rwa [mul_one] at h1

/-! ## Section B — the uniform past-cut control -/

/-- THE UNIFORM PAST-CUT CONTROL: under the R307 rate hypothesis (the
constant D ≥ 0 handed in, the rate at every rung), EVERY rung N past the
closed-form cut N(ε) := ⌈(log(D·K·fac s) − log(ε·(1−ρ)^mstar))/log(1/τ)⌉+1
meets the tolerance — not just the cut itself, the whole ray beyond it.
The chain: the rate at N → the absorption (the polynomial tail factor into
the slower geometric) → the mono (the geometric only falls) → the sealed
geometric cut. The tolerance ε·(1−ρ)^mstar is scaled UP by multiplication
and cancelled once at the very end; NO summability, NO nonneg — the rate is
the whole engine. -/
theorem r308_past_cut (g : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (hρlt : ρ < 1)
    (mstar : ℕ) (D : ℝ) (hD0 : 0 ≤ D)
    (hD : ∀ N : ℕ, (1 - ρ) ^ mstar *
        |∑' k, g k - ∑ k ∈ Finset.range N, g k|
      ≤ D * ρ ^ N * ((N : ℝ) + 1) ^ (mstar - 1) * fac (mstar - 1))
    (ε : ℝ) (hε : 0 < ε) (N : ℕ)
    (hN : (Nat.ceil ((Real.log (D * r307_K ρ (mstar - 1) * fac (mstar - 1))
        - Real.log (ε * (1 - ρ) ^ mstar)) / Real.log (1 / r307_tau ρ)) + 1) ≤ N) :
    |∑' k, g k - ∑ k ∈ Finset.range N, g k| < ε := by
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
  have habs := r307_absorb ρ hρ hρlt (mstar - 1) N
  have hmono := r308_tau_mono ρ hρ hρlt
    (Nat.ceil ((Real.log (D * r307_K ρ (mstar - 1) * fac (mstar - 1))
      - Real.log (ε * (1 - ρ) ^ mstar)) / Real.log (1 / r307_tau ρ)) + 1) N hN
  have hrate := hD N
  have hfinal : (1 - ρ) ^ mstar *
      |∑' k, g k - ∑ k ∈ Finset.range N, g k|
      < (1 - ρ) ^ mstar * ε := by
    calc (1 - ρ) ^ mstar * |∑' k, g k - ∑ k ∈ Finset.range N, g k|
        ≤ D * ρ ^ N * ((N : ℝ) + 1) ^ (mstar - 1) * fac (mstar - 1) := hrate
      _ = D * fac (mstar - 1) * (((N : ℝ) + 1) ^ (mstar - 1) * ρ ^ N) := by ring
      _ ≤ D * fac (mstar - 1) * (r307_K ρ (mstar - 1) * (r307_tau ρ) ^ N) :=
            mul_le_mul_of_nonneg_left habs (mul_nonneg hD0 hfac0)
      _ ≤ D * fac (mstar - 1) * (r307_K ρ (mstar - 1) * (r307_tau ρ)
            ^ (Nat.ceil ((Real.log (D * r307_K ρ (mstar - 1) * fac (mstar - 1))
              - Real.log (ε * (1 - ρ) ^ mstar)) / Real.log (1 / r307_tau ρ)) + 1)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmono hK0)
              (mul_nonneg hD0 hfac0)
      _ = D * r307_K ρ (mstar - 1) * fac (mstar - 1) * (r307_tau ρ)
            ^ (Nat.ceil ((Real.log (D * r307_K ρ (mstar - 1) * fac (mstar - 1))
              - Real.log (ε * (1 - ρ) ^ mstar)) / Real.log (1 / r307_tau ρ)) + 1) := by ring
      _ < ε * (1 - ρ) ^ mstar := hB
      _ = (1 - ρ) ^ mstar * ε := by ring
  exact lt_of_mul_lt_mul_left hfinal (pow_nonneg (by linarith) mstar)

/-- THE CONVERGENCE: the heads CONVERGE to the tsum — for every tolerance
there is a closed-form rung past which every head is within ε. The ∃-shape
Phase 3 reads: the truncated sums tend to the infinite sum, uniformly on
the ray, with the cut computed once from the rate's own letters. -/
theorem r308_sum_conv (g : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (hρlt : ρ < 1)
    (mstar : ℕ) (D : ℝ) (hD0 : 0 ≤ D)
    (hD : ∀ N : ℕ, (1 - ρ) ^ mstar *
        |∑' k, g k - ∑ k ∈ Finset.range N, g k|
      ≤ D * ρ ^ N * ((N : ℝ) + 1) ^ (mstar - 1) * fac (mstar - 1)) :
    ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ,
      ∀ N : ℕ, N0 ≤ N → |∑' k, g k - ∑ k ∈ Finset.range N, g k| < ε := by
  intro ε hε
  refine ⟨Nat.ceil ((Real.log (D * r307_K ρ (mstar - 1) * fac (mstar - 1))
      - Real.log (ε * (1 - ρ) ^ mstar)) / Real.log (1 / r307_tau ρ)) + 1,
    fun N hN => ?_⟩
  exact r308_past_cut g ρ hρ hρlt mstar D hD0 hD ε hε N hN

/-! ## Section C — the Cauchy core and the pair beam -/

/-- THE CAUCHY CORE: the heads are Cauchy — past the closed-form cut
computed at ε/2, any two heads differ by less than ε. Both errors are
under ε/2 by the past-cut control; the triangle goes through the sum
(abs_add + add_lt_add, zero new names). The doubled tolerance rides the
formula's own letters; (1−ρ)^mstar never divides. -/
theorem r308_cauchy (g : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (hρlt : ρ < 1)
    (mstar : ℕ) (D : ℝ) (hD0 : 0 ≤ D)
    (hD : ∀ N : ℕ, (1 - ρ) ^ mstar *
        |∑' k, g k - ∑ k ∈ Finset.range N, g k|
      ≤ D * ρ ^ N * ((N : ℝ) + 1) ^ (mstar - 1) * fac (mstar - 1))
    (ε : ℝ) (hε : 0 < ε) (m N : ℕ)
    (hm : (Nat.ceil ((Real.log (D * r307_K ρ (mstar - 1) * fac (mstar - 1))
        - Real.log ((ε / 2) * (1 - ρ) ^ mstar)) / Real.log (1 / r307_tau ρ)) + 1) ≤ m)
    (hN : (Nat.ceil ((Real.log (D * r307_K ρ (mstar - 1) * fac (mstar - 1))
        - Real.log ((ε / 2) * (1 - ρ) ^ mstar)) / Real.log (1 / r307_tau ρ)) + 1) ≤ N) :
    |∑ k ∈ Finset.range m, g k - ∑ k ∈ Finset.range N, g k| < ε := by
  have h2pos : (0:ℝ) < 2 := by linarith
  have hε2 : 0 < ε / 2 := div_pos hε h2pos
  have h1 := r308_past_cut g ρ hρ hρlt mstar D hD0 hD (ε / 2) hε2 m hm
  have h2 := r308_past_cut g ρ hρ hρlt mstar D hD0 hD (ε / 2) hε2 N hN
  rw [abs_sub_comm] at h1
  have hcomb : ∑ k ∈ Finset.range m, g k - ∑ k ∈ Finset.range N, g k
      = (∑ k ∈ Finset.range m, g k - ∑' k, g k)
        + (∑' k, g k - ∑ k ∈ Finset.range N, g k) := by ring
  rw [hcomb]
  have h3 := abs_add_le (∑ k ∈ Finset.range m, g k - ∑' k, g k)
    (∑' k, g k - ∑ k ∈ Finset.range N, g k)
  linarith

/-- THE PAIR BEAM: TWO BOOKS, ONE PACKAGE. Books g and h sharing the
uniform rate (the same ρ, mstar, D — the price of uniformity, named in the
statements) whose heads at the COMMON closed-form cut differ by less than
ε/3 have tsums within ε — the difference of the two sums is at most three
priced pieces (g's tail, the heads' own difference, h's tail), and all
three fall under the word at the same rung. This is the lattice-to-
continuum beam's atom: to compare two infinities, compare two finite heads
at the common rung; the tails are already paid. -/
theorem r308_pair_close (g hbook : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (hρlt : ρ < 1)
    (mstar : ℕ) (D : ℝ) (hD0 : 0 ≤ D)
    (hDg : ∀ N : ℕ, (1 - ρ) ^ mstar *
        |∑' k, g k - ∑ k ∈ Finset.range N, g k|
      ≤ D * ρ ^ N * ((N : ℝ) + 1) ^ (mstar - 1) * fac (mstar - 1))
    (hDh : ∀ N : ℕ, (1 - ρ) ^ mstar *
        |∑' k, hbook k - ∑ k ∈ Finset.range N, hbook k|
      ≤ D * ρ ^ N * ((N : ℝ) + 1) ^ (mstar - 1) * fac (mstar - 1))
    (ε : ℝ) (hε : 0 < ε) (N : ℕ)
    (hclose : |∑ k ∈ Finset.range N, g k - ∑ k ∈ Finset.range N, hbook k| < ε / 3)
    (hN : (Nat.ceil ((Real.log (D * r307_K ρ (mstar - 1) * fac (mstar - 1))
        - Real.log ((ε / 3) * (1 - ρ) ^ mstar)) / Real.log (1 / r307_tau ρ)) + 1) ≤ N) :
    |∑' k, g k - ∑' k, hbook k| < ε := by
  have h3pos : (0:ℝ) < 3 := by linarith
  have hε3 : 0 < ε / 3 := div_pos hε h3pos
  have h1 := r308_past_cut g ρ hρ hρlt mstar D hD0 hDg (ε / 3) hε3 N hN
  have h2 := r308_past_cut hbook ρ hρ hρlt mstar D hD0 hDh (ε / 3) hε3 N hN
  rw [abs_sub_comm] at h2
  have hcomb : ∑' k, g k - ∑' k, hbook k
      = (∑' k, g k - ∑ k ∈ Finset.range N, g k)
        + (∑ k ∈ Finset.range N, g k - ∑ k ∈ Finset.range N, hbook k)
        + (∑ k ∈ Finset.range N, hbook k - ∑' k, hbook k) := by ring
  rw [hcomb]
  have habs3 : |((∑' k, g k - ∑ k ∈ Finset.range N, g k)
        + (∑ k ∈ Finset.range N, g k - ∑ k ∈ Finset.range N, hbook k))
      + (∑ k ∈ Finset.range N, hbook k - ∑' k, hbook k)|
      ≤ |(∑' k, g k - ∑ k ∈ Finset.range N, g k)
        + (∑ k ∈ Finset.range N, g k - ∑ k ∈ Finset.range N, hbook k)|
        + |∑ k ∈ Finset.range N, hbook k - ∑' k, hbook k| :=
    abs_add_le _ _
  have habs2 : |(∑' k, g k - ∑ k ∈ Finset.range N, g k)
        + (∑ k ∈ Finset.range N, g k - ∑ k ∈ Finset.range N, hbook k)|
      ≤ |∑' k, g k - ∑ k ∈ Finset.range N, g k|
        + |∑ k ∈ Finset.range N, g k - ∑ k ∈ Finset.range N, hbook k| :=
    abs_add_le _ _
  have h3 : |((∑' k, g k - ∑ k ∈ Finset.range N, g k)
        + (∑ k ∈ Finset.range N, g k - ∑ k ∈ Finset.range N, hbook k))
      + (∑ k ∈ Finset.range N, hbook k - ∑' k, hbook k)|
      < ε / 3 + ε / 3 + ε / 3 :=
    lt_of_le_of_lt (habs3.trans (add_le_add habs2 (le_refl _)))
      (add_lt_add (add_lt_add h1 hclose) h2)
  have h4 : (ε / 3 + ε / 3 + ε / 3) = ε := by ring
  rwa [h4] at h3

/-! ## Section D — the limit interchange -/

/-- POINTWISE ARRIVAL → HEAD CONVERGENCE AT EVERY FIXED CUT: if the books
f j arrive to g pointwise (the ε-∀ form), then at every fixed rung N the
heads arrive too — a finite-range induction: each new letter of the head
contributes one pointwise piece, both under δ/2, the triangle closes.
The J is the max of finitely many pointwise witnesses — the finiteness of
the cut is what makes the interchange possible at all. -/
theorem r308_head_ptw (f : ℕ → ℕ → ℝ) (g : ℕ → ℝ)
    (hptw : ∀ k : ℕ, ∀ δ : ℝ, 0 < δ → ∃ J : ℕ,
      ∀ j : ℕ, J ≤ j → |f j k - g k| < δ)
    (N : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
      |∑ k ∈ Finset.range N, f j k - ∑ k ∈ Finset.range N, g k| < δ := by
  induction N generalizing δ with
  | zero =>
      refine ⟨0, fun _ _ => ?_⟩
      simpa using hδ
  | succ N ih =>
      have hδ2 : 0 < δ / 2 := div_pos hδ (by linarith)
      obtain ⟨J1, hJ1⟩ := ih (δ / 2) hδ2
      obtain ⟨J2, hJ2⟩ := hptw N (δ / 2) hδ2
      refine ⟨max J1 J2, fun j hj => ?_⟩
      have hj1 : J1 ≤ j := le_trans (le_max_left J1 J2) hj
      have hj2 : J2 ≤ j := le_trans (le_max_right J1 J2) hj
      have hs1 := hJ1 j hj1
      have hs2 := hJ2 j hj2
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hcomb : (∑ k ∈ Finset.range N, f j k + f j N)
          - (∑ k ∈ Finset.range N, g k + g N)
          = (f j N - g N)
            + (∑ k ∈ Finset.range N, f j k - ∑ k ∈ Finset.range N, g k) := by ring
      rw [hcomb]
      have h3 := abs_add_le (f j N - g N)
        (∑ k ∈ Finset.range N, f j k - ∑ k ∈ Finset.range N, g k)
      linarith

/-- THE LIMIT INTERCHANGE — the head theorem. A sequence of books f j
arriving pointwise to a limit book g, all under ONE uniform rate package
(the same ρ, mstar, D — the price of uniformity), has sums arriving to the
limit book's sum: |tsum g − tsum (f j)| < ε for all j past a computed
witness. The proof is three priced pieces at the common cut N(ε/3): the
limit book's tail (the past-cut control), the heads' own difference (the
finite-cut arrival, r308_head_ptw), and the j-th book's tail (the past-cut
control again) — the infinite tails never break what the finite cut
proves. This is the lattice-to-continuum door: to compare two infinities,
compare two finite heads at the common rung. -/
theorem r308_interchange (f : ℕ → ℕ → ℝ) (g : ℕ → ℝ) (ρ : ℝ)
    (hρ : 0 < ρ) (hρlt : ρ < 1)
    (mstar : ℕ) (D : ℝ) (hD0 : 0 ≤ D)
    (hDf : ∀ j N : ℕ, (1 - ρ) ^ mstar *
        |∑' k, f j k - ∑ k ∈ Finset.range N, f j k|
      ≤ D * ρ ^ N * ((N : ℝ) + 1) ^ (mstar - 1) * fac (mstar - 1))
    (hDg : ∀ N : ℕ, (1 - ρ) ^ mstar *
        |∑' k, g k - ∑ k ∈ Finset.range N, g k|
      ≤ D * ρ ^ N * ((N : ℝ) + 1) ^ (mstar - 1) * fac (mstar - 1))
    (hptw : ∀ k : ℕ, ∀ δ : ℝ, 0 < δ → ∃ J : ℕ,
      ∀ j : ℕ, J ≤ j → |f j k - g k| < δ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ J : ℕ, ∀ j : ℕ, J ≤ j → |∑' k, g k - ∑' k, f j k| < ε := by
  have h3pos : (0:ℝ) < 3 := by linarith
  have hε3 : 0 < ε / 3 := div_pos hε h3pos
  obtain ⟨J, hJ⟩ := r308_head_ptw f g hptw
    (Nat.ceil ((Real.log (D * r307_K ρ (mstar - 1) * fac (mstar - 1))
      - Real.log ((ε / 3) * (1 - ρ) ^ mstar)) / Real.log (1 / r307_tau ρ)) + 1)
    (ε / 3) hε3
  refine ⟨J, fun j hj => ?_⟩
  have hclose := hJ j hj
  rw [abs_sub_comm] at hclose
  exact r308_pair_close g (f j) ρ hρ hρlt mstar D hD0 hDg (hDf j) ε hε _ hclose (le_refl _)

/-! ## Section E — the teeth (all symbolic, no decide) -/

/-- THE WITNESS CONVERGENCE TOOTH: at R302's witness (D = 7, ρ = 1/2,
mstar = 3 — the witness's own (1−ρ)³ convention) every rung past the
closed-form cut meets the tolerance — r306_witness_trunc consumed through
the past-cut control, ZERO new names. -/
theorem r308_witness_conv (ε : ℝ) (hε : 0 < ε) (N : ℕ)
    (hN : (Nat.ceil ((Real.log (7 * r307_K (1 / 2) 2 * fac 2)
        - Real.log (ε * (1 - 1 / 2 : ℝ) ^ 3))
        / Real.log (1 / r307_tau (1 / 2))) + 1) ≤ N) :
    |∑' k, ∑ i ∈ Finset.range 2, ‖w302 i k‖
      - ∑ k ∈ Finset.range N, ∑ i ∈ Finset.range 2, ‖w302 i k‖| < ε :=
  r308_past_cut (fun k => ∑ i ∈ Finset.range 2, ‖w302 i k‖) (1 / 2)
    (by simp) (by linarith) 3 7 (by simp) r306_witness_trunc ε hε N hN

/-- THE WITNESS CAUCHY TOOTH: the witness book's heads are Cauchy at the
closed-form cut(ε/2) — r308_cauchy consumed at the witness package, ZERO
new names. -/
theorem r308_witness_cauchy (ε : ℝ) (hε : 0 < ε) (m N : ℕ)
    (hm : (Nat.ceil ((Real.log (7 * r307_K (1 / 2) 2 * fac 2)
        - Real.log ((ε / 2) * (1 - 1 / 2 : ℝ) ^ 3))
        / Real.log (1 / r307_tau (1 / 2))) + 1) ≤ m)
    (hN : (Nat.ceil ((Real.log (7 * r307_K (1 / 2) 2 * fac 2)
        - Real.log ((ε / 2) * (1 - 1 / 2 : ℝ) ^ 3))
        / Real.log (1 / r307_tau (1 / 2))) + 1) ≤ N) :
    |∑ k ∈ Finset.range m, ∑ i ∈ Finset.range 2, ‖w302 i k‖
      - ∑ k ∈ Finset.range N, ∑ i ∈ Finset.range 2, ‖w302 i k‖| < ε :=
  r308_cauchy (fun k => ∑ i ∈ Finset.range 2, ‖w302 i k‖) (1 / 2)
    (by simp) (by linarith) 3 7 (by simp) r306_witness_trunc ε hε m N hm hN

/-! ## Notary — standard axioms only, printed for every theorem -/

#print axioms r308_tau_mono
#print axioms r308_past_cut
#print axioms r308_sum_conv
#print axioms r308_cauchy
#print axioms r308_pair_close
#print axioms r308_head_ptw
#print axioms r308_interchange
#print axioms r308_witness_conv
#print axioms r308_witness_cauchy

end CauchyLimit
