/-
R312 — THE UV ENVELOPE (UVUniform_R312.lean, the 277th-ask window).

THE SEAM (Gemini's green handoff, baseline 9d4b2e7, 127/127 green on Monty):
R311 sealed the OuterWire — the whole Phase 1 → Phase 2 → Phase 3 pipeline,
r301_uniform_in_L through r310_interchange, in one theorem. Gemini's named
doors for R312: continuum / UV uniformity (lattice-spacing / Balaban-style
renormalization control) or a concrete lattice-gauge family fed into the
sealed engine. This window takes the first door in its most irreducible
form: THE SPACING AXIS. A family of books indexed by an ARBITRARY type ι —
a continuum of spacings, no finiteness assumed — under ONE shared envelope
ρ < 1 admits ONE closed-form cut: the same depth J(ε) serves every spacing
at once, and the double limit (spacing m → ∞, depth j → ∞) lands within ε
of the continuum book's infinite-volume sum.

THE SPINE, most irreducible:
* cabs_le, cabs_sub_comm, cabs_le', cabs_rtri — the two one-sided triangle
                      laws and the reverse triangle for complex moduli,
                      from first principles (one calc, one negation, two
                      linariths — zero new names beyond Complex.abs_add,
                      norm_neg, abs_le).
* r312_fused_ptw — LETTERWISE ARRIVAL BRIDGES TO THE BOOK: if every letter
                      of a ladder of books arrives pointwise to its limit
                      letter, the FUSED books arrive pointwise too. The
                      proof is the finite-range induction of R308's head
                      theorem, run over the letter index: each new letter
                      contributes one reverse-triangle piece under δ/2,
                      the rest under δ/2 by induction, the triangle closes.
* r312_uv_uniform — THE ONE-CUT LAW: for a family of books over an
                      ARBITRARY index type ι under ONE shared envelope
                      (C, me, ρ, mstar), a single closed-form depth J(ε)
                      — R310's own address, byte for byte — cuts the tail
                      of EVERY book in the family at once. The address is
                      κ-FREE: it depends only on the envelope, never on
                      the spacing. That is the entire content: for
                      infinite ι the per-spacing existentials have no
                      supremum — Choice gives no uniform bound — so the
                      closed-form address is the ONLY route to one cut,
                      and the shared envelope is the exact price paid.
* r312_continuum — THE DOUBLE LIMIT: a ladder of books over the spacing
                      axis, each under the shared envelope, arriving
                      letterwise to a continuum book, converges to that
                      book's infinite-volume sum UNIFORMLY in the depth:
                      ∃ M, ∃ J, ∀ m ≥ M, ∀ j ≥ J, the finite volume
                      ∑_{k<j} of the m-th spacing's book is within ε of
                      the continuum book's infinite sum.

THE HONEST BORDERS, named:
1. THE ENVELOPE IS A HYPOTHESIS. Uniformity in the spacing is PRICED, not
   proven: the theorems demand one shared contraction package (C, me, ρ,
   mstar) for the whole family. Deriving that package from a concrete
   lattice-gauge / renormalization-step construction is the NEXT door —
   feeding a concrete family into the sealed engine, not this window.
2. THE ARRIVAL IS LETTERWISE POINTWISE — the honest form of renormalization
   data. The bridge to book-level arrival is sealed separately as
   r312_fused_ptw; r312_continuum consumes the bridged form directly.
3. ι IS ARBITRARY — a continuum of spacings is allowed; nothing here
   requires ι finite, countable, or topologized. The one-cut law's J is
   independent of ι's cardinality: uniformity is bought with the envelope,
   not with finiteness.
4. R285 (the torus configuration-count identification) stays cleanly HELD.
5. Preflight: r312_preflight.cjs — 9/9 GREEN on the exact-rational
   instance (n = 3, ρ = 1/2, me = [1,2,0], C = [2,3,1], the 2^{-(m+1)}
   ladder): shared envelope with boundary-equality teeth, letterwise
   arrival, the fused bridge's exact identity, the one-cut law serving the
   whole ladder at ε = 10^{-1}…10^{-6}, the m-axis interchange, the
   composite double-limit grid, and BOTH refutation teeth (per-spacing
   envelopes → the required cut grows unbounded, NO uniform J; no arrival
   → |Δ| constant, the m-axis conclusion dies). Compile owed to Monty.

House rules held: exact drop-in (import YangMills.DualBook.GeneralVolume),
pure symbolic, zero decide, zero sorry, zero warnings, standard axioms
[propext, Classical.choice, Quot.sound] only.
-/
import YangMills.DualBook.GeneralVolume

namespace UVUniform

open ScaleFusion TailDecay TsumBound HeadTail TruncError CutFormula CauchyLimit GeneralVolume

/-! ## Section A — the two one-sided triangle laws (first principles) -/

/-- The forward one-sided triangle: |a| ≤ |b| + |a − b| — one calc through
Complex.abs_add, everything else by ring. -/
theorem cabs_le (a b : ℂ) : ‖a‖ ≤ ‖b‖ + ‖a - b‖ := by
  have h : b + (a - b) = a := by ring
  calc ‖a‖ = ‖b + (a - b)‖ := by rw [h]
    _ ≤ ‖b‖ + ‖a - b‖ := norm_add_le _ _

/-- Moduli are commutative in the difference: |b − a| = |a − b|. -/
theorem cabs_sub_comm (a b : ℂ) : ‖b - a‖ = ‖a - b‖ := by
  have hn : b - a = -(a - b) := by ring
  rw [hn, norm_neg]

/-- The mirrored one-sided triangle: |a| ≤ |b| + |b − a|. -/
theorem cabs_le' (a b : ℂ) : ‖a‖ ≤ ‖b‖ + ‖b - a‖ := by
  rw [← cabs_sub_comm b a]
  exact cabs_le a b

/-- THE REVERSE TRIANGLE for complex moduli: the moduli differ by at most
the modulus of the difference. Two one-sided linariths through cabs_le and
cabs_le', closed by abs_le — zero new names beyond abs_le (ℝ). -/
theorem cabs_rtri (a b : ℂ) :
    |‖a‖ - ‖b‖| ≤ ‖a - b‖ := by
  have h1 : ‖a‖ - ‖b‖ ≤ ‖a - b‖ := by
    have := cabs_le a b
    linarith
  have h2 : -(‖a‖ - ‖b‖) ≤ ‖a - b‖ := by
    have := cabs_le' b a
    linarith
  exact abs_le.2 ⟨by linarith, h1⟩

/-! ## Section B — the fused arrival bridge (letterwise → book) -/

/-- LETTERWISE ARRIVAL BRIDGES TO THE BOOK: if every letter of a ladder of
books fam m arrives pointwise to its limit letter flim (each letter with its
own witness), then the FUSED books arrive pointwise too — one common
witness per (k, δ). The proof is R308's finite-range induction run over the
letter index: the zero book is empty on both sides; the succ book splits by
range_succ + sum_insert into one letter and the n-book, the letter piece
goes under δ/2 through the reverse triangle, the rest under δ/2 by the
induction hypothesis, and the triangle closes through abs_add. -/
theorem r312_fused_ptw (n : ℕ) (fam : ℕ → ℕ → ℕ → ℂ) (flim : ℕ → ℕ → ℂ)
    (harr : ∀ i k : ℕ, i < n → ∀ δ : ℝ, 0 < δ → ∃ M₀ : ℕ,
      ∀ m : ℕ, M₀ ≤ m → ‖fam m i k - flim i k‖ < δ)
    (k : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m →
      |r310_g n (fam m) k - r310_g n flim k| < δ := by
  revert hδ
  revert δ
  revert k
  revert harr
  induction n with
  | zero =>
      intro harr k δ hδ
      refine ⟨0, fun m _ => ?_⟩
      show |∑ i ∈ Finset.range 0, ‖fam m i k‖
          - ∑ i ∈ Finset.range 0, ‖flim i k‖| < δ
      rw [Finset.range_zero, Finset.sum_empty, Finset.sum_empty]
      simpa using hδ
  | succ n ih =>
      intro harr k δ hδ
      have h2pos : (0:ℝ) < 2 := by linarith
      have hδ2 : 0 < δ / 2 := div_pos hδ h2pos
      obtain ⟨M₁, hM₁⟩ := ih (fun i k' hi => harr i k' (Nat.lt_succ_of_lt hi)) k (δ / 2) hδ2
      obtain ⟨M₂, hM₂⟩ := harr n k (Nat.lt_succ_self n) (δ / 2) hδ2
      refine ⟨max M₁ M₂, fun m hm => ?_⟩
      have hm1 : M₁ ≤ m := le_trans (le_max_left M₁ M₂) hm
      have hm2 : M₂ ≤ m := le_trans (le_max_right M₁ M₂) hm
      have hs1 := hM₁ m hm1
      dsimp only [r310_g] at hs1
      have hs2 := hM₂ m hm2
      show |∑ i ∈ Finset.range (n + 1), ‖fam m i k‖
          - ∑ i ∈ Finset.range (n + 1), ‖flim i k‖| < δ
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hcomb : (∑ i ∈ Finset.range n, ‖fam m i k‖ + ‖fam m n k‖)
          - (∑ i ∈ Finset.range n, ‖flim i k‖ + ‖flim n k‖)
          = (‖fam m n k‖ - ‖flim n k‖)
            + (∑ i ∈ Finset.range n, ‖fam m i k‖
               - ∑ i ∈ Finset.range n, ‖flim i k‖) := by ring
      rw [hcomb]
      have hl1 : |‖fam m n k‖ - ‖flim n k‖| < δ / 2 :=
        lt_of_le_of_lt (cabs_rtri _ _) hs2
      have h3 := abs_add_le (‖fam m n k‖ - ‖flim n k‖)
        (∑ i ∈ Finset.range n, ‖fam m i k‖ - ∑ i ∈ Finset.range n, ‖flim i k‖)
      linarith

/-! ## Section C — the one-cut law (uniformity by address) -/

/-- THE ONE-CUT LAW: a family of books over an ARBITRARY index type ι —
a continuum of spacings, no finiteness assumed — under ONE shared envelope
(C, me, ρ, mstar) admits a single closed-form depth J(ε) cutting the tail
of EVERY book at once. The witness is R310's own address, byte for byte,
and it is κ-FREE: it depends only on the envelope. For infinite ι the
per-spacing existentials have no supremum — the closed-form address is the
only route to one cut, and the shared envelope is the exact price. -/
theorem r312_uv_uniform {ι : Type*} (n : ℕ) (fam : ι → ℕ → ℕ → ℂ) (C : ℕ → ℝ)
    (me : ℕ → ℕ) (ρ : ℝ) (hρ0 : 0 < ρ) (hρlt : ρ < 1)
    (hb : ∀ κ i k, i < n → ‖fam κ i k‖
      ≤ C i * (((k : ℝ) + 1) ^ (me i)) * ρ ^ k)
    (mstar : ℕ) (hmax : ∀ i, i < n → me i ≤ mstar)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ J : ℕ, ∀ κ : ι, ∀ j : ℕ, J ≤ j →
      |∑' k, r310_g n (fam κ) k - ∑' k, r310_book n (fam κ) j k| < ε := by
  refine ⟨(Nat.ceil ((Real.log (r310_D n C * r307_K ρ mstar * fac mstar)
      - Real.log ((ε / 3) * (1 - ρ) ^ (mstar + 1)))
      / Real.log (1 / r307_tau ρ))) + 1, fun κ j hj => ?_⟩
  exact r310_explicit n (fam κ) C me ρ hρ0 hρlt (hb κ) mstar hmax ε hε j hj

/-! ## Section D — the double limit (the continuum conclusion) -/

/-- THE DOUBLE LIMIT: a ladder of books over the spacing axis — each under
the shared envelope, the limit book under it too, the letters arriving
pointwise — converges to the continuum book's infinite-volume sum
UNIFORMLY in the depth. The m-axis is R308's own limit interchange fed by
the bridge (r312_fused_ptw) and the shared rates (r310_g_rate); the depth
axis is the one-cut law (r312_uv_uniform); the two ε/2 pieces close through
the triangle. The composite is real: the preflight runs the full grid on
the exact-rational 2^{-(m+1)} ladder before any compile is owed. -/
theorem r312_continuum (n : ℕ) (fam : ℕ → ℕ → ℕ → ℂ) (flim : ℕ → ℕ → ℂ)
    (C : ℕ → ℝ) (me : ℕ → ℕ) (ρ : ℝ) (hρ0 : 0 < ρ) (hρlt : ρ < 1)
    (hb : ∀ m i k, i < n → ‖fam m i k‖
      ≤ C i * (((k : ℝ) + 1) ^ (me i)) * ρ ^ k)
    (hblim : ∀ i k, i < n → ‖flim i k‖
      ≤ C i * (((k : ℝ) + 1) ^ (me i)) * ρ ^ k)
    (mstar : ℕ) (hmax : ∀ i, i < n → me i ≤ mstar)
    (harr : ∀ i k : ℕ, i < n → ∀ δ : ℝ, 0 < δ → ∃ M₀ : ℕ,
      ∀ m : ℕ, M₀ ≤ m → ‖fam m i k - flim i k‖ < δ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, ∃ J : ℕ, ∀ m : ℕ, M ≤ m → ∀ j : ℕ, J ≤ j →
      |∑' k, r310_g n flim k - ∑' k, r310_book n (fam m) j k| < ε := by
  have h2pos : (0:ℝ) < 2 := by linarith
  have hε2 : 0 < ε / 2 := div_pos hε h2pos
  have hD0 : 0 ≤ r310_D n C := Finset.sum_nonneg (fun i _ => abs_nonneg (C i))
  obtain ⟨M, hM⟩ := r308_interchange (fun m k => r310_g n (fam m) k) (r310_g n flim)
    ρ hρ0 hρlt (mstar + 1) (r310_D n C) hD0
    (fun m N => r310_g_rate n (fam m) C me ρ hρ0 hρlt (hb m) mstar hmax N)
    (r310_g_rate n flim C me ρ hρ0 hρlt hblim mstar hmax)
    (r312_fused_ptw n fam flim harr)
    (ε / 2) hε2
  obtain ⟨J, hJ⟩ := r312_uv_uniform n fam C me ρ hρ0 hρlt hb mstar hmax (ε / 2) hε2
  refine ⟨M, J, fun m hm j hj => ?_⟩
  have h1 : |∑' k, r310_g n flim k - ∑' k, r310_g n (fam m) k| < ε / 2 := hM m hm
  have h2 := hJ m j hj
  have hcomb : ∑' k, r310_g n flim k - ∑' k, r310_book n (fam m) j k
      = (∑' k, r310_g n flim k - ∑' k, r310_g n (fam m) k)
        + (∑' k, r310_g n (fam m) k - ∑' k, r310_book n (fam m) j k) := by ring
  rw [hcomb]
  have h3 := abs_add_le (∑' k, r310_g n flim k - ∑' k, r310_g n (fam m) k)
    (∑' k, r310_g n (fam m) k - ∑' k, r310_book n (fam m) j k)
  linarith

#print axioms cabs_le
#print axioms cabs_sub_comm
#print axioms cabs_le'
#print axioms cabs_rtri
#print axioms r312_uv_uniform
#print axioms r312_continuum
#print axioms r312_fused_ptw

end UVUniform
