/-
R296 — THE UNIFORMITY-IN-L STATEMENT (with the Jordan-block accounting at the doubled roots)
===============================================================================================

YangMills/DualBook/UniformJordan.lean — namespace UniformJordan — baseline 58ec006
(R295, 111/111 green, notary 23/23 clean) — +1 import to FullComposite expecting 112/112.

THE STONE (one idea). R294 found the doubled roots; R295 collapsed the x0 = 1 family to its
single geometric voice. R296 is the uniformity the whole Phase 2 ladder climbs toward,
in its most irreducible form: ONE ρ for EVERY scale L. Two capstones:

  (A) THE DOUBLED-ROOT BLOCK, first principles. `Annihilated (dbl lam) 2 f` is exactly the
      window `f (k+2) - 2λ·f (k+1) + λ²·f k = 0`; its divided difference is geometric
      (`r296_dd_geometric`); so every block is `(a + b·k)·lam^k` when lam ≠ 0
      (`r296_jordan_two`, the division-free core `r296_jordan_aux`), and 2-step
      nilpotent when lam = 0 (`r296_jordan_two_nil`). No Mathlib linear algebra, no
      Vandermonde — the two-by-two case is pure ring.
  (B) THE TOLL, AND THE UNIFORMITY. One doubled root buys exactly ONE factor (k + 1):
      over ℂ, `|f k| ≤ C·(k+1)·ρ^k` (`r296_jordan_contraction`, via `r296_block_abs` —
      the Jordan-block accounting), while the squarefree side stays toll-free
      (`r296_clean_contraction`, the R295 sequence-level law restated as the clean half).
      The capstones then bind every scale: `r296_uniform_in_L` (clean: per-scale `A`,
      `|f i k| ≤ A i · ρ^k` — the shape holds, only the address changes) and
      `r296_uniform_jordan_in_L` (the toll (k+1) is SCALE-FREE: per-scale `B`,
      `|g i k| ≤ B i · (k+1) · ρ^k`).
  (C) THE ACCOUNTING ON THE DATA. The would-be dominant Jordan voice `(1+k)·8^k`
      satisfies the doubled window (`r296_jordan_data`, kernel decide); the ACTUAL x1
      book satisfies it too (`r296_x1_jordan_data`, kernel decide); the amplitude
      numerator vanishes on the data window (`r296_x1_amplitude_zero`, kernel decide);
      and any doubled-root sequence agreeing with the data's first two values collapses
      to the pure exponential (`r296_x1_jordan_collapse`, over any field): the Jordan
      amplitude VANISHES on the data — which is why R295's leg rides the clean bound,
      not the toll.

HONEST BORDERS (named debts, receipted in UniformJordan_R296_receipt.txt).
1. The MIXED decomposition (q·(X - μ)², coprime CRT/Bezout split) — the general family
   book with both squarefree and doubled factors — is the named R297 seam; here the two
   halves stand side by side, honestly not yet fused.
2. Multiplicity > 2 blocks (the (k+1)^(m-1) toll ladder) — named, not authored.
3. The count identification (the torus configuration-count seam) — unchanged, still
   awaiting its precise statement (the R285 refute-before-author law holds it closed).
4. Window-bounded constants (the d-dependence of A and B, Vandermonde conditioning) —
   cut for irreducibility; the constants are per-scale existential, which is exactly
   the uniformity-in-L claim.

HOUSE RULES. 0 errors, 0 warnings, 0 sorry, standard axioms
[propext, Classical.choice, Quot.sound] only. Kernel decides confined to the three
data teeth (small integer identities, milliseconds). Pure applications of the
R294/R295 laws plus first-principles ring algebra. Import: the R295 module (which
carries R294, which carries Mathlib); nothing else.
-/

import YangMills.DualBook.SquarefreeBooks

set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

namespace UniformJordan

open CompanionSpectrum

variable {R : Type*} [CommRing R]

variable {F : Type*} [Field F]

/-! ## Section A — the doubled-root block (first principles) -/

/-- The doubled-root annihilator coefficients: the window
`f (k + 2) - 2λ·f (k + 1) + lam ^ 2 · f k = 0` as an `Annihilated` instance
(`c 0 = lam ^ 2, c 1 = -2λ`, the leading 1 at degree 2 implicit). -/
def dbl (lam : R) : ℕ → R := fun i => if i = 0 then lam ^ 2 else if i = 1 then -2 * lam else 0

theorem dbl_zero (lam : R) : dbl lam 0 = lam ^ 2 := by simp [dbl]

theorem dbl_one (lam : R) : dbl lam 1 = -2 * lam := by simp [dbl]

/-- The range-2 window sum, opened (the R295 `Finset.sum_range_two` idiom), stated once
so every later proof reads the window as the recurrence it is. -/
theorem dbl_sum (lam : R) (f : ℕ → R) (k : ℕ) :
    ∑ i ∈ Finset.range 2, dbl lam i * f (k + i)
      = lam ^ 2 * f k + (-2 * lam) * f (k + 1) := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    dbl_zero, dbl_one, Nat.add_zero]
  ring

/-- The window read as an equation: annihilation by the doubled root is exactly
`f (k + 2) + lam ^ 2 · f k - 2λ · f (k + 1) = 0`. -/
theorem dbl_window (lam : R) (f : ℕ → R) (hf : Annihilated (dbl lam) 2 f) (k : ℕ) :
    f (k + 2) + (lam ^ 2 * f k + (-2 * lam) * f (k + 1)) = 0 := by
  have h := hf k
  rw [dbl_sum] at h
  exact h

/-- The window rearranged for induction: `f (k + 2) = 2λ·f (k + 1) - lam ^ 2 · f k`. -/
theorem dbl_eq (lam : R) (f : ℕ → R) (hf : Annihilated (dbl lam) 2 f) (k : ℕ) :
    f (k + 2) = 2 * lam * f (k + 1) - lam ^ 2 * f k := by
  have h := dbl_window lam f hf k
  calc f (k + 2) = -(lam ^ 2 * f k + (-2 * lam) * f (k + 1)) := eq_neg_of_add_eq_zero_left h
    _ = 2 * lam * f (k + 1) - lam ^ 2 * f k := by ring

/-- THE DIVIDED DIFFERENCE IS GEOMETRIC: the doubled-root window forces
`f (k + 1) - lam·f k = (f 1 - lam·f 0)·lam ^ k` — the whole block falls to one induction. -/
theorem r296_dd_geometric (lam : R) (f : ℕ → R) (hf : Annihilated (dbl lam) 2 f) (k : ℕ) :
    f (k + 1) - lam * f k = (f 1 - lam * f 0) * lam ^ k := by
  induction k with
  | zero => simp
  | succ n ih =>
      have hr := dbl_eq lam f hf n
      show f (n + 2) - lam * f (n + 1) = (f 1 - lam * f 0) * lam ^ (n + 1)
      calc f (n + 2) - lam * f (n + 1)
          = lam * (f (n + 1) - lam * f n) := by
              rw [hr]; ring
        _ = lam * ((f 1 - lam * f 0) * lam ^ n) := by rw [← ih]
        _ = (f 1 - lam * f 0) * lam ^ (n + 1) := by rw [pow_succ]; ring

/-- THE BLOCK FORM, division-free witness: if `b·lam = f 1 - lam·f 0` then the doubled-root
window forces `f k = (f 0 + b·k)·lam ^ k` at EVERY k. This is the two-by-two Jordan
block built from nothing but the ring axioms. -/
theorem r296_jordan_aux (lam : R) (f : ℕ → R) (b : R)
    (hb : b * lam = f 1 - lam * f 0) (hf : Annihilated (dbl lam) 2 f) (k : ℕ) :
    f k = (f 0 + b * k) * lam ^ k := by
  induction k with
  | zero => simp
  | succ n ih =>
      have h1 := r296_dd_geometric lam f hf n
      rw [← hb] at h1
      have hstep : f (n + 1) = lam * f n + b * lam * lam ^ n := by
        calc f (n + 1) = (f (n + 1) - lam * f n) + lam * f n := by ring
          _ = (b * lam) * lam ^ n + lam * f n := by rw [h1]
          _ = lam * f n + b * lam * lam ^ n := by ring
      calc f (n + 1) = lam * f n + b * lam * lam ^ n := hstep
        _ = lam * ((f 0 + b * n) * lam ^ n) + b * lam * lam ^ n := by rw [ih]
        _ = (f 0 + b * ((n + 1 : ℕ) : R)) * lam ^ (n + 1) := by
            rw [Nat.cast_succ, pow_succ]
            ring

/-- THE JORDAN BLOCK: at a nonzero doubled root, every annihilated sequence is exactly
`(a + b·k)·lam ^ k` — the geometric voice plus its first-order companion. -/
theorem r296_jordan_two (lam : F) (f : ℕ → F)
    (hlam : lam ≠ 0) (hf : Annihilated (dbl lam) 2 f) :
    ∃ a b : F, ∀ k, f k = (a + b * k) * lam ^ k := by
  refine ⟨f 0, (f 1 - lam * f 0) / lam, r296_jordan_aux lam f _ ?_ hf⟩
  rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hlam, mul_one]

/-- THE NILPOTENT CASE: at lam = 0 the window says `f (k + 2) = 0` — the block dies
in two steps, the honest irreducible form of the degenerate root. -/
theorem r296_jordan_two_nil (f : ℕ → R) (hf : Annihilated (dbl (0 : R)) 2 f) :
    ∀ k, f (k + 2) = 0 := by
  intro k
  have h := dbl_window (0 : R) f hf k
  simpa using h

/-! ## Section B — the toll at the contractor (over ℂ) -/

/-- THE BLOCK-TOLL CORE: `|a + b·k| ≤ (|a| + |b|)·(k + 1)` — one doubled root buys
exactly one factor (k + 1), by induction on k (never evaluating `|(k : ℂ)|`). -/
theorem r296_block_abs (a b : ℂ) (k : ℕ) :
    ‖a + b * (k : ℂ)‖ ≤ (‖a‖ + ‖b‖) * ((k : ℝ) + 1) := by
  induction k with
  | zero =>
      have hb := norm_nonneg b
      have h0 : ‖a + b * ((0 : ℕ) : ℂ)‖ = ‖a‖ := by simp
      have h1 : (‖a‖ + ‖b‖) * (((0 : ℕ) : ℝ) + 1) = ‖a‖ + ‖b‖ := by simp
      rw [h0, h1]
      linarith [hb]
  | succ n ih =>
      have ha := norm_nonneg a
      have hsplit : a + b * ((n + 1 : ℕ) : ℂ) = (a + b * ((n : ℕ) : ℂ)) + b := by
        simp only [Nat.cast_succ, mul_add, mul_one, add_assoc]
      calc ‖a + b * ((n + 1 : ℕ) : ℂ)‖
          = ‖(a + b * ((n : ℕ) : ℂ)) + b‖ := by rw [hsplit]
        _ ≤ ‖a + b * ((n : ℕ) : ℂ)‖ + ‖b‖ := norm_add_le _ _
        _ ≤ (‖a‖ + ‖b‖) * (((n : ℕ) : ℝ) + 1) + ‖b‖ :=
            add_le_add ih le_rfl
        _ ≤ (‖a‖ + ‖b‖) * (((n + 1 : ℕ) : ℝ) + 1) := by
            rw [Nat.cast_succ]
            have h2 : (‖a‖ + ‖b‖) * (((n : ℝ) + 1) + 1)
                = ((‖a‖ + ‖b‖) * ((n : ℝ) + 1) + ‖b‖) + ‖a‖ := by ring
            rw [h2]
            linarith [ha]

/-- THE JORDAN-BLOCK ACCOUNTING: one doubled root priced at the contractor — an
annihilated ℂ-sequence under a root of magnitude ≤ ρ grows at most as
`C·(k + 1)·ρ ^ k`: the toll is exactly one (k + 1), never more. -/
theorem r296_jordan_contraction (lam : ℂ) (f : ℕ → ℂ) (ρ : ℝ)
    (hρ : 0 < ρ) (hlam : ‖lam‖ ≤ ρ)
    (hf : Annihilated (dbl lam) 2 f) :
    ∃ C : ℝ, ∀ k, ‖f k‖ ≤ C * ((k : ℝ) + 1) * ρ ^ k := by
  rcases eq_or_ne lam 0 with rfl | hlam0
  · -- the nilpotent block: the sequence dies in two steps; the toll absorbs the head
    have h2pos : (0 : ℝ) < 2 * ρ := mul_pos (by norm_num : (0 : ℝ) < 2) hρ
    have hdivnn : (0 : ℝ) ≤ ‖f 1‖ / (2 * ρ) :=
      div_nonneg (norm_nonneg (f 1)) (le_of_lt h2pos)
    have hC : (0 : ℝ) ≤ ‖f 0‖ + ‖f 1‖ / (2 * ρ) :=
      add_nonneg (norm_nonneg (f 0)) hdivnn
    refine ⟨‖f 0‖ + ‖f 1‖ / (2 * ρ), ?_⟩
    intro k
    match k with
    | 0 =>
        have hsimp : (‖f 0‖ + ‖f 1‖ / (2 * ρ))
            * (((0 : ℕ) : ℝ) + 1) * ρ ^ (0 : ℕ)
            = ‖f 0‖ + ‖f 1‖ / (2 * ρ) := by simp
        rw [hsimp]
        linarith [hdivnn]
    | 1 =>
        have h2ρne : (2 : ℝ) * ρ ≠ 0 := ne_of_gt h2pos
        have hdiv : (‖f 1‖ / (2 * ρ)) * (2 * ρ) = ‖f 1‖ := by
          rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ h2ρne, mul_one]
        have hsimp : (‖f 0‖ + ‖f 1‖ / (2 * ρ))
            * (((1 : ℕ) : ℝ) + 1) * ρ ^ (1 : ℕ)
            = ‖f 0‖ * (2 * ρ)
              + (‖f 1‖ / (2 * ρ)) * (2 * ρ) := by
          rw [pow_one, Nat.cast_one]
          ring
        rw [hsimp, hdiv]
        have h0nn := norm_nonneg (f 0)
        have hprod : (0 : ℝ) ≤ ‖f 0‖ * (2 * ρ) :=
          mul_nonneg h0nn (le_of_lt h2pos)
        linarith [hprod]
    | (m + 2) =>
        have h0 := r296_jordan_two_nil f hf m
        rw [h0, norm_zero]
        have hfactor : (0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) + 1 :=
          add_nonneg (Nat.cast_nonneg (m + 2)) zero_le_one
        have hρpow : (0 : ℝ) ≤ ρ ^ (m + 2) := by positivity
        exact mul_nonneg (mul_nonneg hC hfactor) hρpow
  · -- the Jordan block: the (a + b·k) voice, tolled once
    obtain ⟨a, b, hab⟩ := r296_jordan_two lam f hlam0 hf
    refine ⟨‖a‖ + ‖b‖, fun k => ?_⟩
    have hform := hab k
    rw [hform, norm_mul, norm_pow]
    have hfront : (0 : ℝ) ≤ (‖a‖ + ‖b‖) * ((k : ℝ) + 1) :=
      mul_nonneg (add_nonneg (norm_nonneg a) (norm_nonneg b))
        (add_nonneg (Nat.cast_nonneg k) zero_le_one)
    calc ‖a + b * (k : ℂ)‖ * ‖lam‖ ^ k
        ≤ (‖a‖ + ‖b‖) * ((k : ℝ) + 1) * ‖lam‖ ^ k :=
          mul_le_mul_of_nonneg_right (r296_block_abs a b k) (pow_nonneg (norm_nonneg _) k)
      _ ≤ (‖a‖ + ‖b‖) * ((k : ℝ) + 1) * ρ ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg lam) hlam k) hfront

/-- THE CLEAN HALF: the squarefree side pays no toll — R295's sequence-level
contraction law (the `r294_contraction` application), restated here as the clean half
of the uniformity statement. -/
theorem r296_clean_contraction {d : ℕ} (c : ℕ → ℂ) (f : ℕ → ℂ)
    (hf : Annihilated c d f) (v : Fin d → ℂ)
    (hroots : ∀ i : Fin d, v i ^ d + ∑ j ∈ Finset.range d, c j * v i ^ j = 0)
    (hdist : ∀ i j : Fin d, i ≠ j → v i ≠ v j) (ρ : ℝ)
    (hρ : ∀ i : Fin d, ‖v i‖ ≤ ρ) :
    ∃ A : ℝ, ∀ k, ‖f k‖ ≤ A * ρ ^ k :=
  SquarefreeBooks.r295_seq_contraction c f hf v hroots hdist ρ hρ

/-! ## Section C — the uniformity-in-L capstones -/

/-- THE CLEAN UNIFORMITY-IN-L: every scale's book — window depth `d i`, annihilator
`c i`, root splitting `v i` — obeys `|f i k| ≤ A i·ρ ^ k` under ONE ρ for the whole
family: the shape holds, only the address changes. -/
theorem r296_uniform_in_L {ι : Type*} (d : ι → ℕ)
    (c : ι → ℕ → ℂ) (v : ∀ i, Fin (d i) → ℂ) (f : ι → ℕ → ℂ) (ρ : ℝ)
    (hann : ∀ i, Annihilated (c i) (d i) (f i))
    (hroots : ∀ i (j : Fin (d i)),
      v i j ^ (d i) + ∑ r ∈ Finset.range (d i), c i r * v i j ^ r = 0)
    (hdist : ∀ i (j j' : Fin (d i)), j ≠ j' → v i j ≠ v i j')
    (hρ : ∀ i (j : Fin (d i)), ‖v i j‖ ≤ ρ) :
    ∃ A : ι → ℝ, ∀ i k, ‖f i k‖ ≤ A i * ρ ^ k := by
  have hall : ∀ i : ι, ∃ A : ℝ, ∀ k, ‖f i k‖ ≤ A * ρ ^ k := by
    intro i
    exact r296_clean_contraction (c i) (f i) (hann i) (v i) (hroots i) (hdist i) ρ (hρ i)
  choose A hA using hall
  exact ⟨A, hA⟩

/-- THE JORDAN UNIFORMITY-IN-L (the capstone): every scale's doubled-root block —
root `μ i`, toll voice `g i` — obeys `|g i k| ≤ B i·(k + 1)·ρ ^ k` under ONE ρ for the
whole family: the toll (k + 1) is SCALE-FREE. One doubled root per scale buys exactly
one (k + 1), at every L, forever. -/
theorem r296_uniform_jordan_in_L {ι : Type*} (μ : ι → ℂ) (g : ι → ℕ → ℂ)
    (ρ : ℝ) (hρpos : 0 < ρ)
    (hρ : ∀ i, ‖μ i‖ ≤ ρ)
    (hann : ∀ i, Annihilated (dbl (μ i)) 2 (g i)) :
    ∃ B : ι → ℝ, ∀ i k, ‖g i k‖ ≤ B i * ((k : ℝ) + 1) * ρ ^ k := by
  have hall : ∀ i : ι, ∃ B : ℝ, ∀ k,
      ‖g i k‖ ≤ B * ((k : ℝ) + 1) * ρ ^ k := by
    intro i
    exact r296_jordan_contraction (μ i) (g i) ρ hρpos (hρ i) (hann i)
  choose B hB using hall
  exact ⟨B, hB⟩

/-! ## Section D — the accounting on the data (kernel decides + the collapse) -/

/-- THE JORDAN TOOTH: the would-be dominant voice `(1 + k)·8 ^ k` of the x0 = 1
family — what the doubled root would sound like if the Jordan amplitude did not
vanish — satisfies the doubled-root window at `k = 0, 1, 2, 3` (kernel decide). -/
theorem r296_jordan_data :
    (List.range 4).all (fun k =>
      decide ((1 + (k + 2)) * (8 : ℤ) ^ (k + 2)
        - 16 * (1 + (k + 1)) * (8 : ℤ) ^ (k + 1)
        + 64 * (1 + k) * (8 : ℤ) ^ k = 0)) = true := by
  decide

/-- THE ACCOUNTING TOOTH: the ACTUAL x1 book (R295's sixteen certified values) also
satisfies the doubled-root window — the geometric voice sits inside the Jordan block
on the whole certified window (kernel decide). -/
theorem r296_x1_jordan_data :
    (List.range 14).all (fun k =>
      decide (SquarefreeBooks.x1Book.getD (k + 2) 0
        - 16 * SquarefreeBooks.x1Book.getD (k + 1) 0
        + 64 * SquarefreeBooks.x1Book.getD k 0 = 0)) = true := by
  decide

/-- THE AMPLITUDE VANISHES ON THE DATA: the Jordan amplitude's numerator
`f 1 - 8·f 0` is zero at the book's window (64 - 64 = 0, kernel decide) — the
accounting, in one line. -/
theorem r296_x1_amplitude_zero :
    SquarefreeBooks.x1Book.getD 1 0
      - 8 * SquarefreeBooks.x1Book.getD 0 0 = 0 := by
  decide

/-- THE JORDAN COLLAPSE ON THE DATA: any doubled-root sequence agreeing with the
data's first two values is the pure exponential `8·8 ^ k` — the block form with the
amplitude `b = 0`, over ANY field. The data kills the toll: this is why R295's leg
rides the clean bound. -/
theorem r296_x1_jordan_collapse (f : ℕ → F)
    (hf : Annihilated (dbl (8 : F)) 2 f) (h0 : f 0 = 8) (h1 : f 1 = 64) :
    ∀ k, f k = 8 * (8 : F) ^ k := by
  have hb : (0 : F) * 8 = f 1 - 8 * f 0 := by
    rw [h0, h1]; norm_num
  intro k
  have hform := r296_jordan_aux (8 : F) f 0 hb hf k
  rw [hform, h0]
  simp

/-!
### The notary (axiom audit) — 18 public theorems, every one audited in-module.
Expected: [propext, Classical.choice, Quot.sound] only.
-/

#print axioms dbl_zero
#print axioms dbl_one
#print axioms dbl_sum
#print axioms dbl_window
#print axioms dbl_eq
#print axioms r296_dd_geometric
#print axioms r296_jordan_aux
#print axioms r296_jordan_two
#print axioms r296_jordan_two_nil
#print axioms r296_block_abs
#print axioms r296_jordan_contraction
#print axioms r296_clean_contraction
#print axioms r296_uniform_in_L
#print axioms r296_uniform_jordan_in_L
#print axioms r296_jordan_data
#print axioms r296_x1_jordan_data
#print axioms r296_x1_amplitude_zero
#print axioms r296_x1_jordan_collapse

end UniformJordan
