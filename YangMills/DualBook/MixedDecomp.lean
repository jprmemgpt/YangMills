/-
R297 — THE MIXED DECOMPOSITION (the coprime CRT/Bézout split)
==============================================================

YangMills/DualBook/MixedDecomp.lean — namespace MixedBooks — baseline d3f1fb4
(R296, 112/112 green, notary 18/18 clean) — +1 import to FullComposite expecting 113/113.

THE STONE (one idea). R296 carded the mixed decomposition as its honest border #1; this
window fuses the two halves into ONE general-family book law. The mixed window is the
COMPOSITION, by construction: a sequence is `MixedAnn c d mu f` when its second
difference `dd2 mu f` is annihilated by the clean window `c` — exactly the window of
`q · (X - mu)²` acting on `f`. Three moves, no operator algebra, no convolution:

  (A) THE SECOND DIFFERENCE, first principles. `dd2` is the doubled-root window polynomial
      applied one value at a time; its kernel IS the doubled-root annihilated space
      (`dbl_iff_dd2`); it is pointwise additive and finitely additive; and its eigenvalue
      law `dd2 mu (a·ν^k) = a·(ν - mu)²·ν^k` is one `pow_add` and one `ring` — the Bézout
      inversion's engine, made executable.
  (B) THE SPLIT (the CRT/Bézout theorem, irreducible form). If `f` is mixed-annihilated
      and the doubled root shares NO root with the clean window (the coprimality
      hypothesis), then `f = g + u` with `g` clean-annihilated and `u` doubled-root
      annihilated (`r297_mixed_split`). The Bézout coefficients are not cited, they are
      EXECUTED: `dd2 mu f` is clean (R294's closed form), each clean voice has a preimage
      under `dd2` — the same voice scaled by `1/(ν - mu)²`, which exists exactly because
      `mu ≠ ν` — and the residual lands in the kernel. When `mu ≠ 0` the split sharpens
      to the amplitude form (`r297_mixed_closed_form`): clean geometric voices plus ONE
      Jordan block `(α + β·k)·mu^k` — the fused book law.
  (C) THE FUSED UNIFORMITY. Over ℂ the mixed family carries at most ONE toll:
      `|f k| ≤ C·(k+1)·ρ^k` (`r297_mixed_contraction`) — the clean half pays no toll
      (R295's law), the doubled half pays exactly one (k+1) (R296's law), and the family
      carries the sum. The capstone binds every scale under ONE ρ
      (`r297_uniform_mixed_in_L`): R296's two capstones fused into one statement.
  (D) THE DATA. The x0 = 1 book satisfies the mixed window at the clean half X and the
      doubled root 8 (`r297_x1_mixed_data`, kernel decide — the book lives in the mixed
      family), and its mixed amplitudes are ONE-SIDED: clean voice amplitude 0, block
      amplitudes (8, 0) (`r297_x1_split_data`, kernel decide) — R296's accounting
      (b = 0) derived through the mixed window, the CRT voice of R295's collapse. The
      both-halves witness `2·0^k + (3 + 5k)·8^k` is certified symbolically
      (`r297_witness_mixed`): the mixed family is neither the clean family nor the block
      family, and the fusion carries both voices alive.

HONEST BORDERS (named debts, receipted in MixedDecomp_R297_receipt.txt).
1. Multiplicity > 2 blocks (the (k+1)^(m-1) toll ladder) — still named, not authored
   (carried forward from R296 unchanged).
2. The mu = 0 closed form: the split itself holds at mu = 0 (the residual is the honest
   2-step nilpotent block), but the AMPLITUDE form (α + β·k)·mu^k needs mu ≠ 0 — the
   same degeneracy R296 carded; the contraction capstone covers mu = 0 through
   r296_jordan_contraction's nilpotent branch, so the uniformity law needs no exception.
3. The count identification (the torus configuration-count seam) — unchanged, still
   awaiting its precise statement (the R285 refute-before-author law holds it closed).
4. The mixed annihilator is carried as the COMPOSITION (q's window applied to the second
   difference), not as an explicit depth-(d+2) coefficient vector: the convolution form
   is a mechanical expansion away, deliberately not authored (irreducibility).

HOUSE RULES. 0 errors, 0 warnings, 0 sorry, standard axioms
[propext, Classical.choice, Quot.sound] only. Kernel decides confined to the two
data teeth (small integer identities, milliseconds). Pure applications of the
R294/R295/R296 laws plus first-principles ring algebra. Import: the R296 module (which
carries the chain back to Mathlib); nothing else. The reserved keyword lambda is never used
as a binder (the R296 Monty patch lesson): the doubled root is `mu` throughout.
-/

import YangMills.DualBook.UniformJordan

set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

namespace MixedBooks

open CompanionSpectrum UniformJordan

variable {R : Type*} [CommRing R]

variable {F : Type*} [Field F]

/-! ## Section A — the second-difference operator and the mixed window -/

/-- The second-difference operator: `(dd2 mu f) k = f (k + 2) + (mu²·f k + (-2·mu)·f (k+1))`
— the doubled-root window polynomial `X² - 2·mu·X + mu²` applied to `f`, one value at a
time, in the window's own parse (so the bridge to `dbl` is a rewrite, not an argument). -/
def dd2 (mu : R) (f : ℕ → R) : ℕ → R :=
  fun k => f (k + 2) + (mu ^ 2 * f k + (-2 * mu) * f (k + 1))

/-- THE KERNEL: doubled-root annihilation IS vanishing of the second difference — the
Jordan half of the split is exactly the operator's kernel. -/
theorem dbl_iff_dd2 (mu : R) (f : ℕ → R) :
    Annihilated (dbl mu) 2 f ↔ ∀ k, dd2 mu f k = 0 := by
  constructor
  · intro hf k
    exact dbl_window mu f hf k
  · intro h k
    rw [dbl_sum]
    exact h k

/-- THE MIXED WINDOW: a sequence is mixed-annihilated when its second difference is
clean-window annihilated — the window of `q · (X - mu)²` acting on `f`, as a composition,
by construction (no convolution lemma needed). -/
def MixedAnn (c : ℕ → R) (d : ℕ) (mu : R) (f : ℕ → R) : Prop :=
  Annihilated c d (dd2 mu f)

/-- Pointwise additivity of the operator (the proof is `ring` after the unfold). -/
theorem dd2_add (mu : R) (f g : ℕ → R) (k : ℕ) :
    dd2 mu (fun k => f k + g k) k = dd2 mu f k + dd2 mu g k := by
  show (f (k + 2) + g (k + 2)) + (mu ^ 2 * (f k + g k) + (-2 * mu) * (f (k + 1) + g (k + 1)))
      = (f (k + 2) + (mu ^ 2 * f k + (-2 * mu) * f (k + 1)))
          + (g (k + 2) + (mu ^ 2 * g k + (-2 * mu) * g (k + 1)))
  ring

/-- Pointwise subtractivity of the operator. -/
theorem dd2_sub (mu : R) (f g : ℕ → R) (k : ℕ) :
    dd2 mu (fun k => f k - g k) k = dd2 mu f k - dd2 mu g k := by
  show (f (k + 2) - g (k + 2)) + (mu ^ 2 * (f k - g k) + (-2 * mu) * (f (k + 1) - g (k + 1)))
      = (f (k + 2) + (mu ^ 2 * f k + (-2 * mu) * f (k + 1)))
          - (g (k + 2) + (mu ^ 2 * g k + (-2 * mu) * g (k + 1)))
  ring

/-- Finite additivity of the operator (the induction that lifts `dd2_add` to sums). -/
theorem dd2_finset_sum {α : Type*} (mu : R) (s : α → ℕ → R) (S : Finset α) (k : ℕ) :
    dd2 mu (fun k => ∑ i ∈ S, s i k) k = ∑ i ∈ S, dd2 mu (s i) k := by
  classical
  induction S using Finset.induction with
  | empty =>
      show (∑ i ∈ (∅ : Finset α), s i (k + 2))
          + (mu ^ 2 * ∑ i ∈ (∅ : Finset α), s i k
              + (-2 * mu) * ∑ i ∈ (∅ : Finset α), s i (k + 1))
          = ∑ i ∈ (∅ : Finset α), dd2 mu (s i) k
      simp
  | insert a S' h ih =>
      have hfun : (fun k => ∑ i ∈ insert a S', s i k)
          = fun k => s a k + ∑ i ∈ S', s i k := by
        funext j
        rw [Finset.sum_insert h]
      have hstep : dd2 mu (fun k => s a k + ∑ i ∈ S', s i k) k
          = dd2 mu (fun k => s a k) k + dd2 mu (fun k => ∑ i ∈ S', s i k) k :=
        dd2_add mu (fun k => s a k) (fun k => ∑ i ∈ S', s i k) k
      rw [hfun, hstep, ih, Finset.sum_insert h]

/-- THE EIGENVALUE LAW: the operator acts on each geometric voice by multiplication by
`(ν - mu)²` — the Bézout inversion's engine. One `pow_add`, one `ring`. -/
theorem dd2_geom (mu ν a : R) (k : ℕ) :
    dd2 mu (fun k => a * ν ^ k) k = a * (ν - mu) ^ 2 * ν ^ k := by
  show a * ν ^ (k + 2) + (mu ^ 2 * (a * ν ^ k) + (-2 * mu) * (a * ν ^ (k + 1)))
      = a * (ν - mu) ^ 2 * ν ^ k
  rw [pow_add, pow_add]
  ring

/-! ## Section B — the containment laws and the split (the CRT/Bézout theorem) -/

/-- THE CLEAN VOICES ARE MIXED: a geometric voice at a root of the clean window belongs
to every mixed family with that clean half — its second difference is again a clean
voice (the eigenvalue law rescales the amplitude, the root is unchanged). -/
theorem r297_geom_mixed (c : ℕ → R) (d : ℕ) (mu a ν : R)
    (hroot : ν ^ d + ∑ j ∈ Finset.range d, c j * ν ^ j = 0) :
    MixedAnn c d mu (fun k => a * ν ^ k) := by
  have hdd : dd2 mu (fun k => a * ν ^ k)
      = fun k => (a * (ν - mu) ^ 2) * ν ^ k := by
    funext k
    rw [dd2_geom]
  rw [MixedAnn, hdd]
  exact geom_annihilated c d (a * (ν - mu) ^ 2) ν hroot

/-- THE TOLL VOICES ARE MIXED IN EVERY FAMILY: any doubled-root block is mixed-annihilated
for every clean half — the one-sided law the x0 = 1 book rides. -/
theorem r297_one_sided (c : ℕ → R) (d : ℕ) (mu : R) (f : ℕ → R)
    (hf : Annihilated (dbl mu) 2 f) : MixedAnn c d mu f := by
  have h0 : dd2 mu f = fun _ => (0 : R) := by
    funext k
    exact (dbl_iff_dd2 mu f).mp hf k
  rw [MixedAnn, h0]
  exact annihilated_zero c d

/-- THE BLOCK IS IN ITS OWN KERNEL: the block form `(a + b·k)·mu^k` is doubled-root
annihilated — the converse half of R296's block law, needed to certify living toll
voices (the witness of Section D). -/
theorem r297_block_ann (mu a b : R) :
    Annihilated (dbl mu) 2 (fun k => (a + b * k) * mu ^ k) := by
  intro k
  rw [dbl_sum mu (fun k => (a + b * ↑k) * mu ^ k) k]
  dsimp only
  rw [pow_add, pow_add]
  push_cast
  ring

/-- THE MIXED DECOMPOSITION (the CRT/Bézout split, in its most irreducible form): any
mixed-annihilated sequence splits as a clean half plus a doubled-root half — `f = g + u`
with `g` annihilated by the clean window alone and `u` by the doubled root alone. The
Bézout coefficients are EXECUTED, not cited: the preimage amplitudes `h i / (v i - mu)²`
are the inverse of the doubled-root operator on each clean voice, which exists exactly
because the doubled root shares no root with the clean window (the coprimality
hypothesis `hν` — the split's one load-bearing input). -/
theorem r297_mixed_split (c : ℕ → F) (d : ℕ) (mu : F) (f : ℕ → F) (v : Fin d → F)
    (hroots : ∀ i : Fin d, v i ^ d + ∑ j ∈ Finset.range d, c j * v i ^ j = 0)
    (hdist : ∀ i j : Fin d, i ≠ j → v i ≠ v j)
    (hν : ∀ i : Fin d, mu ≠ v i)
    (hf : MixedAnn c d mu f) :
    ∃ g u : ℕ → F, Annihilated c d g ∧ Annihilated (dbl mu) 2 u ∧ ∀ k, f k = g k + u k := by
  -- the second difference is clean: R294's closed form gives its amplitudes
  have hfa : Annihilated c d (dd2 mu f) := hf
  obtain ⟨h, hh⟩ := r294_closed_form c v hroots hdist (dd2 mu f) hfa
  -- the preimage amplitudes: the Bézout coefficients, executed
  have hvoice : ∀ (i : Fin d) (k : ℕ),
      dd2 mu (fun k => (h i / (v i - mu) ^ 2) * v i ^ k) k = h i * v i ^ k := by
    intro i k
    have hv : v i - mu ≠ 0 := fun hcon => hν i (eq_of_sub_eq_zero hcon).symm
    have hne := pow_ne_zero 2 hv
    have hcan : (h i / (v i - mu) ^ 2) * (v i - mu) ^ 2 = h i := by
      rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hne, mul_one]
    have hgeom := dd2_geom mu (v i) (h i / (v i - mu) ^ 2) k
    rw [hgeom, hcan]
  refine ⟨fun k => ∑ i : Fin d, (h i / (v i - mu) ^ 2) * v i ^ k,
    fun k => f k - ∑ i : Fin d, (h i / (v i - mu) ^ 2) * v i ^ k, ?_, ?_, ?_⟩
  · -- the clean half: a sum of clean geometric voices
    refine annihilated_finset_sum c d
      (fun i k => (h i / (v i - mu) ^ 2) * v i ^ k) Finset.univ ?_
    intro i _
    exact geom_annihilated c d _ (v i) (hroots i)
  · -- the toll half: its second difference vanishes (the preimage inverts the operator)
    rw [dbl_iff_dd2]
    intro k
    have hdd : dd2 mu (fun k => f k - ∑ i : Fin d, (h i / (v i - mu) ^ 2) * v i ^ k) k
        = dd2 mu f k
          - dd2 mu (fun k => ∑ i : Fin d, (h i / (v i - mu) ^ 2) * v i ^ k) k :=
      dd2_sub mu f (fun k => ∑ i : Fin d, (h i / (v i - mu) ^ 2) * v i ^ k) k
    have hsum : dd2 mu (fun k => ∑ i : Fin d, (h i / (v i - mu) ^ 2) * v i ^ k) k
        = ∑ i : Fin d, dd2 mu (fun k => (h i / (v i - mu) ^ 2) * v i ^ k) k :=
      dd2_finset_sum mu (fun i k => (h i / (v i - mu) ^ 2) * v i ^ k) Finset.univ k
    rw [hdd, hsum, Finset.sum_congr rfl (fun i _ => hvoice i k), ← hh k]
    ring
  · -- the assembly: f is the sum of its halves
    intro k
    ring

/-- THE MIXED CLOSED FORM: when the doubled root is nonzero, the split sharpens to the
amplitude statement — every mixed sequence is a sum of clean geometric voices plus ONE
Jordan block `(α + β·k)·mu^k`. THE FUSED BOOK LAW: the clean half (R294/R295) and the
Jordan half (R296) in one closed form. -/
theorem r297_mixed_closed_form (c : ℕ → F) (d : ℕ) (mu : F) (f : ℕ → F) (v : Fin d → F)
    (hroots : ∀ i : Fin d, v i ^ d + ∑ j ∈ Finset.range d, c j * v i ^ j = 0)
    (hdist : ∀ i j : Fin d, i ≠ j → v i ≠ v j)
    (hν : ∀ i : Fin d, mu ≠ v i) (hmu : mu ≠ 0)
    (hf : MixedAnn c d mu f) :
    ∃ (a : Fin d → F) (α β : F),
      ∀ k, f k = (∑ i : Fin d, a i * v i ^ k) + (α + β * k) * mu ^ k := by
  obtain ⟨g, u, hg, hu, hsplit⟩ := r297_mixed_split c d mu f v hroots hdist hν hf
  obtain ⟨a, ha⟩ := r294_closed_form c v hroots hdist g hg
  obtain ⟨α, β, hblock⟩ := r296_jordan_two mu u hmu hu
  refine ⟨a, α, β, fun k => ?_⟩
  rw [hsplit k, ha k, hblock k]

/-! ## Section C — the fused uniformity (the general-family book law, over ℂ) -/

/-- THE GENERAL-FAMILY TOLL LAW: one mixed sequence, one toll — `|f k| ≤ C·(k+1)·ρ^k`.
The clean half pays no toll (R295's sequence-level law), the doubled half pays exactly
one (k+1) (R296's accounting), and the family carries the sum: R296's two capstones
fused into one statement. The nilpotent doubled root (mu = 0) is covered through
r296_jordan_contraction's own nilpotent branch — no exception needed. -/
theorem r297_mixed_contraction (c : ℕ → ℂ) (d : ℕ) (mu : ℂ) (f : ℕ → ℂ) (v : Fin d → ℂ)
    (hroots : ∀ i : Fin d, v i ^ d + ∑ j ∈ Finset.range d, c j * v i ^ j = 0)
    (hdist : ∀ i j : Fin d, i ≠ j → v i ≠ v j)
    (hν : ∀ i : Fin d, mu ≠ v i)
    (hf : MixedAnn c d mu f) (ρ : ℝ) (hρ : 0 < ρ)
    (hmu : ‖mu‖ ≤ ρ) (hρv : ∀ i : Fin d, ‖v i‖ ≤ ρ) :
    ∃ C : ℝ, ∀ k, ‖f k‖ ≤ C * ((k : ℝ) + 1) * ρ ^ k := by
  obtain ⟨g, u, hg, hu, hsplit⟩ := r297_mixed_split c d mu f v hroots hdist hν hf
  obtain ⟨A, hA⟩ := r296_clean_contraction c g hg v hroots hdist ρ hρv
  obtain ⟨B, hB⟩ := r296_jordan_contraction mu u ρ hρ hmu hu
  -- normalize the constants nonnegative (|A| and |B| carry the same bounds)
  have hA2 : ∀ j, ‖g j‖ ≤ |A| * ((j : ℝ) + 1) * ρ ^ j := by
    intro j
    have hj0 : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg j
    have hj1 : (1 : ℝ) ≤ ((j : ℝ) + 1) := by linarith
    have hjρ : (0 : ℝ) ≤ ρ ^ j := by positivity
    have hjp : (1 : ℝ) * ρ ^ j ≤ ((j : ℝ) + 1) * ρ ^ j :=
      mul_le_mul_of_nonneg_right hj1 hjρ
    have hA1 : ‖g j‖ ≤ |A| * ρ ^ j := by
      have hAj := hA j
      calc ‖g j‖ ≤ A * ρ ^ j := hAj
        _ ≤ |A| * ρ ^ j := mul_le_mul_of_nonneg_right (le_abs_self A) hjρ
    calc ‖g j‖ ≤ |A| * ρ ^ j := hA1
      _ = |A| * (1 * ρ ^ j) := by ring
      _ ≤ |A| * (((j : ℝ) + 1) * ρ ^ j) :=
          mul_le_mul_of_nonneg_left hjp (abs_nonneg A)
      _ = |A| * ((j : ℝ) + 1) * ρ ^ j := by ring
  have hB2 : ∀ j, ‖u j‖ ≤ |B| * ((j : ℝ) + 1) * ρ ^ j := by
    intro j
    have hj0 : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg j
    have hj1 : (1 : ℝ) ≤ ((j : ℝ) + 1) := by linarith
    have hjρ : (0 : ℝ) ≤ ρ ^ j := by positivity
    have hjt : (0 : ℝ) ≤ ((j : ℝ) + 1) := by linarith
    have hBj := hB j
    calc ‖u j‖ ≤ B * ((j : ℝ) + 1) * ρ ^ j := hBj
      _ ≤ |B| * ((j : ℝ) + 1) * ρ ^ j :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self B) hjt) hjρ
  refine ⟨|A| + |B|, fun k => ?_⟩
  calc ‖f k‖ = ‖g k + u k‖ := by rw [hsplit k]
    _ ≤ ‖g k‖ + ‖u k‖ := norm_add_le _ _
    _ ≤ (|A| * ((k : ℝ) + 1) * ρ ^ k) + (|B| * ((k : ℝ) + 1) * ρ ^ k) :=
        add_le_add (hA2 k) (hB2 k)
    _ = (|A| + |B|) * ((k : ℝ) + 1) * ρ ^ k := by ring

/-- THE FUSED UNIFORMITY-IN-L: every scale's mixed book — clean half `c i` with root
splitting `v i`, doubled root `mu i` — obeys `|f i k| ≤ C i·(k+1)·ρ^k` under ONE ρ for
the whole family. THE GENERAL-FAMILY BOOK LAW: the toll (k+1) is carried exactly where
the doubled roots live, at every scale, forever — R296's two capstones, one statement. -/
theorem r297_uniform_mixed_in_L {ι : Type*} (d : ι → ℕ) (c : ι → ℕ → ℂ)
    (mu : ι → ℂ) (v : ∀ i, Fin (d i) → ℂ) (f : ι → ℕ → ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (hroots : ∀ i (j : Fin (d i)),
      v i j ^ (d i) + ∑ r ∈ Finset.range (d i), c i r * v i j ^ r = 0)
    (hdist : ∀ i (j j' : Fin (d i)), j ≠ j' → v i j ≠ v i j')
    (hν : ∀ i (j : Fin (d i)), mu i ≠ v i j)
    (hmu : ∀ i, ‖mu i‖ ≤ ρ)
    (hρv : ∀ i (j : Fin (d i)), ‖v i j‖ ≤ ρ)
    (hann : ∀ i, MixedAnn (c i) (d i) (mu i) (f i)) :
    ∃ C : ι → ℝ, ∀ i k, ‖f i k‖ ≤ C i * ((k : ℝ) + 1) * ρ ^ k := by
  have hall : ∀ i : ι, ∃ C : ℝ, ∀ k,
      ‖f i k‖ ≤ C * ((k : ℝ) + 1) * ρ ^ k := by
    intro i
    exact r297_mixed_contraction (c i) (d i) (mu i) (f i) (v i) (hroots i) (hdist i)
      (hν i) (hann i) ρ hρ (hmu i) (hρv i)
  choose C hC using hall
  exact ⟨C, hC⟩

/-! ## Section D — the witness and the data teeth -/

/-- THE CLEAN PART OF THE WITNESS: the second difference of the 0-voice vanishes from
the first step on (the mixed window at depth 1 tests exactly the positive indices). -/
theorem witness_clean_dd2 (j : ℕ) (hj : 1 ≤ j) :
    dd2 (8 : ℤ) (fun k => 2 * (0 : ℤ) ^ k) j = 0 := by
  show 2 * (0 : ℤ) ^ (j + 2) + ((8 : ℤ) ^ 2 * (2 * (0 : ℤ) ^ j)
      + (-2 * (8 : ℤ)) * (2 * (0 : ℤ) ^ (j + 1))) = 0
  rw [zero_pow (by omega), zero_pow (by omega), zero_pow (by omega)]
  ring

/-- THE BOTH-HALVES WITNESS (symbolic, non-vacuity): `2·0^k + (3 + 5k)·8^k` is
mixed-annihilated at the clean window X (the depth-1 zero window) with doubled root 8 —
the clean voice ALIVE (amplitude 2 at the root 0) beside the Jordan voice ALIVE
(block amplitudes 3 and 5): the mixed family is neither the clean family nor the block
family, and the fusion carries both voices at once. -/
theorem r297_witness_mixed :
    MixedAnn (fun _ => (0 : ℤ)) 1 (8 : ℤ)
      (fun k => 2 * (0 : ℤ) ^ k + (3 + 5 * k) * (8 : ℤ) ^ k) := by
  have htoll : ∀ j, dd2 (8 : ℤ) (fun k => (3 + 5 * k) * (8 : ℤ) ^ k) j = 0 := fun j =>
    (dbl_iff_dd2 (8 : ℤ) (fun k => (3 + 5 * k) * (8 : ℤ) ^ k)).mp
      (r297_block_ann (8 : ℤ) 3 5) j
  intro k
  have hsplit : dd2 (8 : ℤ) (fun k => 2 * (0 : ℤ) ^ k + (3 + 5 * k) * (8 : ℤ) ^ k) (k + 1)
      = dd2 (8 : ℤ) (fun k => 2 * (0 : ℤ) ^ k) (k + 1)
          + dd2 (8 : ℤ) (fun k => (3 + 5 * k) * (8 : ℤ) ^ k) (k + 1) :=
    dd2_add (8 : ℤ) (fun k => 2 * (0 : ℤ) ^ k) (fun k => (3 + 5 * k) * (8 : ℤ) ^ k) (k + 1)
  show dd2 (8 : ℤ) (fun k => 2 * (0 : ℤ) ^ k + (3 + 5 * k) * (8 : ℤ) ^ k) (k + 1)
      + ∑ i ∈ Finset.range 1, (fun _ => (0 : ℤ)) i
          * dd2 (8 : ℤ) (fun k => 2 * (0 : ℤ) ^ k + (3 + 5 * k) * (8 : ℤ) ^ k) (k + i) = 0
  rw [hsplit, witness_clean_dd2 (k + 1) (Nat.le_add_left 1 k), htoll (k + 1)]
  simp

/-- THE MIXED WINDOW TOOTH: the x0 = 1 book — R295's sixteen certified values — satisfies
the mixed window at the clean half X and the doubled root 8: the composed window
`book(k+3) - 16·book(k+2) + 64·book(k+1) = 0` on the whole certified overlap
(kernel decide). The book lives in the mixed family. -/
theorem r297_x1_mixed_data :
    (List.range 13).all (fun k =>
      decide (SquarefreeBooks.x1Book.getD (k + 3) 0
        - 16 * SquarefreeBooks.x1Book.getD (k + 2) 0
        + 64 * SquarefreeBooks.x1Book.getD (k + 1) 0 = 0)) = true := by
  decide

/-- THE ONE-SIDED SPLIT TOOTH: the book's mixed amplitudes — clean voice at the root 0
with amplitude ZERO, Jordan voice at the root 8 with block amplitudes (8, 0) — reproduce
the book on the whole certified window (kernel decide): the CRT split of the data is
ONE-SIDED, the clean half empty, the toll amplitude dead. This is R296's accounting
(the amplitude numerator 64 - 8·8 = 0) derived through the mixed window — the CRT voice
of R295's collapse. -/
theorem r297_x1_split_data :
    (List.range 16).all (fun k =>
      decide (0 * (0 : ℤ) ^ k + (8 + 0 * k) * (8 : ℤ) ^ k
        = SquarefreeBooks.x1Book.getD k 0)) = true := by
  decide

/-
### The notary (axiom audit) — 16 public theorems, every one audited in-module.
Expected: [propext, Classical.choice, Quot.sound] only.
-/

#print axioms dbl_iff_dd2
#print axioms dd2_add
#print axioms dd2_sub
#print axioms dd2_finset_sum
#print axioms dd2_geom
#print axioms r297_geom_mixed
#print axioms r297_one_sided
#print axioms r297_block_ann
#print axioms r297_mixed_split
#print axioms r297_mixed_closed_form
#print axioms r297_mixed_contraction
#print axioms r297_uniform_mixed_in_L
#print axioms witness_clean_dd2
#print axioms r297_witness_mixed
#print axioms r297_x1_mixed_data
#print axioms r297_x1_split_data

end MixedBooks
