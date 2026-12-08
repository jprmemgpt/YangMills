/-
R294 — THE PHASE 2 COMPANION-SPECTRUM GROUNDWORK (the uniformity-in-L engine, second stone)
=============================================================================================

YangMills/DualBook/CompanionSpectrum.lean — namespace CompanionSpectrum

open scoped Polynomial Matrix — baseline 2f759d7
(R293, 109/109 green, notary 21/21 clean) — +1 import to FullComposite expecting 110/110.

THE STONE (one idea). R292 collapsed every slab ladder into ONE finite dynamical system:
the book window vectors `v k j = book (k + j)` obey `v (k+1) = C * v k` for the companion
`C` of any annihilator of the step matrix, and R293 sealed the DP-equals-trace bridge so
the flat sweep and the twisted trace are the same sequence. R294 carries that orbit into
the spectral/contraction machinery: the ladder's dynamics ARE the roots' multiplication
table, and the book is a finite sum of geometrics.

  (A) THE SEQUENCE THEORY (first principles, one recurrence). `Annihilated c d f` is the
      recurrence `f (k + d) + ∑ i < d, c i * f (k + i) = 0` — R292's ladder law with the
      matrix removed. Annihilation is linear (sums), transports through ring homomorphisms
      (evaluation slices), and — the key structural fact — a sequence is PINNED by its
      first `d` values: two annihilated sequences agreeing on a window agree everywhere
      (`annihilated_ext`, pure induction).
  (B) THE SPECTRUM. If `λ` is a root of the annihilator polynomial
      `X ^ d + ∑ i < d, c i * X ^ i`, then the Vandermonde vector `(1, λ, …, λ^(d-1))`
      is a RIGHT EIGENVECTOR of the companion (`companion_eigenvector`) — the companion's
      eigenbasis is the Vandermonde matrix `V j i = λ i ^ j`, and the whole
      diagonalization is one identity: `C * V = V * diag λ` (`companion_mul_vand`).
      Distinct roots make `V` invertible (`vand_det_ne_zero`, one Mathlib determinant).
  (C) THE CLOSED FORM. For any annihilated sequence `f` and any splitting of the
      annihilator into `d` distinct roots, there exist amplitudes `a` with
      `f k = ∑ i, a i * lam i ^ k` for EVERY k (`r294_closed_form`): the geometric atoms
      are annihilated (the root law), the amplitudes solve one Vandermonde system
      (the inverse eigenvector matrix applied to the window), and the window pins the
      rest (uniqueness). The whole infinite ladder is `d` growth rates and `d` amplitudes.
  (D) THE CONTRACTION LAW (the Ruelle-Balaban dominance foundation, priced at the finite
      companion). Over ℂ, if every root's magnitude is at most `ρ`, then
      `|f k| ≤ (∑ |a i|) * ρ ^ k` (`r294_contraction`): growth is governed by the
      spectral radius alone — the object the per-scale Phase 2 machinery consumes.
  (E) THE BINDINGS. R292's `annihilator_recurrence` says every twisted-trace book is an
      annihilated sequence (`book_annihilated`); the charpoly coefficients annihilate it
      too (`book_charpoly_annihilated`); over any field the book has the spectral form
      (`r294_book_closed_form`); the Polynomial ℤ polynomial books of the concrete family,
      evaluated at any complex point x₀, become finite sums of geometrics
      (`r294_slice_closed_form` — the across-scales bridge); and the book's growth is
      at most `A * ρ ^ k` (`r294_book_contraction`).
  (F) THE MICRO-LADDER TEETH. The annihilator `X ^ 2 - 5 X + 6` (roots 2, 3) on the
      diagonal step matrix diag(2, 3): the whole machinery — annihilator, geometric
      atoms, window uniqueness — pins `Tr(D ^ k) = 2 ^ k + 3 ^ k` at EVERY k from the
      recurrence alone (`r294_micro_book_closed`), with four kernel-`decide` teeth
      (each a 2×2 integer computation, milliseconds — no heavy decide anywhere) and
      the 2×2 spectral identity decided outright (`r294_micro_spectral_decide`).

HONEST BORDERS (named debts, receipted in CompanionSpectrum_R294_receipt.txt).
1. The count identification (the torus configuration-count seam) is the NEXT rung's
   candidate; R294 deliberately does not touch it.
2. The roots enter as NAMED HYPOTHESES (the R283/R292 pattern): the Lean layer never
   computes a spectrum. The numeric preflight (r294_preflight.js, vaulted with this
   module) witnesses which hypotheses HOLD for the Ly = 3 family — and its exact
   finding (the window's discovery) is that the CHARPOLY has REPEATED ROOTS at
   integer x0: gcd(p, p') has degree 6 at x0 = 1 and degree 2 at x0 = 2, 3 (exact
   rational Euclid), so the distinct-roots hypothesis hdist is NOT witnessed by the
   charpoly. The SQUAREFREE PART q = p / gcd(p, p') is the distinct-root annihilator
   the closed form needs: q(S) = 0 holds EXACTLY (BigInt, scaled by the denominator
   lcm), q is integral, its roots are distinct (min gap 5.8..54.5 at x0 ∈ {2, 3}),
   and its closed form reproduces the exact books to 1e-10..1e-13 relative at every
   k checked — q witnesses Annihilated, hroots, and hdist TOGETHER. The books are
   still finite sums of geometrics; the repeated charpoly roots carry no extra book
   data. Phase 2's uniformity-in-L machinery must digest exactly this: Jordan
   blocks at the doubled roots, squarefree amplitudes elsewhere.
3. Uniformity-in-L itself (ρ(L) bounded across scales) is Phase 2's target, not this
   stone's claim: R294 builds the per-scale spectral object and the contraction law
   that the uniformity statement will quantify over.

HOUSE RULES. 0 errors, 0 warnings, 0 sorry, standard axioms
[propext, Classical.choice, Quot.sound] only. No heavy `decide` (the four micro teeth
are 2×2 integer kernel checks, milliseconds). Pure symbolic induction throughout;
compiles in seconds. Import: the R292 module (which carries Mathlib); nothing else.
-/

import YangMills.DualBook.TransferLadder

set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

namespace CompanionSpectrum

/-! ## Section A — the sequence theory (first principles, one recurrence) -/

section Sequences

variable {R : Type*} [CommRing R]

/-- The Phase 2 object: a sequence annihilated by the coefficient vector `c`,
i.e. satisfying `f (k + d) + ∑ i < d, c i * f (k + i) = 0` for every `k`.
R292's `annihilator_recurrence` says every twisted-trace book is such a sequence. -/
def Annihilated (c : ℕ → R) (d : ℕ) (f : ℕ → R) : Prop :=
  ∀ k, f (k + d) + ∑ i ∈ Finset.range d, c i * f (k + i) = 0

/-- The zero sequence is annihilated. -/
theorem annihilated_zero (c : ℕ → R) (d : ℕ) : Annihilated c d (fun _ => 0) := by
  intro k; simp

/-- Annihilation is linear: the sum of two annihilated sequences is annihilated. -/
theorem annihilated_add (c : ℕ → R) (d : ℕ) (s t : ℕ → R)
    (hs : Annihilated c d s) (ht : Annihilated c d t) :
    Annihilated c d (fun k => s k + t k) := by
  intro k
  have h1 := hs k
  have h2 := ht k
  show s (k + d) + t (k + d)
      + ∑ i ∈ Finset.range d, c i * (s (k + i) + t (k + i)) = 0
  have hsd : ∑ i ∈ Finset.range d, c i * (s (k + i) + t (k + i))
      = ∑ i ∈ Finset.range d, c i * s (k + i)
          + ∑ i ∈ Finset.range d, c i * t (k + i) := by
    simp only [mul_add]
    rw [Finset.sum_add_distrib]
  calc s (k + d) + t (k + d) + ∑ i ∈ Finset.range d, c i * (s (k + i) + t (k + i))
      = (s (k + d) + ∑ i ∈ Finset.range d, c i * s (k + i))
          + (t (k + d) + ∑ i ∈ Finset.range d, c i * t (k + i)) := by
        rw [hsd]; ring
    _ = 0 + 0 := by rw [h1, h2]
    _ = 0 := by ring

/-- Annihilation respects finite sums (the linearity that assembles closed forms). -/
theorem annihilated_finset_sum {α : Type*} (c : ℕ → R) (d : ℕ) (s : α → ℕ → R)
    (S : Finset α) (hs : ∀ i ∈ S, Annihilated c d (s i)) :
    Annihilated c d (fun k => ∑ i ∈ S, s i k) := by
  classical
  revert hs
  induction S using Finset.induction with
  | empty => intro hs k; simp
  | insert a S' h ih =>
      intro hs
      simp only [Finset.sum_insert h]
      exact annihilated_add c d (s a) (fun k => ∑ i ∈ S', s i k)
        (hs a (Finset.mem_insert_self a S'))
        (ih fun i hi => hs i (Finset.mem_insert_of_mem hi))

/-- Annihilation transports through ring homomorphisms — the evaluation-slice bridge:
what holds over Polynomial ℤ holds, evaluated, over any ring. -/
theorem annihilated_map {S : Type*} [CommRing S] (φ : R →+* S) (c : ℕ → R) (d : ℕ)
    (f : ℕ → R) (hf : Annihilated c d f) :
    Annihilated (fun i => φ (c i)) d (fun k => φ (f k)) := by
  intro k
  have hsum : ∑ i ∈ Finset.range d, φ (c i) * φ (f (k + i))
      = φ (∑ i ∈ Finset.range d, c i * f (k + i)) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => (map_mul φ _ _).symm
  have h0 := hf k
  show φ (f (k + d)) + ∑ i ∈ Finset.range d, φ (c i) * φ (f (k + i)) = 0
  rw [hsum, ← map_add, h0, map_zero]

/-- THE ROOT LAW. If `λ` is a root of the annihilator polynomial
`X ^ d + ∑ i < d, c i * X ^ i`, then every geometric sequence `a * lam ^ k` is
annihilated: the spectrum's atoms. -/
theorem geom_annihilated (c : ℕ → R) (d : ℕ) (a lam : R)
    (hroot : lam ^ d + ∑ i ∈ Finset.range d, c i * lam ^ i = 0) :
    Annihilated c d (fun k => a * lam ^ k) := by
  intro k
  show a * lam ^ (k + d) + ∑ i ∈ Finset.range d, c i * (a * lam ^ (k + i)) = 0
  have e1 : ∀ i ∈ Finset.range d,
      c i * (a * lam ^ (k + i)) = a * lam ^ k * (c i * lam ^ i) := by
    intro i _
    rw [pow_add]
    ring
  have e2 : ∑ i ∈ Finset.range d, c i * (a * lam ^ (k + i))
      = a * lam ^ k * ∑ i ∈ Finset.range d, c i * lam ^ i := by
    rw [Finset.sum_congr rfl e1, Finset.mul_sum]
  have e3 : a * lam ^ (k + d) = a * lam ^ k * lam ^ d := by rw [pow_add]; ring
  rw [e3, e2, ← mul_add, hroot, mul_zero]

/-- THE WINDOW STEP: agreement on one window propagates to the next. Both sequences
obey the same recurrence, so the window decides the future. -/
theorem annihilated_window_step (c : ℕ → R) (d : ℕ) (s t : ℕ → R)
    (hs : Annihilated c d s) (ht : Annihilated c d t) (k : ℕ)
    (hw : ∀ j, j < d → s (k + j) = t (k + j)) :
    ∀ j, j < d → s (k + 1 + j) = t (k + 1 + j) := by
  intro j hj
  by_cases h : j + 1 < d
  · have e : k + 1 + j = k + (j + 1) := by omega
    rw [e]
    exact hw (j + 1) h
  · have hlast : j + 1 = d := by omega
    have e : k + 1 + j = k + d := by omega
    rw [e]
    have h1 := hs k
    have h2 := ht k
    have hsum : ∑ i ∈ Finset.range d, c i * s (k + i)
        = ∑ i ∈ Finset.range d, c i * t (k + i) :=
      Finset.sum_congr rfl fun i hi =>
        congrArg (fun g => c i * g) (hw i (Finset.mem_range.mp hi))
    rw [eq_neg_of_add_eq_zero_left h1, eq_neg_of_add_eq_zero_left h2, hsum]

/-- THE UNIQUENESS LAW. Two annihilated sequences that agree on the first `d`
values agree everywhere: the window pins the whole future — the induction that
makes every closed form honest. -/
theorem annihilated_ext (c : ℕ → R) (d : ℕ) (s t : ℕ → R)
    (hs : Annihilated c d s) (ht : Annihilated c d t)
    (hw : ∀ j, j < d → s j = t j) : ∀ k, s k = t k := by
  by_cases hd : d = 0
  · subst hd
    have e0s : ∀ k, s k = 0 := fun k => by have := hs k; simpa using this
    have e0t : ∀ k, t k = 0 := fun k => by have := ht k; simpa using this
    intro k; rw [e0s k, e0t k]
  · have key : ∀ k, (∀ j, j < d → s (k + j) = t (k + j)) →
      ∀ j, j < d → s (k + 1 + j) = t (k + 1 + j) :=
      annihilated_window_step c d s t hs ht
    have hall : ∀ k, ∀ j, j < d → s (k + j) = t (k + j) := by
      intro k
      induction k with
      | zero => intro j hj; simpa using hw j hj
      | succ k ih => exact key k ih
    intro k
    exact hall k 0 (Nat.pos_of_ne_zero hd)

end Sequences

/-! ## Section B — the companion's spectrum (the Vandermonde eigenbasis) -/

section Spectrum

variable {F : Type*} [Field F]

/-- The Vandermonde matrix of the roots — the eigenvector matrix of the companion. -/
def vand {R : Type*} [CommRing R] {d : ℕ} (v : Fin d → R) : Matrix (Fin d) (Fin d) R :=
  Matrix.of fun i j => v j ^ (i : ℕ)

/-- The companion's EIGEN-PAIR LAW. For every root `λ` of the annihilator, the
Vandermonde vector `(1, λ, …, λ ^ (d-1))` is a right eigenvector of the companion
with eigenvalue `λ`: the companion's eigenbasis is the Vandermonde basis, by
definition of the companion, no Cayley-Hamilton needed. -/
theorem companion_eigenvector {d : ℕ} (c : ℕ → F) (lam : F)
    (hroot : lam ^ d + ∑ i ∈ Finset.range d, c i * lam ^ i = 0) (j : Fin d) :
    ∑ i : Fin d, (TransferLadder.companion (R := F) c) j i * lam ^ (i : ℕ)
      = lam * lam ^ (j : ℕ) := by
  by_cases hj : (j : ℕ) + 1 < d
  · rw [Finset.sum_eq_single_of_mem (⟨(j : ℕ) + 1, by omega⟩ : Fin d) (Finset.mem_univ _)
      (fun i _ hne => by
        have h0 : (TransferLadder.companion (R := F) c) j i = 0 := by
          have hne' : (i : ℕ) ≠ (j : ℕ) + 1 := fun h => hne (Fin.val_injective h)
          simp only [TransferLadder.companion, Matrix.of_apply, hj, hne', ↓reduceIte]
        rw [h0, zero_mul])]
    simp only [TransferLadder.companion, Matrix.of_apply, hj, ↓reduceIte, one_mul]
    rw [pow_succ lam (j : ℕ)]
    ring
  · have hlast : (j : ℕ) + 1 = d := by omega
    have hrow : ∀ i : Fin d,
        (TransferLadder.companion (R := F) c) j i = -c (i : ℕ) := fun i => by
      simp only [TransferLadder.companion, Matrix.of_apply, hj, ↓reduceIte]
    rw [Finset.sum_congr rfl (fun i _ => by rw [hrow i, neg_mul]), Finset.sum_neg_distrib]
    have hs : ∑ i : Fin d, c (i : ℕ) * lam ^ (i : ℕ)
        = ∑ i ∈ Finset.range d, c i * lam ^ i :=
      Fin.sum_univ_eq_sum_range (fun i => c i * lam ^ i) d
    rw [hs, ← eq_neg_of_add_eq_zero_left hroot]
    have he : lam ^ d = lam ^ ((j : ℕ) + 1) := by rw [hlast]
    rw [he, pow_succ lam (j : ℕ)]
    ring

/-- THE SPECTRAL IDENTITY: the companion acts on the Vandermonde matrix exactly as the
diagonal of the roots — `C * V = V * diag λ`. One identity carries the whole
diagonalization: the ladder's dynamics are the roots' multiplication table. -/
theorem companion_mul_vand {d : ℕ} (c : ℕ → F) (v : Fin d → F)
    (hroots : ∀ i : Fin d, v i ^ d + ∑ j ∈ Finset.range d, c j * v i ^ j = 0) :
    (TransferLadder.companion (R := F) c) * vand v
      = (vand v) * Matrix.diagonal v := by
  ext j i
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hL : ∑ m : Fin d, (TransferLadder.companion (R := F) c) j m * (vand v) m i
      = v i * (vand v) j i := companion_eigenvector c (v i) (hroots i) j
  have hR : ∑ m : Fin d, (vand v) j m * (Matrix.diagonal v) m i
      = (vand v) j i * v i := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
      (fun m _ hne => by
        have h0 : (Matrix.diagonal v) m i = 0 := by
          simp only [Matrix.diagonal, Matrix.of_apply, hne, ↓reduceIte]
        rw [h0, mul_zero])]
    simp only [Matrix.diagonal, Matrix.of_apply, ↓reduceIte]
  rw [hL, hR]
  exact mul_comm _ _

/-- Distinct roots make the Vandermonde eigenvector matrix invertible
(the one Mathlib determinant this module stands on). -/
theorem vand_det_ne_zero {d : ℕ} (v : Fin d → F)
    (hdist : ∀ i j : Fin d, i ≠ j → v i ≠ v j) : (vand v).det ≠ 0 := by
  have h1 : vand v = Matrix.transpose (Matrix.vandermonde v) := by
    ext i j; simp [vand, Matrix.vandermonde]
  rw [h1, Matrix.det_transpose, Matrix.det_vandermonde]
  refine Finset.prod_ne_zero_iff.mpr fun x _ =>
    Finset.prod_ne_zero_iff.mpr fun y hy => ?_
  have hlt : x < y := Finset.mem_Ioi.mp hy
  exact sub_ne_zero.mpr (hdist y x (ne_of_gt hlt))

/-! ### The closed form -/

/-- Matrix-vector associativity, hand-rolled (zero API risk: `M *ᵥ (N *ᵥ w) = (M * N) *ᵥ w`). -/
private lemma mulVec_mulVec' {d : ℕ} (M N : Matrix (Fin d) (Fin d) F) (w : Fin d → F) :
    Matrix.mulVec M (Matrix.mulVec N w) = Matrix.mulVec (M * N) w := by
  funext i
  have hL : Matrix.mulVec M (Matrix.mulVec N w) i = ∑ j : Fin d, M i j * ∑ k : Fin d, N j k * w k := by
    simp only [Matrix.mulVec, dotProduct]
  have hR : Matrix.mulVec (M * N) w i = ∑ k : Fin d, (∑ j : Fin d, M i j * N j k) * w k := by
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply]
  rw [hL, hR]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring

/-- The identity matrix acts as the identity on vectors (hand-rolled, zero API risk). -/
private lemma one_mulVec' {d : ℕ} (w : Fin d → F) :
    Matrix.mulVec (1 : Matrix (Fin d) (Fin d) F) w = w := by
  funext i
  have h : Matrix.mulVec (1 : Matrix (Fin d) (Fin d) F) w i
      = ∑ j : Fin d, (if i = j then 1 else 0) * w j := by
    simp only [Matrix.mulVec, dotProduct, Matrix.one_apply]
  rw [h]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
    (fun j _ hne => by simp [Ne.symm hne])]
  simp

/-- THE CLOSED FORM. Let the annihilator polynomial split into `d` distinct roots.
Then every annihilated sequence — every book of the ladder — is a finite sum of
geometric sequences, one per root: `f k = ∑ i, a i * lam i ^ k`. The amplitudes solve
ONE Vandermonde system (the inverse eigenvector matrix applied to the window);
uniqueness pins the rest. The whole infinite ladder is `d` growth rates and
`d` amplitudes. -/
theorem r294_closed_form {d : ℕ} (c : ℕ → F) (v : Fin d → F)
    (hroots : ∀ i : Fin d, v i ^ d + ∑ j ∈ Finset.range d, c j * v i ^ j = 0)
    (hdist : ∀ i j : Fin d, i ≠ j → v i ≠ v j)
    (f : ℕ → F) (hf : Annihilated c d f) :
    ∃ a : Fin d → F, ∀ k, f k = ∑ i : Fin d, a i * v i ^ k := by
  classical
  have hdet : (vand v).det ≠ 0 := vand_det_ne_zero v hdist
  have hinv : (vand v) * (vand v)⁻¹
      = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)
  -- the amplitude vector: the inverse eigenvector matrix applied to the window
  have hm : Matrix.mulVec (vand v) (Matrix.mulVec (vand v)⁻¹ (fun j : Fin d => f (j : ℕ)))
      = (fun j : Fin d => f (j : ℕ)) := by
    rw [mulVec_mulVec' (vand v) (vand v)⁻¹ (fun j : Fin d => f (j : ℕ)), hinv, one_mulVec']
  -- the geometric assembly is annihilated (the root law + linearity)
  have hg : Annihilated c d (fun k => ∑ i : Fin d,
      Matrix.mulVec (vand v)⁻¹ (fun j : Fin d => f (j : ℕ)) i * v i ^ k) := by
    refine annihilated_finset_sum c d
      (fun i k => Matrix.mulVec (vand v)⁻¹ (fun j : Fin d => f (j : ℕ)) i * v i ^ k) (Finset.univ)
      (fun i _ => geom_annihilated c d _ (v i) (hroots i))
  -- the window agrees (the Vandermonde solve)
  have hwin : ∀ j, j < d → f j = ∑ i : Fin d,
      Matrix.mulVec (vand v)⁻¹ (fun j : Fin d => f (j : ℕ)) i * v i ^ j := by
    intro j hj
    have h : ∑ i : Fin d, v i ^ j * Matrix.mulVec (vand v)⁻¹ (fun j : Fin d => f (j : ℕ)) i = f j :=
      congrFun hm (⟨j, hj⟩ : Fin d)
    rw [← h]
    exact Finset.sum_congr rfl fun i _ => mul_comm (v i ^ j) _
  exact ⟨Matrix.mulVec (vand v)⁻¹ (fun j : Fin d => f (j : ℕ)),
    annihilated_ext c d f _ hf hg hwin⟩

end Spectrum

/-! ## Section C — the contraction law (the dominance foundation) -/

section Contraction

/-- The triangle inequality for finite sums of complex numbers. -/
private lemma abs_sum_le {ι : Type*} (s : Finset ι) (g : ι → ℂ) :
    ‖∑ i ∈ s, g i‖ ≤ ∑ i ∈ s, ‖g i‖ :=
  norm_sum_le s g

/-- THE CONTRACTION LAW (the Ruelle-Balaban dominance foundation, priced at the finite
companion). If every root's magnitude is at most `ρ`, then every closed-form value obeys
`‖∑ a i * lam i ^ k‖ ≤ (∑ ‖a i‖) * ρ ^ k`: growth is governed by the spectral radius alone. -/
theorem r294_contraction {ι : Type*} (a lam : ι → ℂ) (s : Finset ι) (ρ : ℝ)
    (hρ : ∀ i ∈ s, ‖lam i‖ ≤ ρ) (k : ℕ) :
    ‖∑ i ∈ s, a i * lam i ^ k‖
      ≤ (∑ i ∈ s, ‖a i‖) * ρ ^ k := by
  have h1 : ‖∑ i ∈ s, a i * lam i ^ k‖
      ≤ ∑ i ∈ s, ‖a i * lam i ^ k‖ := abs_sum_le _ _
  have h2 : ∑ i ∈ s, ‖a i * lam i ^ k‖
      = ∑ i ∈ s, ‖a i‖ * ‖lam i‖ ^ k :=
    Finset.sum_congr rfl fun i _ => by rw [norm_mul, norm_pow]
  have h3 : ∑ i ∈ s, ‖a i‖ * ‖lam i‖ ^ k
      ≤ ∑ i ∈ s, ‖a i‖ * ρ ^ k :=
    Finset.sum_le_sum fun i hi => by
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      exact pow_le_pow_left₀ (norm_nonneg _) (hρ i hi) k
  refine h1.trans ?_
  rw [h2]
  exact h3.trans_eq (Finset.sum_mul _ _ _).symm

end Contraction

/-! ## Section D — the bindings to the R292 ladder -/

section Bindings

variable {m : Type*} [Fintype m] [DecidableEq m] {R : Type*} [CommRing R]

/-- R292's ladder law, restated: every twisted-trace book is an annihilated sequence. -/
theorem book_annihilated (M N : Matrix m m R) (c : ℕ → R) (d : ℕ)
    (hann : M ^ d + ∑ i ∈ Finset.range d, c i • M ^ i = 0) :
    Annihilated c d (TransferLadder.book M N) :=
  fun k => TransferLadder.annihilator_recurrence M N c hann k

/-- The charpoly instance: the characteristic polynomial's coefficients annihilate
the book (R292's `book_charpoly_recurrence` in sequence form). -/
theorem book_charpoly_annihilated [Nontrivial R] (M N : Matrix m m R) :
    Annihilated M.charpoly.coeff M.charpoly.natDegree (TransferLadder.book M N) :=
  fun k => TransferLadder.book_charpoly_recurrence M N k

/-- THE BOOK'S SPECTRAL FORM. Over any field, if the step matrix's annihilator splits
into `d` distinct roots, the book is a finite sum of geometrics — R292's orbit and
R294's closed form composed. -/
theorem r294_book_closed_form {d : ℕ} {F : Type*} [Field F]
    (M N : Matrix m m F) (c : ℕ → F)
    (hann : M ^ d + ∑ i ∈ Finset.range d, c i • M ^ i = 0)
    (v : Fin d → F) (hroots : ∀ i : Fin d, v i ^ d + ∑ j ∈ Finset.range d, c j * v i ^ j = 0)
    (hdist : ∀ i j : Fin d, i ≠ j → v i ≠ v j) :
    ∃ a : Fin d → F, ∀ k, TransferLadder.book M N k = ∑ i : Fin d, a i * v i ^ k :=
  r294_closed_form c v hroots hdist _ (book_annihilated M N c d hann)

/-- THE ACROSS-SCALES BRIDGE. The polynomial book of the concrete family, evaluated
at any complex point `x₀`, becomes a finite sum of geometrics: each scale's spectral
data rides the same companion law, through the evaluation homomorphism. -/
theorem r294_slice_closed_form {d : ℕ} (M N : Matrix m m (Polynomial ℤ))
    (c : ℕ → Polynomial ℤ) (hann : M ^ d + ∑ i ∈ Finset.range d, c i • M ^ i = 0)
    (x₀ : ℂ) (v : Fin d → ℂ)
    (hroots : ∀ i : Fin d, v i ^ d + ∑ j ∈ Finset.range d,
      (Polynomial.eval₂RingHom (algebraMap ℤ ℂ) x₀) (c j) * v i ^ j = 0)
    (hdist : ∀ i j : Fin d, i ≠ j → v i ≠ v j) :
    ∃ a : Fin d → ℂ, ∀ k,
      (Polynomial.eval₂RingHom (algebraMap ℤ ℂ) x₀) (TransferLadder.book M N k)
        = ∑ i : Fin d, a i * v i ^ k := by
  have hf := annihilated_map (Polynomial.eval₂RingHom (algebraMap ℤ ℂ) x₀) c d
    (TransferLadder.book M N) (book_annihilated M N c d hann)
  exact r294_closed_form _ v hroots hdist _ hf

/-- THE DOMINANCE FOUNDATION: if the book's closed form has all root magnitudes at
most `ρ`, its growth is at most `A * ρ ^ k` — the finite object the Phase 2
contraction machinery across scales consumes. -/
theorem r294_book_contraction {d : ℕ} (M N : Matrix m m ℂ)
    (c : ℕ → ℂ) (hann : M ^ d + ∑ i ∈ Finset.range d, c i • M ^ i = 0)
    (v : Fin d → ℂ) (hroots : ∀ i : Fin d, v i ^ d + ∑ j ∈ Finset.range d, c j * v i ^ j = 0)
    (hdist : ∀ i j : Fin d, i ≠ j → v i ≠ v j) (ρ : ℝ)
    (hρ : ∀ i : Fin d, ‖v i‖ ≤ ρ) :
    ∃ A : ℝ, ∀ k, ‖TransferLadder.book M N k‖ ≤ A * ρ ^ k := by
  obtain ⟨a, ha⟩ := r294_book_closed_form M N c hann v hroots hdist
  refine ⟨∑ i : Fin d, ‖a i‖, fun k => ?_⟩
  rw [ha k]
  exact r294_contraction a v (Finset.univ) ρ (fun i _ => hρ i) k

end Bindings

/-! ## Section E — the micro-ladder (the whole machinery on one 2×2 book) -/

section Micro

/-- The micro annihilator: `X ^ 2 - 5 * X + 6`, roots 2 and 3. -/
def microC : ℕ → ℤ := fun i => if i = 0 then 6 else -5

/-- The micro roots: 2 and 3 (2-term integer kernel decides, milliseconds). -/
theorem r294_micro_root_two :
    (2 : ℤ) ^ 2 + ∑ i ∈ Finset.range 2, microC i * (2 : ℤ) ^ i = 0 := by
  decide

theorem r294_micro_root_three :
    (3 : ℤ) ^ 2 + ∑ i ∈ Finset.range 2, microC i * (3 : ℤ) ^ i = 0 := by
  decide

/-- The micro step matrix: diagonal (2, 3) — its annihilator is `microC`. -/
def microD : Fin 2 → ℤ := fun i => if i = 0 then 2 else 3

def microM : Matrix (Fin 2) (Fin 2) ℤ := Matrix.diagonal microD

/-- Kernel tooth (2×2 integer decide, milliseconds): the diagonal step matrix IS
annihilated by `microC` — `M ^ 2 - 5 * M + 6 * 1 = 0`. -/
theorem r294_micro_hann :
    microM ^ 2 + ∑ i ∈ Finset.range 2, microC i • microM ^ i = 0 := by
  decide

/-- THE WINDOW LAW, demonstrated: any integer sequence annihilated by `microC` with
window (2, 5) equals `2 ^ k + 3 ^ k` at EVERY k — the geometric atoms plus the
uniqueness induction, nothing else. -/
theorem r294_micro_window (f : ℕ → ℤ) (hf : Annihilated microC 2 f)
    (h0 : f 0 = 2) (h1 : f 1 = 5) : ∀ k, f k = (2 : ℤ) ^ k + (3 : ℤ) ^ k := by
  have hg : Annihilated microC 2 (fun k => (1 : ℤ) * (2 : ℤ) ^ k + (1 : ℤ) * (3 : ℤ) ^ k) :=
    annihilated_add microC 2 _ _
      (geom_annihilated microC 2 1 2 r294_micro_root_two)
      (geom_annihilated microC 2 1 3 r294_micro_root_three)
  have hg' : Annihilated microC 2 (fun k => (2 : ℤ) ^ k + (3 : ℤ) ^ k) := by simpa using hg
  refine annihilated_ext microC 2 f _ hf hg' (fun j hj => ?_)
  obtain hj' : j = 0 ∨ j = 1 := by omega
  rcases hj' with rfl | rfl
  · rw [h0]; norm_num
  · rw [h1]; norm_num

/-- THE DIAGONAL POWER LAW: powers of the diagonal step matrix stay diagonal, and the
diagonal entries are the root powers (pure induction; the micro spectral decay). -/
theorem r294_micro_pow (k : ℕ) : ∀ i j : Fin 2,
    (microM ^ k) i j = if i = j then (microD i) ^ k else 0 := by
  induction k with
  | zero =>
      intro i j
      by_cases hij : i = j
      · subst hij
        simp [pow_zero]
      · simp [pow_zero, hij]
  | succ k ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      by_cases hij : i = j
      · subst hij
        rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
          (fun b _ hbi => by
            rw [ih i b]; simp [Ne.symm hbi])]
        have hmi : microM i i = microD i := by simp [microM]
        rw [ih i i, hmi, pow_succ]
        simp
      · simp only [hij, ↓reduceIte]
        refine Finset.sum_eq_zero fun b _ => ?_
        by_cases hbj : b = j
        · have hne : ¬(i = b) := fun h => hij (h.trans hbj)
          rw [ih i b]; simp [hne]
        · have h0 : microM b j = 0 := by
            simp only [microM, Matrix.diagonal, Matrix.of_apply, hbj, ↓reduceIte]
          rw [h0, mul_zero]

/-- THE MICRO-LADDER TOOTH, end to end: the whole Phase 2 machinery — annihilator,
geometric atoms, window uniqueness — pins the trace book of the (2, 3) diagonal:
`Tr(D ^ k) = 2 ^ k + 3 ^ k` at EVERY ladder index, from the recurrence alone
(the two book teeth are 2×2 integer kernel decides, milliseconds). -/
theorem r294_micro_book_closed (k : ℕ) :
    TransferLadder.book microM (1 : Matrix (Fin 2) (Fin 2) ℤ) k
      = (2 : ℤ) ^ k + (3 : ℤ) ^ k := by
  have hf := book_annihilated microM (1 : Matrix (Fin 2) (Fin 2) ℤ) microC 2 r294_micro_hann
  have h0 : TransferLadder.book microM (1 : Matrix (Fin 2) (Fin 2) ℤ) 0 = 2 := by decide
  have h1 : TransferLadder.book microM (1 : Matrix (Fin 2) (Fin 2) ℤ) 1 = 5 := by decide
  exact r294_micro_window _ hf h0 h1 k

/-- Kernel tooth (2×2 integer decide): the spectral identity `C * V = V * diag` at the
micro scale — the companion of `microC`, the Vandermonde of (2, 3), checked outright. -/
theorem r294_micro_spectral_decide :
    (TransferLadder.companion (R := ℤ) microC) * vand microD
      = (vand microD) * Matrix.diagonal microD := by
  decide

end Micro

/-! ### The notary (axiom audit) -/

-- Section A (the sequence theory)
#print axioms annihilated_zero
#print axioms annihilated_add
#print axioms annihilated_finset_sum
#print axioms annihilated_map
#print axioms geom_annihilated
#print axioms annihilated_window_step
#print axioms annihilated_ext
-- Section B (the companion's spectrum)
#print axioms companion_eigenvector
#print axioms companion_mul_vand
#print axioms vand_det_ne_zero
#print axioms r294_closed_form
-- Section C (the contraction law)
#print axioms r294_contraction
-- Section D (the bindings)
#print axioms book_annihilated
#print axioms book_charpoly_annihilated
#print axioms r294_book_closed_form
#print axioms r294_slice_closed_form
#print axioms r294_book_contraction
-- Section E (the micro-ladder teeth)
#print axioms r294_micro_root_two
#print axioms r294_micro_root_three
#print axioms r294_micro_hann
#print axioms r294_micro_window
#print axioms r294_micro_pow
#print axioms r294_micro_book_closed
#print axioms r294_micro_spectral_decide

end CompanionSpectrum
