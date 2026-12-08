/-
R300 — THE MULTI-ROOT TOLL FUSION (q · the product of the (X - mu j)^(m j))
==========================================================================

YangMills/DualBook/MultiRootToll.lean — namespace MultiToll — baseline db84f1e
(R299, 115/115 green, notary 20/20 clean) — +1 import to FullComposite expecting
116/116.

THE STONE (one idea). R299 fused ONE toll root of arbitrary multiplicity with the
coprime clean half; R300 closes R299's honest border #4: SEVERAL DISTINCT TOLL
ROOTS at one scale — the full general annihilator q · the product of the
(X - mu j)^(m j) — fused with the clean half. Four moves, no operator algebra,
no convolution:

  (A) THE LIST WINDOW (first principles). `dwin L f` composes the root-shifted
      differences of a LIST of toll roots, each held with its own multiplicity
      (R298's operator at every rung, stacked by the recursion); its linearity
      lifts R299's depth-m calculus to the whole list (dwin_add/sub/sum), and
      its FAMILY EIGENVALUE LAW dwin L (a·nu^k) k = a·dpow nu L·nu^k prices
      each clean voice through EVERY root at once — dpow, the product of the
      (nu - mu j)^(m j), is the list window's eigenvalue (dwin_geom). THE
      ORDER LAW (ddmu_comm, ddmu_ddmum_comm, ddmum_comm): the root-shifted
      operators COMMUTE with each other, first principles — the witness's
      deepest block rides it.
  (B) THE SPLIT (the CRT/Bézout theorem at the general annihilator). If f is
      multi-root mixed (MultiAnnM: its list-window image is clean-window
      annihilated) and NO toll root shares a root with the clean window, then
      f = g + u with g clean-annihilated and u list-window-annihilated
      (r300_mixed_split). The Bézout coefficients are EXECUTED, not cited:
      each clean voice's preimage is the same voice scaled by 1/dpow (v i) L,
      which exists exactly because NO root of the list touches v i
      (dpow_ne_zero — the coprimality hypothesis, LOAD-BEARING per root).
  (C) THE FUSED UNIFORMITY. One block mu^k·span_m(k) is annihilated at its own
      root (r300_block_ann, the scaling law plus Pascal's span law) and priced
      by R298's contraction (r300_block_contraction); a whole LIST of blocks
      prices under ONE exponent bound M (r300_blocks_contraction — each
      block's ladder lifted by first-principles base monotonicity); the fused
      mixed contraction prices clean voices plus blocks under one rho with the
      block decomposition as a NAMED hypothesis (r300_mixed_contraction, the
      R292 law), and the capstone binds every scale under one rho
      (r300_uniform_in_L).
  (D) THE WITNESS AND THE DATA. L300 = [(2, 2), (8, 3)] — TWO toll roots, the
      depth-2 block (1, 4) at the root 2 ALIVE beside the depth-3 span
      (2, 3, 5) at the root 8 ALIVE beside the clean voice 2·0^k ALIVE
      (r300_witness_mixed): the depth-2 half needs no commutation (its
      annihilator is innermost), the depth-3 half rides THE ORDER LAW (its
      annihilator is outermost) — both directions of the commutation are
      load-bearing in ONE witness. The x0 = 1 book satisfies the composed
      SIX-DEEP list window (r300_x1_mixed_data, kernel decide — dwin is
      computable, no hand expansion) and its one-sided split carries BOTH
      toll roots with the depth-2 voice dead (r300_x1_split_data, kernel
      decide).

HONEST BORDERS (named debts, receipted in MultiRootToll_R300_receipt.txt).
1. The block-decomposition bridge: r300_mixed_contraction takes the explicit
   block form as the NAMED hypothesis hblk (the R292 law); DERIVING it from the
   operator window (dwin L u = 0 implies the span form) is a per-root binomial
   expansion away — deliberately not authored (R299's border #1, climbed one
   level from one root to the whole list).
2. The nilpotent scope: the block form covers NONZERO toll roots fully (R298's
   toll form) and the zero root only at depth 1 (the delta-0 voice 0^k·span);
   general finitely-supported nilpotent tails at a zero root of depth >= 2 are
   priced inside R298's single-root law but not fused here — the honest scope
   of hblk.
3. The count identification (torus configuration-count) — unchanged, still
   awaiting its precise statement (the R285 refute-before-author law).
4. Window-bounded constants and the COMMON exponent M: within one scale every
   block pays the list's bound M, not its own depth — honest slack, cut for
   irreducibility; per-scale existential constants ARE the uniformity claim.

HOUSE RULES. 0 errors, 0 warnings, 0 sorry, standard axioms
[propext, Classical.choice, Quot.sound] only. Kernel decides confined to the two
data teeth (small integer identities, milliseconds). Pure applications of the
R294/R295/R296/R298/R299 laws plus first-principles ring algebra. Import: the
R299 module (which carries the chain to Mathlib); nothing else. The reserved
keyword lambda is never used as a binder (the R296 Monty patch lesson): the
shifted roots are mu throughout.
-/

import YangMills.DualBook.MixedToll

set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

namespace MultiToll

open CompanionSpectrum UniformJordan

variable {R : Type*} [CommRing R]

variable {F : Type*} [Field F]

/-! ## Section A — the list window and the order law (first principles) -/

/-- THE ORDER LAW, ONE STEP: two root-shifted differences commute — the window
`(X - mu) after (X - nu)` is the window `(X - nu) after (X - mu)`, pointwise
(by the unfold, one `ring`). -/
theorem ddmu_comm (mu nu : R) (f : ℕ → R) :
    TollLadder.ddmu mu (TollLadder.ddmu nu f)
      = TollLadder.ddmu nu (TollLadder.ddmu mu f) := by
  funext k
  show f (k + 1 + 1) - nu * f (k + 1) - mu * (f (k + 1) - nu * f k)
      = f (k + 1 + 1) - mu * f (k + 1) - nu * (f (k + 1) - mu * f k)
  ring

/-- THE ORDER LAW, ONE-STEP-BY-ITERATE: a root-shifted difference commutes with
every iterate of another (the induction that climbs the one-step law). -/
theorem ddmu_ddmum_comm (mu nu : R) (m : ℕ) : ∀ f : ℕ → R,
    TollLadder.ddmu mu (TollLadder.ddmum nu m f)
      = TollLadder.ddmum nu m (TollLadder.ddmu mu f) := by
  induction m with
  | zero => intro f; rfl
  | succ n ih =>
      intro f
      show TollLadder.ddmu mu (TollLadder.ddmum nu n (TollLadder.ddmu nu f))
          = TollLadder.ddmum nu n (TollLadder.ddmu nu (TollLadder.ddmu mu f))
      rw [ih (TollLadder.ddmu nu f), ddmu_comm mu nu f]

/-- THE ORDER LAW AT EVERY DEPTH: the iterated root-shifted differences of two
roots commute at every pair of multiplicities — the multi-root window is
PERMUTATION-FREE, first principles (double induction on the multiplicities). -/
theorem ddmum_comm (mu nu : R) (m n : ℕ) : ∀ f : ℕ → R,
    TollLadder.ddmum mu m (TollLadder.ddmum nu n f)
      = TollLadder.ddmum nu n (TollLadder.ddmum mu m f) := by
  induction m with
  | zero => intro f; rfl
  | succ m' ih =>
      intro f
      show TollLadder.ddmum mu m' (TollLadder.ddmu mu (TollLadder.ddmum nu n f))
          = TollLadder.ddmum nu n (TollLadder.ddmum mu m' (TollLadder.ddmu mu f))
      rw [ddmu_ddmum_comm mu nu n, ih (TollLadder.ddmu mu f)]

/-- THE LIST WINDOW: the composed root-shifted difference over a LIST of toll
roots, each held with its own multiplicity — the window of q · the product of
the (X - mu j)^(m j) on sequences, as a composition, by construction. The head
root's operator is applied FIRST; by the order law the window is invariant under
every permutation of the list. -/
def dwin : List (R × ℕ) → (ℕ → R) → (ℕ → R)
  | [], f => f
  | p :: ps, f => dwin ps (TollLadder.ddmum p.1 p.2 f)

/-- The empty window is the identity. -/
theorem dwin_nil (f : ℕ → R) : dwin [] f = f := rfl

/-- The head root's operator is applied first (the recursion's rfl equation). -/
theorem dwin_cons (p : R × ℕ) (ps : List (R × ℕ)) (f : ℕ → R) :
    dwin (p :: ps) f = dwin ps (TollLadder.ddmum p.1 p.2 f) := rfl

/-- Pointwise additivity of the list window (R299's depth-m additivity lifted
to the whole list, by list induction). -/
theorem dwin_add : ∀ (L : List (R × ℕ)) (f g : ℕ → R) (k : ℕ),
    dwin L (fun k => f k + g k) k = dwin L f k + dwin L g k := by
  intro L
  induction L with
  | nil => intro f g k; rfl
  | cons p ps ih =>
      intro f g k
      have hstep : TollLadder.ddmum p.1 p.2 (fun k => f k + g k)
          = fun k => TollLadder.ddmum p.1 p.2 f k
              + TollLadder.ddmum p.1 p.2 g k := by
        funext j
        exact MixedToll.ddmum_add p.1 p.2 f g j
      show dwin ps (TollLadder.ddmum p.1 p.2 (fun k => f k + g k)) k
          = dwin ps (TollLadder.ddmum p.1 p.2 f) k
              + dwin ps (TollLadder.ddmum p.1 p.2 g) k
      rw [hstep]
      exact ih (TollLadder.ddmum p.1 p.2 f) (TollLadder.ddmum p.1 p.2 g) k

/-- Pointwise subtractivity of the list window. -/
theorem dwin_sub : ∀ (L : List (R × ℕ)) (f g : ℕ → R) (k : ℕ),
    dwin L (fun k => f k - g k) k = dwin L f k - dwin L g k := by
  intro L
  induction L with
  | nil => intro f g k; rfl
  | cons p ps ih =>
      intro f g k
      have hstep : TollLadder.ddmum p.1 p.2 (fun k => f k - g k)
          = fun k => TollLadder.ddmum p.1 p.2 f k
              - TollLadder.ddmum p.1 p.2 g k := by
        funext j
        exact MixedToll.ddmum_sub p.1 p.2 f g j
      show dwin ps (TollLadder.ddmum p.1 p.2 (fun k => f k - g k)) k
          = dwin ps (TollLadder.ddmum p.1 p.2 f) k
              - dwin ps (TollLadder.ddmum p.1 p.2 g) k
      rw [hstep]
      exact ih (TollLadder.ddmum p.1 p.2 f) (TollLadder.ddmum p.1 p.2 g) k

/-- Finite additivity of the list window (R299's depth-m sum law lifted to the
whole list — the preimage-voice sums of the split ride it). -/
theorem dwin_sum : ∀ (L : List (R × ℕ)) {α : Type*} (s : α → ℕ → R)
    (S : Finset α) (k : ℕ),
    dwin L (fun k => ∑ i ∈ S, s i k) k = ∑ i ∈ S, dwin L (s i) k := by
  intro L
  induction L with
  | nil => intro α s S k; rfl
  | cons p ps ih =>
      intro α s S k
      have hstep : TollLadder.ddmum p.1 p.2 (fun k => ∑ i ∈ S, s i k)
          = fun k => ∑ i ∈ S, TollLadder.ddmum p.1 p.2 (s i) k := by
        funext j
        exact MixedToll.ddmum_sum p.1 p.2 s S j
      show dwin ps (TollLadder.ddmum p.1 p.2 (fun k => ∑ i ∈ S, s i k)) k
          = ∑ i ∈ S, dwin ps (TollLadder.ddmum p.1 p.2 (s i)) k
      rw [hstep]
      exact ih (fun i k => TollLadder.ddmum p.1 p.2 (s i) k) S k

/-- THE LIST WINDOW'S EIGENVALUE PRODUCT: dpow nu L, the product of the
(nu - mu j)^(m j) over the list — the eigenvalue of the clean voice nu^k
through EVERY toll root at once. -/
def dpow (ν : R) : List (R × ℕ) → R
  | [] => 1
  | p :: ps => (ν - p.1) ^ p.2 * dpow ν ps

/-- The empty product is one. -/
theorem dpow_nil (ν : R) : dpow ν [] = 1 := rfl

/-- The product's recursion (the head root's factor times the rest). -/
theorem dpow_cons (ν : R) (p : R × ℕ) (ps : List (R × ℕ)) :
    dpow ν (p :: ps) = (ν - p.1) ^ p.2 * dpow ν ps := rfl

/-- THE FAMILY EIGENVALUE LAW: the list window acts on each clean geometric
voice by multiplication by dpow — one Bézout inversion's engine per root,
composed into one product. -/
theorem dwin_geom : ∀ (L : List (R × ℕ)) (ν a : R) (k : ℕ),
    dwin L (fun k => a * ν ^ k) k = a * dpow ν L * ν ^ k := by
  intro L
  induction L with
  | nil =>
      intro ν a k
      show a * ν ^ k = a * dpow ν [] * ν ^ k
      rw [dpow_nil]
      ring
  | cons p ps ih =>
      intro ν a k
      have hstep : TollLadder.ddmum p.1 p.2 (fun k => a * ν ^ k)
          = fun k => (a * (ν - p.1) ^ p.2) * ν ^ k := by
        funext j
        exact MixedToll.ddmum_geom p.1 ν p.2 a j
      show dwin ps (TollLadder.ddmum p.1 p.2 (fun k => a * ν ^ k)) k
          = a * dpow ν (p :: ps) * ν ^ k
      rw [hstep, ih ν (a * (ν - p.1) ^ p.2) k, dpow_cons]
      ring

/-! ## Section B — the multi-root mixed window and the split -/

/-- THE LIST PRODUCT IS NONZERO AT A COPRIME CLEAN ROOT: if no root of the list
touches nu, every factor (nu - mu j)^(m j) is nonzero, and so is the product —
first principles (list induction, `mul_ne_zero` and `one_ne_zero` only; no
external product lemmas). -/
theorem dpow_ne_zero (ν : F) : ∀ L : List (F × ℕ),
    (∀ p ∈ L, ν ≠ p.1) → dpow ν L ≠ 0 := by
  intro L
  induction L with
  | nil => intro _; exact one_ne_zero
  | cons p ps ih =>
      intro h
      have hp : ν ≠ p.1 := h p (List.mem_cons_self)
      have hsub : ν - p.1 ≠ 0 := fun hcon => hp (eq_of_sub_eq_zero hcon)
      have hpp : (ν - p.1) ^ p.2 ≠ 0 := pow_ne_zero p.2 hsub
      have hps : dpow ν ps ≠ 0 :=
        ih (fun q hq => h q (List.mem_cons.mpr (Or.inr hq)))
      show (ν - p.1) ^ p.2 * dpow ν ps ≠ 0
      exact mul_ne_zero hpp hps

/-- THE MULTI-ROOT MIXED WINDOW: a sequence is multi-root mixed when its
list-window image is clean-window annihilated — the window of the clean half
composed with q · the product of the (X - mu j)^(m j), by construction. -/
def MultiAnnM (c : ℕ → R) (d : ℕ) (L : List (R × ℕ)) (f : ℕ → R) : Prop :=
  Annihilated c d (dwin L f)

/-- THE CLEAN VOICES ARE MIXED AT EVERY ROOT LIST: a geometric voice at a root
of the clean window belongs to every multi-root mixed family with that clean
half — the list window rescales its amplitude by the product eigenvalue dpow
and leaves the root unchanged. -/
theorem r300_geom_mixed (c : ℕ → R) (d : ℕ) (L : List (R × ℕ)) (a ν : R)
    (hroot : ν ^ d + ∑ j ∈ Finset.range d, c j * ν ^ j = 0) :
    MultiAnnM c d L (fun k => a * ν ^ k) := by
  have hdd : dwin L (fun k => a * ν ^ k)
      = fun k => (a * dpow ν L) * ν ^ k := by
    funext k
    exact dwin_geom L ν a k
  rw [MultiAnnM, hdd]
  exact geom_annihilated c d (a * dpow ν L) ν hroot

/-- THE TOLL VOICES ARE MIXED IN EVERY FAMILY: any list-window-annihilated
sequence is multi-root mixed for every clean half — the one-sided law the
x0 = 1 book rides. -/
theorem r300_one_sided (c : ℕ → R) (d : ℕ) (L : List (R × ℕ)) (f : ℕ → R)
    (hf : ∀ k, dwin L f k = 0) : MultiAnnM c d L f := by
  have h0 : dwin L f = fun _ => (0 : R) := by
    funext k
    exact hf k
  rw [MultiAnnM, h0]
  exact annihilated_zero c d

/-- THE MULTI-ROOT MIXED SPLIT (the CRT/Bézout theorem at the general
annihilator, in its most irreducible form): any multi-root mixed sequence
splits as a clean half plus a toll half — `f = g + u` with `g` annihilated by
the clean window alone and `u` by the whole list window (the iterated form of
q · the product of the (X - mu j)^(m j)). The Bézout coefficients are EXECUTED,
not cited: the preimage amplitudes `h i / dpow (v i) L` are the inverse of the
list window on each clean voice, which exists exactly because NO toll root of
the list shares a root with the clean window (the coprimality hypothesis `hν` —
the split's load-bearing input, now PER-ROOT: the preflight's two refutations
show no split exists at even one shared root). -/
theorem r300_mixed_split (c : ℕ → F) (d : ℕ) (L : List (F × ℕ)) (f : ℕ → F)
    (v : Fin d → F)
    (hroots : ∀ i : Fin d, v i ^ d + ∑ j ∈ Finset.range d, c j * v i ^ j = 0)
    (hdist : ∀ i j : Fin d, i ≠ j → v i ≠ v j)
    (hν : ∀ (i : Fin d) (p : F × ℕ), p ∈ L → p.1 ≠ v i)
    (hf : MultiAnnM c d L f) :
    ∃ g u : ℕ → F, Annihilated c d g ∧ (∀ k, dwin L u k = 0)
      ∧ ∀ k, f k = g k + u k := by
  -- the list-window image is clean: R294's closed form gives its amplitudes
  have hfa : Annihilated c d (dwin L f) := hf
  obtain ⟨h, hh⟩ := r294_closed_form c v hroots hdist (dwin L f) hfa
  -- the preimage amplitudes: the Bézout coefficients, executed per clean voice
  have hvoice : ∀ (i : Fin d) (k : ℕ),
      dwin L (fun k => (h i / dpow (v i) L) * v i ^ k) k = h i * v i ^ k := by
    intro i k
    have hdp : dpow (v i) L ≠ 0 :=
      dpow_ne_zero (v i) L (fun p hp => (hν i p hp).symm)
    have hcan : (h i / dpow (v i) L) * dpow (v i) L = h i := by
      rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hdp, mul_one]
    have hgeom := dwin_geom L (v i) (h i / dpow (v i) L) k
    rw [hgeom, hcan]
  refine ⟨fun k => ∑ i : Fin d, (h i / dpow (v i) L) * v i ^ k,
    fun k => f k - ∑ i : Fin d, (h i / dpow (v i) L) * v i ^ k, ?_, ?_, ?_⟩
  · -- the clean half: a sum of clean geometric voices
    refine annihilated_finset_sum c d
      (fun i k => (h i / dpow (v i) L) * v i ^ k) Finset.univ ?_
    intro i _
    exact geom_annihilated c d _ (v i) (hroots i)
  · -- the toll half: its list-window image vanishes (the preimage voices
    -- invert the window)
    intro k
    have hdd : dwin L
        (fun k => f k - ∑ i : Fin d, (h i / dpow (v i) L) * v i ^ k) k
        = dwin L f k
          - dwin L (fun k => ∑ i : Fin d, (h i / dpow (v i) L) * v i ^ k) k :=
      dwin_sub L f (fun k => ∑ i : Fin d, (h i / dpow (v i) L) * v i ^ k) k
    have hsum : dwin L (fun k => ∑ i : Fin d, (h i / dpow (v i) L) * v i ^ k) k
        = ∑ i : Fin d,
            dwin L (fun k => (h i / dpow (v i) L) * v i ^ k) k :=
      dwin_sum L (fun i k => (h i / dpow (v i) L) * v i ^ k) Finset.univ k
    rw [hdd, hsum, Finset.sum_congr rfl (fun i _ => hvoice i k), ← hh k]
    ring
  · -- the assembly: f is the sum of its halves
    intro k
    ring

/-! ## Section C — the fused uniformity at every root list (over ℂ) -/

/-- THE SINGLE BLOCK IS WINDOW-ANNIHILATED AT ITS OWN ROOT: the block
`mu^k · span_m(k)` is killed by the root-shifted window `(X - mu)^m` at every
index — the scaling law slides the exponential out and Pascal's span law (R298)
kills the difference. -/
theorem r300_block_ann (mu : ℂ) (m : ℕ) (g : ℕ → ℂ) :
    ∀ k, TollLadder.ddmum mu m
      (fun k => mu ^ k * ∑ j ∈ Finset.range m, g j * TollLadder.bino j k) k
      = 0 := by
  intro k
  have hsc : TollLadder.ddmum mu m
      (fun k => mu ^ k * ∑ j ∈ Finset.range m, g j * TollLadder.bino j k) k
      = mu ^ (k + m)
          * TollLadder.ddm m
              (fun k => ∑ j ∈ Finset.range m, g j * TollLadder.bino j k) k :=
    TollLadder.ddmum_scale mu m
      (fun k => ∑ j ∈ Finset.range m, g j * TollLadder.bino j k) k
  have hzero : TollLadder.ddm m
      (fun k => ∑ j ∈ Finset.range m, g j * TollLadder.bino j k) k = 0 :=
    TollLadder.r298_span_ann m g k
  rw [hsc, hzero]
  ring

/-- THE SINGLE BLOCK, PRICED: one block carries exactly its own toll — R298's
toll contraction applied to the block of `r300_block_ann`. -/
theorem r300_block_contraction (mu : ℂ) (m : ℕ) (g : ℕ → ℂ) (ρ : ℝ)
    (hρ : 0 < ρ) (hmu : ‖mu‖ ≤ ρ) :
    ∃ B : ℝ, ∀ k, ‖mu ^ k * ∑ j ∈ Finset.range m, g j * TollLadder.bino j k‖
      ≤ B * ((k : ℝ) + 1) ^ (m - 1) * ρ ^ k :=
  TollLadder.r298_toll_contraction mu m
    (fun k => mu ^ k * ∑ j ∈ Finset.range m, g j * TollLadder.bino j k)
    ρ hρ hmu (r300_block_ann mu m g)

/-- Exponent monotonicity at base at least one, first principles (the
block-lift helper — no external monotonicity names). -/
theorem pow_le_pow_right' (a : ℝ) (b c : ℕ) (ha : 1 ≤ a) (hbc : b ≤ c) :
    a ^ b ≤ a ^ c := by
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hbc
  rw [he, pow_add]
  calc a ^ b = a ^ b * 1 := (mul_one _).symm
    _ ≤ a ^ b * a ^ e :=
        mul_le_mul_of_nonneg_left (TollLadder.one_le_pow_base a ha e)
          (pow_nonneg (by linarith : (0 : ℝ) ≤ a) b)

/-- THE BLOCK SUM (one block per root of the list, each at its own depth):
the explicit toll half of the fused decomposition — bsum b L k is the sum of
p.1^k · span_(p.2)(k) over the list. -/
def bsum (b : ℂ × ℕ → ℕ → ℂ) : List (ℂ × ℕ) → ℕ → ℂ
  | [], _ => 0
  | p :: ps, k =>
      p.1 ^ k * ∑ j ∈ Finset.range p.2, b p j * TollLadder.bino j k
        + bsum b ps k

/-- THE BLOCKS, PRICED UNDER ONE EXPONENT: a sum of toll blocks — one per root
of the list, each with its own multiplicity — carries at most the common bound
M's toll: under one rho and one exponent bound M the whole sum obeys
`C·(k+1)^(M-1)·rho^k`. Each block pays its own ladder (R298 through
`r300_block_contraction`), the ladder is lifted to the common exponent by the
base-monotonicity helper, and the family carries the sum of the constants.
The degenerate scale is honest: at an empty list the bound is the zero
constant's own. -/
theorem r300_blocks_contraction (b : ℂ × ℕ → ℕ → ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (M : ℕ) : ∀ (L : List (ℂ × ℕ)),
    (∀ p ∈ L, ‖p.1‖ ≤ ρ) → (∀ p ∈ L, p.2 ≤ M) →
    ∃ C : ℝ, ∀ k, ‖bsum b L k‖
      ≤ C * ((k : ℝ) + 1) ^ (M - 1) * ρ ^ k := by
  intro L
  induction L with
  | nil =>
      intro _ _
      refine ⟨0, fun k => ?_⟩
      have h0 : bsum b [] k = 0 := rfl
      rw [h0]
      simp
  | cons p ps ih =>
      intro hmu hM
      obtain ⟨B, hB⟩ := r300_block_contraction p.1 p.2 (b p) ρ hρ
        (hmu p (List.mem_cons_self))
      obtain ⟨C, hC⟩ := ih
        (fun q hq => hmu q (List.mem_cons.mpr (Or.inr hq)))
        (fun q hq => hM q (List.mem_cons.mpr (Or.inr hq)))
      have hpM : p.2 ≤ M := hM p (List.mem_cons_self)
      have hexp : p.2 - 1 ≤ M - 1 := by omega
      have hB2 : ∀ j, ‖p.1 ^ j * ∑ q ∈ Finset.range p.2, b p q * TollLadder.bino q j‖
          ≤ |B| * ((j : ℝ) + 1) ^ (M - 1) * ρ ^ j := by
        intro j
        have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith
        have hjρ : (0 : ℝ) ≤ ρ ^ j := by positivity
        have hjpowp : (1 : ℝ) ≤ ((j : ℝ) + 1) ^ (p.2 - 1) :=
          TollLadder.one_le_pow_base ((j : ℝ) + 1) hj1 (p.2 - 1)
        have hjt : (0 : ℝ) ≤ ((j : ℝ) + 1) ^ (p.2 - 1) := by linarith
        have hbase : ((j : ℝ) + 1) ^ (p.2 - 1) ≤ ((j : ℝ) + 1) ^ (M - 1) :=
          pow_le_pow_right' ((j : ℝ) + 1) (p.2 - 1) (M - 1) hj1 hexp
        have hBj := hB j
        calc ‖p.1 ^ j * ∑ q ∈ Finset.range p.2, b p q * TollLadder.bino q j‖
            ≤ B * ((j : ℝ) + 1) ^ (p.2 - 1) * ρ ^ j := hBj
          _ ≤ |B| * ((j : ℝ) + 1) ^ (p.2 - 1) * ρ ^ j :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self B) hjt) hjρ
          _ ≤ |B| * ((j : ℝ) + 1) ^ (M - 1) * ρ ^ j :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbase (abs_nonneg B)) hjρ
      have hsplit : ∀ k, bsum b (p :: ps) k
          = p.1 ^ k * ∑ q ∈ Finset.range p.2, b p q * TollLadder.bino q k
            + bsum b ps k := fun _ => rfl
      refine ⟨|B| + C, fun k => ?_⟩
      calc ‖bsum b (p :: ps) k‖
          = ‖p.1 ^ k * ∑ q ∈ Finset.range p.2, b p q * TollLadder.bino q k + bsum b ps k‖ := by rw [hsplit k]
        _ ≤ ‖p.1 ^ k * ∑ q ∈ Finset.range p.2, b p q * TollLadder.bino q k‖
            + ‖bsum b ps k‖ := norm_add_le _ _
        _ ≤ |B| * ((k : ℝ) + 1) ^ (M - 1) * ρ ^ k
            + C * ((k : ℝ) + 1) ^ (M - 1) * ρ ^ k := add_le_add (hB2 k) (hC k)
        _ = (|B| + C) * ((k : ℝ) + 1) ^ (M - 1) * ρ ^ k := by ring

/-- THE MULTI-ROOT MIXED TOLL LAW (the fused contraction): one multi-root
mixed sequence, with its block decomposition NAMED (`hblk` — the R292 law),
carries at most the common bound M's toll: `|f k| ≤ C·(k+1)^(M-1)·rho^k`. The
clean half pays no toll (R295's sequence law through R296, lifted one polynomial
rung), each toll block pays its own ladder (R298 through the blocks
contraction), and the family carries the sum of the constants. The degenerate
scale is honest: at M = 0 the exponent vanishes in ℕ and the bound is the
clean family's own. -/
theorem r300_mixed_contraction (c : ℕ → ℂ) (d : ℕ) (L : List (ℂ × ℕ))
    (f : ℕ → ℂ) (v : Fin d → ℂ)
    (hroots : ∀ i : Fin d, v i ^ d + ∑ j ∈ Finset.range d, c j * v i ^ j = 0)
    (hdist : ∀ i j : Fin d, i ≠ j → v i ≠ v j)
    (hblk : ∃ (a : Fin d → ℂ) (b : ℂ × ℕ → ℕ → ℂ),
      ∀ k, f k = (∑ i : Fin d, a i * v i ^ k) + bsum b L k)
    (ρ : ℝ) (hρ : 0 < ρ)
    (hmu : ∀ p ∈ L, ‖p.1‖ ≤ ρ)
    (hρv : ∀ i : Fin d, ‖v i‖ ≤ ρ)
    (M : ℕ) (hM : ∀ p ∈ L, p.2 ≤ M) :
    ∃ C : ℝ, ∀ k, ‖f k‖
      ≤ C * ((k : ℝ) + 1) ^ (M - 1) * ρ ^ k := by
  obtain ⟨a, b, hsplit⟩ := hblk
  -- the clean half is annihilated, and priced without toll
  have hg : Annihilated c d (fun k => ∑ i : Fin d, a i * v i ^ k) :=
    annihilated_finset_sum c d (fun i k => a i * v i ^ k) Finset.univ
      (fun i _ => geom_annihilated c d (a i) (v i) (hroots i))
  obtain ⟨A, hA⟩ := r296_clean_contraction c
    (fun k => ∑ i : Fin d, a i * v i ^ k) hg v hroots hdist ρ hρv
  obtain ⟨B, hB⟩ := r300_blocks_contraction b ρ hρ M L hmu hM
  -- the clean constant lifts to the common exponent (R299's ladder rung)
  have hA2 : ∀ (j : ℕ), ‖∑ i : Fin d, a i * v i ^ j‖
      ≤ |A| * ((j : ℝ) + 1) ^ (M - 1) * ρ ^ j := by
    intro j
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith
    have hjρ : (0 : ℝ) ≤ ρ ^ j := by positivity
    have hjpow : (1 : ℝ) ≤ ((j : ℝ) + 1) ^ (M - 1) :=
      TollLadder.one_le_pow_base ((j : ℝ) + 1) hj1 (M - 1)
    have hjp : (1 : ℝ) * ρ ^ j
        ≤ ((j : ℝ) + 1) ^ (M - 1) * ρ ^ j :=
      mul_le_mul_of_nonneg_right hjpow hjρ
    have hA1 : ‖∑ i : Fin d, a i * v i ^ j‖
        ≤ |A| * ρ ^ j := by
      have hAj := hA j
      calc ‖∑ i : Fin d, a i * v i ^ j‖
          = ‖(fun k => ∑ i : Fin d, a i * v i ^ k) j‖ := rfl
        _ ≤ A * ρ ^ j := hAj
        _ ≤ |A| * ρ ^ j := mul_le_mul_of_nonneg_right (le_abs_self A) hjρ
    calc ‖∑ i : Fin d, a i * v i ^ j‖ ≤ |A| * ρ ^ j := hA1
      _ = |A| * (1 * ρ ^ j) := by ring
      _ ≤ |A| * (((j : ℝ) + 1) ^ (M - 1) * ρ ^ j) :=
          mul_le_mul_of_nonneg_left hjp (abs_nonneg A)
      _ = |A| * ((j : ℝ) + 1) ^ (M - 1) * ρ ^ j := by ring
  refine ⟨|A| + B, fun k => ?_⟩
  calc ‖f k‖
      = ‖(∑ i : Fin d, a i * v i ^ k) + bsum b L k‖ :=
          by rw [hsplit k]
    _ ≤ ‖∑ i : Fin d, a i * v i ^ k‖
        + ‖bsum b L k‖ := norm_add_le _ _
    _ ≤ |A| * ((k : ℝ) + 1) ^ (M - 1) * ρ ^ k
        + B * ((k : ℝ) + 1) ^ (M - 1) * ρ ^ k := add_le_add (hA2 k) (hB k)
    _ = (|A| + B) * ((k : ℝ) + 1) ^ (M - 1) * ρ ^ k := by ring

/-- THE FUSED UNIFORMITY-IN-L AT EVERY ROOT LIST (the capstone): every scale's
multi-root mixed book — clean half `c i` with root splitting `v i`, toll list
`L i` with per-root multiplicities bounded by `M i`, block decomposition named
— obeys `|f i k| ≤ C i·(k+1)^(M i - 1)·rho^k` under ONE rho for the whole
family. The general family book law: the polynomial toll is carried exactly
where the multiplicities live, at every scale, forever — R299's capstone,
climbed from one toll root per scale to the whole list. -/
theorem r300_uniform_in_L {ι : Type*} (d : ι → ℕ) (M : ι → ℕ) (c : ι → ℕ → ℂ)
    (L : ι → List (ℂ × ℕ)) (v : ∀ i, Fin (d i) → ℂ) (f : ι → ℕ → ℂ)
    (ρ : ℝ) (hρ : 0 < ρ)
    (hroots : ∀ i (j : Fin (d i)),
      v i j ^ (d i) + ∑ r ∈ Finset.range (d i), c i r * v i j ^ r = 0)
    (hdist : ∀ i (j j' : Fin (d i)), j ≠ j' → v i j ≠ v i j')
    (hblk : ∀ i, ∃ (a : Fin (d i) → ℂ) (b : ℂ × ℕ → ℕ → ℂ),
      ∀ k, f i k = (∑ j : Fin (d i), a j * v i j ^ k) + bsum b (L i) k)
    (hmu : ∀ i, ∀ p ∈ L i, ‖p.1‖ ≤ ρ)
    (hρv : ∀ i (j : Fin (d i)), ‖v i j‖ ≤ ρ)
    (hM : ∀ i, ∀ p ∈ L i, p.2 ≤ M i) :
    ∃ C : ι → ℝ, ∀ i k, ‖f i k‖
      ≤ C i * ((k : ℝ) + 1) ^ (M i - 1) * ρ ^ k := by
  have hall : ∀ i : ι, ∃ C : ℝ, ∀ k,
      ‖f i k‖ ≤ C * ((k : ℝ) + 1) ^ (M i - 1) * ρ ^ k := by
    intro i
    exact r300_mixed_contraction (c i) (d i) (L i) (f i) (v i) (hroots i)
      (hdist i) (hblk i) ρ hρ (hmu i) (hρv i) (M i) (hM i)
  choose C hC using hall
  exact ⟨C, hC⟩

/-! ## Section D — the witness and the data (L300 = [(2, 2), (8, 3)]) -/

/-- THE WITNESS'S LIST: the depth-2 root 2 beside the depth-3 root 8 — two
distinct toll roots, the smallest honest multi-root window. -/
def L300 : List (ℤ × ℕ) := [(2, 2), (8, 3)]

/-- The witness's depth-2 toll amplitudes at the root 2: the span (1, 4) —
the voice (1 + 4k)·2^k. -/
def wtoll2 : ℕ → ℤ :=
  fun j => match j with
    | 0 => 1
    | 1 => 4
    | _ => 0

/-- THE CLEAN PART OF THE WITNESS: the list window's image of the 0-voice is
`2·dpow 0 L300·0^j` — the product eigenvalue is
dpow 0 L300 = (0-2)^2·(0-8)^3 = -2048, nonzero, and the exponential dies from
j = 1 on (the `1 ≤ j` hypothesis is LOAD-BEARING: at j = 0 the image is
2·(-2048)·0^0 = -4096, preflight-verified — R299's honest k = 0 law, carried
to the list window). -/
theorem r300_witness_clean (j : ℕ) (hj : 1 ≤ j) :
    dwin L300 (fun k => 2 * (0 : ℤ) ^ k) j = 0 := by
  have hgeom := dwin_geom L300 (0 : ℤ) 2 j
  rw [hgeom, zero_pow (by omega)]
  ring

/-- THE WITNESS'S DEPTH-3 TOLL VOICE, SYMBOLICALLY: the span (2, 3, 5) at the
root 8 is annihilated by the LIST window — but its own annihilator
`(X - 8)^3` is the OUTER operator of dwin L300, so THE ORDER LAW is
load-bearing: the commutation slides `(X - 8)^3` inward onto its own block
(the R299 witness law rides inside), and the depth-2 window `(X - 2)^2` kills
the zero function. -/
theorem r300_witness_toll8 (j : ℕ) :
    dwin L300 (fun k => (8 : ℤ) ^ k
      * ∑ i ∈ Finset.range 3, MixedToll.wtoll i * TollLadder.bino i k) j
      = 0 := by
  have hG : TollLadder.ddmum (8 : ℤ) 3
      (fun k => (8 : ℤ) ^ k
        * ∑ i ∈ Finset.range 3, MixedToll.wtoll i * TollLadder.bino i k)
      = fun _ => (0 : ℤ) := by
    funext q
    exact MixedToll.r299_witness_toll q
  show TollLadder.ddmum (8 : ℤ) 3
      (TollLadder.ddmum (2 : ℤ) 2
        (fun k => (8 : ℤ) ^ k
          * ∑ i ∈ Finset.range 3, MixedToll.wtoll i * TollLadder.bino i k)) j
      = 0
  rw [ddmum_comm (8 : ℤ) (2 : ℤ) 3 2, hG]
  exact MixedToll.ddmum_zero_fun (2 : ℤ) 2 j

/-- THE WITNESS'S DEPTH-2 TOLL VOICE, SYMBOLICALLY: the span (1, 4) at the
root 2 is annihilated by the LIST window with NO commutation — its own
annihilator `(X - 2)^2` is the INNER operator of dwin L300, so the scaling law
and Pascal's span law kill the image directly, and the outer depth-3 window
kills the zero function. The two toll blocks of ONE witness exercise both
directions of the order law between them. -/
theorem r300_witness_toll2 (j : ℕ) :
    dwin L300 (fun k => (2 : ℤ) ^ k
      * ∑ i ∈ Finset.range 2, wtoll2 i * TollLadder.bino i k) j
      = 0 := by
  have hG : TollLadder.ddmum (2 : ℤ) 2
      (fun k => (2 : ℤ) ^ k
        * ∑ i ∈ Finset.range 2, wtoll2 i * TollLadder.bino i k)
      = fun _ => (0 : ℤ) := by
    funext q
    show TollLadder.ddmum (2 : ℤ) 2
        (fun k => (2 : ℤ) ^ k
          * ∑ i ∈ Finset.range 2, wtoll2 i * TollLadder.bino i k) q
        = (0 : ℤ)
    have hsc : TollLadder.ddmum (2 : ℤ) 2
        (fun k => (2 : ℤ) ^ k
          * ∑ i ∈ Finset.range 2, wtoll2 i * TollLadder.bino i k) q
        = (2 : ℤ) ^ (q + 2)
            * TollLadder.ddm 2
                (fun k => ∑ i ∈ Finset.range 2, wtoll2 i * TollLadder.bino i k)
                q :=
      TollLadder.ddmum_scale (2 : ℤ) 2
        (fun k => ∑ i ∈ Finset.range 2, wtoll2 i * TollLadder.bino i k) q
    have hzero : TollLadder.ddm 2
        (fun k => ∑ i ∈ Finset.range 2, wtoll2 i * TollLadder.bino i k) q
        = 0 :=
      TollLadder.r298_span_ann 2 wtoll2 q
    rw [hsc, hzero]
    ring
  show TollLadder.ddmum (8 : ℤ) 3
      (TollLadder.ddmum (2 : ℤ) 2
        (fun k => (2 : ℤ) ^ k
          * ∑ i ∈ Finset.range 2, wtoll2 i * TollLadder.bino i k)) j
      = 0
  rw [hG]
  exact MixedToll.ddmum_zero_fun (8 : ℤ) 3 j

/-- THE THREE-VOICE WITNESS (symbolic, non-vacuity): the clean voice `2·0^k`
ALIVE beside the depth-3 span (2, 3, 5) at the root 8 ALIVE beside the
depth-2 span (1, 4) at the root 2 ALIVE — `MultiAnnM` at the clean half X (the
depth-1 zero window) with the list [(2, 2), (8, 3)]. The multi-root mixed
family is neither the clean family nor any single-root toll family, and the
fusion carries all three voices at once. -/
theorem r300_witness_mixed :
    MultiAnnM (fun _ => (0 : ℤ)) 1 L300
      (fun k => 2 * (0 : ℤ) ^ k
        + ((8 : ℤ) ^ k * ∑ i ∈ Finset.range 3, MixedToll.wtoll i * TollLadder.bino i k
          + (2 : ℤ) ^ k * ∑ i ∈ Finset.range 2, wtoll2 i * TollLadder.bino i k)) := by
  intro k
  have h1 : dwin L300 (fun k => 2 * (0 : ℤ) ^ k
      + ((8 : ℤ) ^ k * ∑ i ∈ Finset.range 3, MixedToll.wtoll i * TollLadder.bino i k
        + (2 : ℤ) ^ k * ∑ i ∈ Finset.range 2, wtoll2 i * TollLadder.bino i k))
        (k + 1)
      = dwin L300 (fun k => 2 * (0 : ℤ) ^ k) (k + 1)
        + dwin L300 (fun k => (8 : ℤ) ^ k
            * ∑ i ∈ Finset.range 3, MixedToll.wtoll i * TollLadder.bino i k
            + (2 : ℤ) ^ k
              * ∑ i ∈ Finset.range 2, wtoll2 i * TollLadder.bino i k) (k + 1) :=
    dwin_add L300 (fun k => 2 * (0 : ℤ) ^ k)
      (fun k => (8 : ℤ) ^ k
        * ∑ i ∈ Finset.range 3, MixedToll.wtoll i * TollLadder.bino i k
        + (2 : ℤ) ^ k
          * ∑ i ∈ Finset.range 2, wtoll2 i * TollLadder.bino i k) (k + 1)
  have h2 : dwin L300 (fun k => (8 : ℤ) ^ k
      * ∑ i ∈ Finset.range 3, MixedToll.wtoll i * TollLadder.bino i k
      + (2 : ℤ) ^ k * ∑ i ∈ Finset.range 2, wtoll2 i * TollLadder.bino i k)
      (k + 1)
      = dwin L300 (fun k => (8 : ℤ) ^ k
          * ∑ i ∈ Finset.range 3, MixedToll.wtoll i * TollLadder.bino i k)
          (k + 1)
        + dwin L300 (fun k => (2 : ℤ) ^ k
          * ∑ i ∈ Finset.range 2, wtoll2 i * TollLadder.bino i k) (k + 1) :=
    dwin_add L300
      (fun k => (8 : ℤ) ^ k
        * ∑ i ∈ Finset.range 3, MixedToll.wtoll i * TollLadder.bino i k)
      (fun k => (2 : ℤ) ^ k
        * ∑ i ∈ Finset.range 2, wtoll2 i * TollLadder.bino i k) (k + 1)
  show dwin L300 (fun k => 2 * (0 : ℤ) ^ k
      + ((8 : ℤ) ^ k * ∑ i ∈ Finset.range 3, MixedToll.wtoll i * TollLadder.bino i k
        + (2 : ℤ) ^ k * ∑ i ∈ Finset.range 2, wtoll2 i * TollLadder.bino i k))
      (k + 1)
      + ∑ i ∈ Finset.range 1, (fun _ => (0 : ℤ)) i * dwin L300
          (fun k => 2 * (0 : ℤ) ^ k
            + ((8 : ℤ) ^ k
                * ∑ i ∈ Finset.range 3, MixedToll.wtoll i * TollLadder.bino i k
              + (2 : ℤ) ^ k
                * ∑ i ∈ Finset.range 2, wtoll2 i * TollLadder.bino i k))
          (k + i) = 0
  rw [h1, h2, r300_witness_clean (k + 1) (Nat.le_add_left 1 k),
    r300_witness_toll8 (k + 1), r300_witness_toll2 (k + 1)]
  simp

/-- THE COMPOSED-WINDOW TOOTH: the x0 = 1 book — R295's sixteen certified
values — satisfies the SIX-DEEP multi-root list window at the clean half X with
the roots 2 (held twice) and 8 (held three times): the composed window
`dwin [(2, 2), (8, 3)] book` vanishes on the whole certified overlap (kernel
decide — `dwin` is computable, no hand expansion, the window evaluated by the
kernel itself). The book lives in the multi-root mixed family. -/
theorem r300_x1_mixed_data :
    (List.range 11).all (fun k =>
      decide (dwin L300 (fun k => SquarefreeBooks.x1Book.getD k 0) k
        = 0)) = true := by
  decide

/-- THE ONE-SIDED FUSED SPLIT TOOTH: the book's multi-root split carries BOTH
toll roots with the depth-2 voice dead — clean voice at the root 0 with
amplitude ZERO, depth-3 span at the root 8 with amplitudes (8, 0, 0), depth-2
span at the root 2 with amplitudes (0, 0) — and reproduces the book on the
whole certified window (kernel decide): the CRT split of the data at the
general annihilator is one-sided in BOTH toll blocks at once. -/
theorem r300_x1_split_data :
    (List.range 16).all (fun k =>
      decide ((0 : ℤ) * (0 : ℤ) ^ k
        + ((8 : ℤ) * TollLadder.bino 0 k + 0 * TollLadder.bino 1 k
            + 0 * TollLadder.bino 2 k) * (8 : ℤ) ^ k
        + (0 * TollLadder.bino 0 k + 0 * TollLadder.bino 1 k) * (2 : ℤ) ^ k
        = SquarefreeBooks.x1Book.getD k 0)) = true := by
  decide

/-
### The notary (axiom audit) — 27 public theorems, every one audited in-module.
Expected: [propext, Classical.choice, Quot.sound] only.
-/

#print axioms ddmu_comm
#print axioms ddmu_ddmum_comm
#print axioms ddmum_comm
#print axioms dwin_nil
#print axioms dwin_cons
#print axioms dwin_add
#print axioms dwin_sub
#print axioms dwin_sum
#print axioms dpow_nil
#print axioms dpow_cons
#print axioms dpow_ne_zero
#print axioms dwin_geom
#print axioms r300_geom_mixed
#print axioms r300_one_sided
#print axioms r300_mixed_split
#print axioms r300_block_ann
#print axioms r300_block_contraction
#print axioms pow_le_pow_right'
#print axioms r300_blocks_contraction
#print axioms r300_mixed_contraction
#print axioms r300_uniform_in_L
#print axioms r300_witness_clean
#print axioms r300_witness_toll8
#print axioms r300_witness_toll2
#print axioms r300_witness_mixed
#print axioms r300_x1_mixed_data
#print axioms r300_x1_split_data

end MultiToll
