/-
R298 — THE HIGHER-MULTIPLICITY TOLL LADDER (m > 2, the (k+1)^(m-1) toll)
========================================================================

YangMills/DualBook/TollLadder.lean — namespace TollLadder — baseline 0d1b53a
(R297, 113/113 green, notary 16/16 clean) — +1 import to FullComposite expecting 114/114.

THE STONE (one idea). R296 priced ONE doubled root at exactly one factor (k + 1);
R297 fused the doubled half with the clean half. R298 climbs the whole ladder, in its
most irreducible form: a root held m times buys (k+1)^(m-1) of polynomial warmth —
and the whole ladder falls out of PASCAL'S OWN STEP, first principles, no Vandermonde,
no Mathlib linear algebra.

  (A) THE BINOMIAL CALCULUS. `bino j k = (k.choose j : R)` is the binomial voice, and its
      divided difference IS Pascal's triangle: `bino (j+1) (k+1) - bino (j+1) k = bino j k`
      (`bino_step`, one `Nat.choose_succ_succ` and one `ring`). The m-th forward
      difference `ddm m` annihilates every binomial span of depth m BY CONSTRUCTION
      (`r298_span_ann`), and conversely every m-fold-difference-annihilated sequence
      IS a binomial span (`r298_block`, the LADDER BLOCK LAW, by induction on m: the
      difference is a depth-(m-1) span by hypothesis, the Pascal integral lifts it
      one rung, the residual difference is constant). Two-sided, no operator algebra.
  (B) THE ROOT-SHIFTED LADDER. `ddmu mu` is the operator `X - mu` on sequences; its m-th
      iterate is annihilation by `(X - mu)^m`. The scaling law (`ddmum_scale`: the
      m-th mu-shifted difference of `mu^k * g k` is `mu^(k+m)` times the m-th plain
      difference of g) turns the root-mu block law into the TOLL FORM (`r298_toll_form`,
      mu ≠ 0): every (X-mu)^m-annihilated sequence is `mu^k` times a binomial span of
      depth m. At mu = 0 the window is the shift iterated: the sequence DIES at m
      (`r298_nil_block`) — the honest degenerate root, no exception clause needed.
  (C) THE TOLL, AND THE UNIFORMITY. Over ℂ the span pays exactly (k+1)^(m-1):
      `|f k| ≤ C·(k+1)^(m-1)·ρ^k` (`r298_toll_contraction`, via `r298_span_abs` — the
      binomial bound `k.choose j ≤ (k+1)^j` proved by first-principles induction, and
      the R294 contraction idiom with the binomial column replacing the geometric one;
      the nilpotent root mu = 0 priced through its death at m, the head summand
      carrying the early terms). The capstone binds every scale under ONE ρ
      (`r298_uniform_toll_in_L`): per-scale multiplicity m i, per-scale C, the toll
      (k+1)^(m i - 1) SCALE-FREE — one root held m times buys m - 1 polynomial
      factors, at every scale, forever.
  (D) THE ACCOUNTING ON THE DATA (m = 3, the root 8, the x0 = 1 book). The would-be
      triple voice `(2 + 3k + 5·C(k,2))·8^k` satisfies the triple window (`r298_toll_data`,
      kernel decide) and REFUSES the doubled window with a MEASURED residual 320
      (`r298_toll_resists_doubled`, kernel decide) — the m = 3 room is real, the ladder
      has a third rung. The book satisfies the triple window too (`r298_x1_triple_data`,
      kernel decide) with ONE-SIDED amplitudes (8, 0, 0) (`r298_x1_triple_split_data`,
      kernel decide), and any triple-window sequence agreeing with the book's first
      three values collapses to `8·8^k` (`r298_x1_triple_collapse`, over any field) —
      the window-pins-the-future law at depth 3: the data speaks three times and the
      whole toll dies.

HONEST BORDERS (named debts, receipted in TollLadder_R298_receipt.txt).
1. The window-vs-window bridge: `ddmum mu m f = 0` is the ITERATED-OPERATOR form of
   annihilation by `(X - mu)^m`; its explicit coefficient vector (the depth-m
   annihilator c with `Annihilated c m f`) is a mechanical binomial expansion away,
   deliberately not authored (R297's composition border, carried forward unchanged).
2. The general mixed family with one multiplicity-m root beside a coprime clean half
   (the m > 2 fused uniformity, q·(X-mu)^m) — the natural R299 seam: this module prices
   the pure toll ladder; the CRT split that fuses it with the clean half is R297's law
   at m = 2 and is named, not authored, at general m.
3. The count identification (the torus configuration-count seam) — unchanged, still
   awaiting its precise statement (the R285 refute-before-author law holds it closed).
4. Window-bounded constants (the m-dependence of C, the binomial conditioning) — cut
   for irreducibility; per-scale existential constants ARE the uniformity-in-L claim.

HOUSE RULES. 0 errors, 0 warnings, 0 sorry, standard axioms
[propext, Classical.choice, Quot.sound] only. Kernel decides confined to the four
data teeth plus the three data-point binomials of the collapse (small integer
identities, milliseconds). Pure first-principles ring algebra plus the R294
contraction idiom; no Vandermonde, no companion matrices, no Mathlib linear algebra.
Import: the R297 module (which carries the chain back to Mathlib); nothing else.
The reserved keyword lambda is never used as a binder (the R296 Monty patch lesson):
the shifted root is `mu` throughout.
-/

import YangMills.DualBook.MixedDecomp

set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

namespace TollLadder

variable {R : Type*} [CommRing R]

variable {F : Type*} [Field F]

/-! ## Section A — the binomial calculus (Pascal's step, first principles) -/

/-- The binomial voice: `bino j k = (k.choose j : R)` — the j-th column of Pascal's
triangle as a sequence in k (zero past the diagonal, one at the left edge). -/
def bino (j k : ℕ) : R := (k.choose j : R)

/-- The left edge is one — the depth-0 voice is the constant 1. -/
theorem bino_zero (k : ℕ) : (bino 0 k : R) = 1 := by
  simp [bino, Nat.choose_zero_right]

/-- The step voice is a genuine choose cast (never the left edge). -/
theorem bino_succ (j k : ℕ) : bino (j + 1) k = (k.choose (j + 1) : R) := rfl

/-- PASCAL'S STEP IS THE DIVIDED DIFFERENCE: the forward difference of the (j+1)-st
binomial voice IS the j-th — `C(k+1, j+1) - C(k, j+1) = C(k, j)`. The whole ladder
falls out of this one identity and ring. -/
theorem bino_step (j k : ℕ) :
    (bino (j + 1) (k + 1) : R) - bino (j + 1) k = bino j k := by
  unfold bino
  rw [Nat.choose_succ_succ, Nat.cast_add]
  ring

/-- The left edge vanishes under any positive shift (the diagonal is clean). -/
theorem bino_succ_zero (j : ℕ) : (bino (j + 1) 0 : R) = 0 := by simp [bino]

/-- THE SHIFTED RANGE SUM: a sum over `range (m+1)` read fresh-first — the helper that
re-indexes every ladder assembly (proved by induction, no external shift lemma). -/
theorem sum_range_shift (m : ℕ) (g : ℕ → R) :
    ∑ j ∈ Finset.range (m + 1), g j = g 0 + ∑ j ∈ Finset.range m, g (j + 1) := by
  induction m with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      ring

/-- The forward difference operator. -/
def dd (f : ℕ → R) : ℕ → R := fun k => f (k + 1) - f k

/-- The m-th forward difference (annihilation by `(X - 1)^m`). -/
def ddm : ℕ → (ℕ → R) → (ℕ → R)
  | 0, f => f
  | m + 1, f => ddm m (dd f)

/-- The root-shifted difference: the operator `X - mu` on sequences. -/
def ddmu (mu : R) (f : ℕ → R) : ℕ → R := fun k => f (k + 1) - mu * f k

/-- The m-th root-shifted difference (annihilation by `(X - mu)^m`). -/
def ddmum (mu : R) : ℕ → (ℕ → R) → (ℕ → R)
  | 0, f => f
  | m + 1, f => ddmum mu m (ddmu mu f)

theorem ddm_zero (f : ℕ → R) (k : ℕ) : ddm 0 f k = f k := rfl

theorem ddm_succ (m : ℕ) (f : ℕ → R) (k : ℕ) :
    ddm (m + 1) f k = ddm m (dd f) k := rfl

theorem ddmum_zero (mu : R) (f : ℕ → R) (k : ℕ) : ddmum mu 0 f k = f k := rfl

theorem ddmum_succ (mu : R) (m : ℕ) (f : ℕ → R) (k : ℕ) :
    ddmum mu (m + 1) f k = ddmum mu m (ddmu mu f) k := rfl

/-! ### The difference calculus (pointwise, all show-and-ring) -/

theorem dd_add (f g : ℕ → R) (k : ℕ) :
    dd (fun k => f k + g k) k = dd f k + dd g k := by
  show f (k + 1) + g (k + 1) - (f k + g k) = (f (k + 1) - f k) + (g (k + 1) - g k)
  ring

theorem dd_sub (f g : ℕ → R) (k : ℕ) :
    dd (fun k => f k - g k) k = dd f k - dd g k := by
  show f (k + 1) - g (k + 1) - (f k - g k) = (f (k + 1) - f k) - (g (k + 1) - g k)
  ring

theorem dd_smul (a : R) (g : ℕ → R) (k : ℕ) :
    dd (fun k => a * g k) k = a * dd g k := by
  show a * g (k + 1) - a * g k = a * (g (k + 1) - g k)
  rw [mul_sub]

/-- Finite additivity of the forward difference (the induction that lifts `dd_add`
to sums — the R297 `dd2_finset_sum` pattern). -/
theorem dd_sum {α : Type*} (s : α → ℕ → R) (S : Finset α) (k : ℕ) :
    dd (fun k => ∑ i ∈ S, s i k) k = ∑ i ∈ S, dd (s i) k := by
  classical
  induction S using Finset.induction with
  | empty =>
      show (∑ i ∈ (∅ : Finset α), s i (k + 1)) - ∑ i ∈ (∅ : Finset α), s i k
          = ∑ i ∈ (∅ : Finset α), dd (s i) k
      simp
  | insert a S' h ih =>
      have hfun : (fun k => ∑ i ∈ insert a S', s i k)
          = fun k => s a k + ∑ i ∈ S', s i k := by
        funext j
        rw [Finset.sum_insert h]
      have hstep : dd (fun k => s a k + ∑ i ∈ S', s i k) k
          = dd (fun k => s a k) k + dd (fun k => ∑ i ∈ S', s i k) k :=
        dd_add (fun k => s a k) (fun k => ∑ i ∈ S', s i k) k
      rw [hfun, hstep, ih, Finset.sum_insert h]

/-- THE PASCAL DIFFERENCE: the forward difference of a scaled binomial voice steps
down one column — `dd (a·bino (j+1)) = a · bino j`. -/
theorem dd_bino_step (a : R) (j k : ℕ) :
    dd (fun k => a * bino (j + 1) k) k = a * bino j k := by
  show a * bino (j + 1) (k + 1) - a * bino (j + 1) k = a * bino j k
  rw [← mul_sub, bino_step]

/-- The constant voice has vanishing difference. -/
theorem dd_bino_zero (a : R) (k : ℕ) :
    dd (fun k => a * bino 0 k) k = 0 := by
  show a * bino 0 (k + 1) - a * bino 0 k = 0
  rw [bino_zero, bino_zero]
  ring

/-- Vanishing difference pins the future: a sequence with zero forward difference is
constant — the window-pins-the-future law at depth one. -/
theorem dd_zero_const (g : ℕ → R) (h : ∀ k, dd g k = 0) (k : ℕ) : g k = g 0 := by
  induction k with
  | zero => rfl
  | succ n ih =>
      have h1 := h n
      have h2 : g (n + 1) = g n + dd g n := by
        show g (n + 1) = g n + (g (n + 1) - g n)
        ring
      rw [h2, h1, add_zero]
      exact ih

/-! ### The ladder block law (two-sided) -/

/-- THE LADDER BLOCK LAW: every m-fold-difference-annihilated sequence IS a binomial
span of depth m — the general-m Jordan block, built from Pascal's step. The induction
peels one rung: the difference is a depth-(m-1) span by hypothesis, its Pascal
integral (each column stepped up one) has the SAME difference, the residual is
constant, and the constant is the depth-0 column. -/
theorem r298_block (m : ℕ) : ∀ f : ℕ → R, (∀ k, ddm m f k = 0) →
    ∃ c : ℕ → R, ∀ k, f k = ∑ j ∈ Finset.range m, c j * bino j k := by
  induction m with
  | zero =>
      intro f hf
      refine ⟨fun _ => 0, fun k => ?_⟩
      have h := hf k
      rw [ddm_zero] at h
      simpa using h
  | succ n ih =>
      intro f hf
      -- the difference is a depth-n span (the hypothesis, one rung down)
      have hg : ∀ k, ddm n (dd f) k = 0 := by
        intro k
        have h := hf k
        rw [ddm_succ] at h
        exact h
      obtain ⟨c, hc⟩ := ih (dd f) hg
      -- the Pascal integral: each span column stepped up one has the same difference
      have hdh : ∀ j, dd (fun k => ∑ i ∈ Finset.range n, c i * bino (i + 1) k) j
          = dd f j := by
        intro j
        have hsplit : dd (fun k => ∑ i ∈ Finset.range n, c i * bino (i + 1) k) j
            = ∑ i ∈ Finset.range n, dd (fun k => c i * bino (i + 1) k) j :=
          dd_sum (fun i k => c i * bino (i + 1) k) (Finset.range n) j
        rw [hsplit, Finset.sum_congr rfl (fun i _ => dd_bino_step (c i) i j), ← hc j]
      -- the residual difference vanishes, so the residual is constant
      have hres : ∀ j,
          dd (fun k => f k - ∑ i ∈ Finset.range n, c i * bino (i + 1) k) j = 0 := by
        intro j
        have hstep : dd (fun k => f k - ∑ i ∈ Finset.range n, c i * bino (i + 1) k) j
            = dd f j
              - dd (fun k => ∑ i ∈ Finset.range n, c i * bino (i + 1) k) j :=
          dd_sub f (fun k => ∑ i ∈ Finset.range n, c i * bino (i + 1) k) j
        rw [hstep, hdh j, sub_self]
      have hconst := dd_zero_const
        (fun k => f k - ∑ i ∈ Finset.range n, c i * bino (i + 1) k) hres
      -- assemble: the constant rides the depth-0 column, the integral shifts up
      refine ⟨fun j => match j with
        | 0 => f 0 - ∑ i ∈ Finset.range n, c i * bino (i + 1) 0
        | j + 1 => c j, fun k => ?_⟩
      have hexp : ∑ j ∈ Finset.range (n + 1),
          (fun j => match j with
        | 0 => f 0 - ∑ i ∈ Finset.range n, c i * bino (i + 1) 0
        | j + 1 => c j) j * bino j k
          = (f 0 - ∑ i ∈ Finset.range n, c i * bino (i + 1) 0) * bino 0 k
              + ∑ j ∈ Finset.range n, c j * bino (j + 1) k := by
        rw [sum_range_shift]
      rw [hexp, bino_zero, mul_one]
      have hbeta : f k - ∑ i ∈ Finset.range n, c i * bino (i + 1) k
          = f 0 - ∑ i ∈ Finset.range n, c i * bino (i + 1) 0 := hconst k
      rw [← hbeta]
      ring

/-- THE CONVERSE: every binomial span of depth m is annihilated by the m-th forward
difference — the two-sided law (non-vacuity by construction). -/
theorem r298_span_ann (m : ℕ) : ∀ c : ℕ → R,
    ∀ k, ddm m (fun k => ∑ j ∈ Finset.range m, c j * bino j k) k = 0 := by
  induction m with
  | zero =>
      intro c k
      rw [ddm_zero]
      simp
  | succ n ih =>
      intro c k
      have hfuneq : dd (fun k => ∑ j ∈ Finset.range (n + 1), c j * bino j k)
          = fun k => ∑ j ∈ Finset.range n, c (j + 1) * bino j k := by
        funext m
        have hsplit : dd (fun k => ∑ j ∈ Finset.range (n + 1), c j * bino j k) m
            = ∑ j ∈ Finset.range (n + 1), dd (fun k => c j * bino j k) m :=
          dd_sum (fun j k => c j * bino j k) (Finset.range (n + 1)) m
        have hterm : ∀ j : ℕ, dd (fun k => c j * bino j k) m
            = (fun j => match j with
              | 0 => (0 : R)
              | j + 1 => c (j + 1) * bino j m) j := by
          intro j
          cases j with
          | zero => exact dd_bino_zero (c 0) m
          | succ j' => exact dd_bino_step (c (j' + 1)) j' m
        rw [hsplit, Finset.sum_congr rfl (fun j _ => hterm j), sum_range_shift, zero_add]
      rw [ddm_succ, hfuneq]
      exact ih (fun j => c (j + 1)) k

/-! ## Section B — the root-shifted ladder (the toll voice at a root) -/

/-- THE SCALING LAW, ONE STEP: the mu-shifted difference of `mu^k * g k` is
`mu^(k+1)` times the plain difference of g — the root's exponential slides through
the operator. -/
theorem ddmu_scale (mu : R) (g : ℕ → R) (k : ℕ) :
    ddmu mu (fun k => mu ^ k * g k) k = mu ^ (k + 1) * dd g k := by
  show mu ^ (k + 1) * g (k + 1) - mu * (mu ^ k * g k)
      = mu ^ (k + 1) * (g (k + 1) - g k)
  rw [pow_succ]
  ring

/-- The m-th difference of a scaled function is the scale times the m-th difference
(the linearity the scaling induction needs). -/
theorem ddm_smul (a : R) (m : ℕ) : ∀ g : ℕ → R,
    ddm m (fun k => a * g k) = fun k => a * ddm m g k := by
  induction m with
  | zero => intro g; rfl
  | succ n ih =>
      intro g
      have h1 : ddm (n + 1) (fun k => a * g k) = ddm n (dd (fun k => a * g k)) := rfl
      have h2 : dd (fun k => a * g k) = fun k => a * dd g k := by
        funext j
        exact dd_smul a g j
      rw [h1, h2, ih (dd g)]
      rfl

/-- THE SCALING LAW, ITERATED: the m-th mu-shifted difference of `mu^k * g k` is
`mu^(k+m)` times the m-th plain difference of g. -/
theorem ddmum_scale (mu : R) (m : ℕ) : ∀ g : ℕ → R, ∀ k : ℕ,
    ddmum mu m (fun k => mu ^ k * g k) k = mu ^ (k + m) * ddm m g k := by
  induction m with
  | zero => intro g k; rfl
  | succ n ih =>
      intro g k
      have h1 : ddmum mu (n + 1) (fun k => mu ^ k * g k)
          = ddmum mu n (ddmu mu (fun k => mu ^ k * g k)) := rfl
      have h2 : ddmu mu (fun k => mu ^ k * g k)
          = fun k => mu ^ k * (mu * dd g k) := by
        funext j
        have hj := ddmu_scale mu g j
        rw [hj]
        show mu ^ (j + 1) * dd g j = mu ^ j * (mu * dd g j)
        rw [pow_succ]
        ring
      rw [h1, h2, ih (fun k => mu * dd g k) k, ddm_smul mu n (dd g)]
      show mu ^ (k + n) * (mu * ddm n (dd g) k) = mu ^ (k + n + 1) * ddm (n + 1) g k
      rw [ddm_succ, pow_succ]
      ring

/-- At mu = 0 the root-shifted difference is the SHIFT: iterated m times it reads
`f (k + m)` — the nilpotent ladder root is eventual death, not a toll. -/
theorem ddmum_nil (m : ℕ) : ∀ f : ℕ → R, ∀ k : ℕ,
    ddmum (0 : R) m f k = f (k + m) := by
  induction m with
  | zero => intro f k; rfl
  | succ n ih =>
      intro f k
      have h1 : ddmum (0 : R) (n + 1) f = ddmum (0 : R) n (ddmu (0 : R) f) := rfl
      have h2 : ddmu (0 : R) f = fun k => f (k + 1) := by
        funext j
        show f (j + 1) - (0 : R) * f j = f (j + 1)
        ring
      rw [h1, h2, ih (fun k => f (k + 1)) k]
      have harg : k + n + 1 = k + (n + 1) := by omega
      rw [harg]

/-- THE TOLL FORM (the general-m Jordan block, mu ≠ 0): every sequence annihilated by
`(X - mu)^m` is the root's exponential times a binomial span of depth m —
`f k = mu^k · Σ_j c j · C(k, j)`. The scaling law divides out the exponential; the
plain ladder block law does the rest. -/
theorem r298_toll_form (mu : F) (hmu : mu ≠ 0) (m : ℕ) (f : ℕ → F)
    (hf : ∀ k, ddmum mu m f k = 0) :
    ∃ c : ℕ → F, ∀ k, f k = mu ^ k * ∑ j ∈ Finset.range m, c j * bino j k := by
  have hpt : ∀ k, mu ^ k * (f k / mu ^ k) = f k := by
    intro k
    rw [div_eq_mul_inv, mul_comm (f k), ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero k hmu),
      one_mul]
  have hFeq : (fun k => mu ^ k * (f k / mu ^ k)) = f := funext hpt
  have hf3 : ∀ k, ddmum mu m (fun k => mu ^ k * (f k / mu ^ k)) k = 0 := by
    intro k
    rw [hFeq]
    exact hf k
  have h4 : ∀ k, mu ^ (k + m) * ddm m (fun k => f k / mu ^ k) k = 0 := by
    intro k
    rw [← ddmum_scale mu m (fun k => f k / mu ^ k) k]
    exact hf3 k
  have h5 : ∀ k, ddm m (fun k => f k / mu ^ k) k = 0 := by
    intro k
    rcases mul_eq_zero.mp (h4 k) with h6 | h6
    · exact absurd h6 (pow_ne_zero (k + m) hmu)
    · exact h6
  obtain ⟨c, hc⟩ := r298_block m (fun k => f k / mu ^ k) h5
  refine ⟨c, fun k => ?_⟩
  rw [← hpt k, hc k]

/-- THE NILPOTENT BLOCK: at mu = 0 the window is the shift iterated — the sequence
dies at m, the honest degenerate root. -/
theorem r298_nil_block (m : ℕ) (f : ℕ → R)
    (hf : ∀ k, ddmum (0 : R) m f k = 0) :
    ∀ k, f (k + m) = 0 := by
  intro k
  have h := hf k
  rw [ddmum_nil m f k] at h
  exact h

/-! ## Section C — the toll over the complex numbers (and the uniformity capstone) -/

/-- Base monotonicity of powers, first principles (no external monotonicity names). -/
theorem pow_mono_base (a b : ℕ) (hab : a ≤ b) : ∀ j : ℕ, a ^ j ≤ b ^ j := by
  intro j
  induction j with
  | zero => exact le_refl _
  | succ i ih => rw [pow_succ, pow_succ]; exact Nat.mul_le_mul ih hab

/-- Exponent monotonicity at base ≥ 1, first principles. -/
theorem pow_mono_exp (a : ℕ) (ha : 1 ≤ a) : ∀ i j : ℕ, j ≤ i → a ^ j ≤ a ^ i := by
  intro i
  induction i with
  | zero =>
      intro j hj
      cases j with
      | zero => exact le_refl _
      | succ j' => exact absurd hj (Nat.not_succ_le_zero j')
  | succ n ih =>
      intro j hj
      rcases Nat.lt_or_ge j (n + 1) with hlt | hge
      · have hjn : j ≤ n := Nat.le_of_lt_succ hlt
        calc a ^ j ≤ a ^ n := ih j hjn
          _ = a ^ n * 1 := (mul_one (a ^ n)).symm
          _ ≤ a ^ n * a := Nat.mul_le_mul_left (a ^ n) ha
          _ = a ^ (n + 1) := by rw [pow_succ]
      · have hjq : j = n + 1 := Nat.le_antisymm hj hge
        rw [hjq]

/-- THE BINOMIAL BOUND: `C(k, j) ≤ (k+1)^j` — each column of Pascal's triangle grows at
most geometrically in the row, by first-principles induction on the row. -/
theorem choose_bound (j k : ℕ) : k.choose j ≤ (k + 1) ^ j := by
  induction k generalizing j with
  | zero =>
      cases j with
      | zero => exact le_refl _
      | succ j' => exact Nat.zero_le _
  | succ n ih =>
      cases j with
      | zero => simp
      | succ j' =>
          rw [Nat.choose_succ_succ]
          calc n.choose j' + n.choose (j' + 1)
              ≤ (n + 1) ^ j' + (n + 1) ^ (j' + 1) := Nat.add_le_add (ih j') (ih (j' + 1))
            _ = (n + 1) ^ j' * (n + 2) := by rw [pow_succ]; ring
            _ ≤ (n + 2) ^ j' * (n + 2) :=
                Nat.mul_le_mul (pow_mono_base (n + 1) (n + 2) (Nat.le_succ (n + 1)) j')
                  (le_refl _)
            _ = (n + 2) ^ (j' + 1) := by rw [pow_succ]

/-- The real form of the per-column bound used by the contraction. -/
theorem bino_bound_real (j m k : ℕ) (hj : j < m) :
    ((k.choose j : ℕ) : ℝ) ≤ (((k + 1) ^ (m - 1) : ℕ) : ℝ) := by
  have h1 : k.choose j ≤ (k + 1) ^ j := choose_bound j k
  have h2 : (k + 1) ^ j ≤ (k + 1) ^ (m - 1) :=
    pow_mono_exp (k + 1) (by omega) (m - 1) j (by omega)
  exact Nat.cast_le.mpr (Nat.le_trans h1 h2)

/-- The absolute value of a natural cast is the natural (the real bridge for the
binomial column — one cast, no numeral evaluation). -/
theorem abs_natCast (N : ℕ) : ‖(N : ℂ)‖ = (N : ℝ) := by
  simp

/-- THE SPAN TOLL: the binomial span pays exactly (k+1)^(m-1) — the R294 contraction
idiom with the binomial column replacing the geometric one. -/
theorem r298_span_abs (m : ℕ) (c : ℕ → ℂ) (k : ℕ) :
    ‖∑ j ∈ Finset.range m, c j * bino j k‖
      ≤ (∑ j ∈ Finset.range m, ‖c j‖) * ((k : ℝ) + 1) ^ (m - 1) := by
  have h1 : ‖∑ j ∈ Finset.range m, c j * bino j k‖
      ≤ ∑ j ∈ Finset.range m, ‖c j * bino j k‖ := norm_sum_le _ _
  have h2 : ∑ j ∈ Finset.range m, ‖c j * bino j k‖
      = ∑ j ∈ Finset.range m, ‖c j‖ * ((k.choose j : ℕ) : ℝ) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [norm_mul, show (bino j k : ℂ) = ((k.choose j : ℕ) : ℂ) from rfl, abs_natCast]
  have h3 : ∑ j ∈ Finset.range m, ‖c j‖ * ((k.choose j : ℕ) : ℝ)
      ≤ ∑ j ∈ Finset.range m,
          ‖c j‖ * (((k + 1) ^ (m - 1) : ℕ) : ℝ) :=
    Finset.sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_left (bino_bound_real j m k (Finset.mem_range.mp hj))
        (norm_nonneg _)
  have h4 : (((k + 1) ^ (m - 1) : ℕ) : ℝ) = ((k : ℝ) + 1) ^ (m - 1) := by
    push_cast; rfl
  rw [h4] at h3
  refine h1.trans ?_
  rw [h2]
  exact h3.trans_eq (Finset.sum_mul _ _ _).symm

/-- THE HEAD SUMMAND CARRIES THE SUM (first principles — the nonnegative summand is
below the sum, no external single_le_sum). -/
theorem summand_le_sum (g : ℕ → ℝ) (S : Finset ℕ) (i : ℕ)
    (hi : i ∈ S) (hnn : ∀ j ∈ S, (0 : ℝ) ≤ g j) :
    g i ≤ ∑ j ∈ S, g j := by
  classical
  induction S using Finset.induction with
  | empty => simp at hi
  | insert a S' h ih =>
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · rw [Finset.sum_insert h]
        have hX : (0 : ℝ) ≤ ∑ j ∈ S', g j :=
          Finset.sum_nonneg fun j hj => hnn j (Finset.mem_insert_of_mem hj)
        linarith
      · rw [Finset.sum_insert h]
        have hnn' : ∀ j ∈ S', (0 : ℝ) ≤ g j := fun j hj =>
          hnn j (Finset.mem_insert_of_mem hj)
        have hmem : a ∈ insert a S' := Finset.mem_insert_self a S'
        linarith [hnn a hmem, ih hi' hnn']

/-- One to the power n stays one — the head-bound step (first principles). -/
theorem one_le_pow_base (a : ℝ) (ha : 1 ≤ a) (n : ℕ) : 1 ≤ a ^ n := by
  induction n with
  | zero => exact le_refl _
  | succ i ih =>
      have h0 : (0 : ℝ) ≤ a := by linarith
      have h1 : (0 : ℝ) ≤ (1 : ℝ) := by linarith
      have hstep : (1 : ℝ) * (1 : ℝ) ≤ a ^ i * a := mul_le_mul ih ha h1 (le_trans h1 ih)
      rw [pow_succ]
      simpa using hstep

/-- THE TOLL CONTRACTION: one root held m times, priced — an (X-mu)^m-annihilated
ℂ-sequence under a root of magnitude ≤ ρ grows at most as `C·(k+1)^(m-1)·ρ^k`.
The nilpotent root (mu = 0) dies at m and is priced through its head summands —
no exception clause. -/
theorem r298_toll_contraction (mu : ℂ) (m : ℕ) (f : ℕ → ℂ) (ρ : ℝ)
    (hρ : 0 < ρ) (hab : ‖mu‖ ≤ ρ)
    (hf : ∀ k, ddmum mu m f k = 0) :
    ∃ C : ℝ, ∀ k, ‖f k‖ ≤ C * ((k : ℝ) + 1) ^ (m - 1) * ρ ^ k := by
  rcases eq_or_ne mu 0 with rfl | hmu0
  · -- the nilpotent root: the sequence dies at m; the head summands carry the toll
    have hdie : ∀ j, f (j + m) = 0 := r298_nil_block m f hf
    have hρne : ρ ≠ 0 := ne_of_gt hρ
    refine ⟨∑ j ∈ Finset.range m, ‖f j‖ / ρ ^ j, fun k => ?_⟩
    have hB : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ (m - 1) :=
      one_le_pow_base ((k : ℝ) + 1)
        (by have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; linarith : (1 : ℝ) ≤ (k : ℝ) + 1) (m - 1)
    rcases Nat.lt_or_ge k m with hkm | hkm
    · -- the head: the k-th summand is |f k| / ρ^k and ρ^k ≥ 0
      have hnn : ∀ j ∈ Finset.range m, (0 : ℝ) ≤ ‖f j‖ / ρ ^ j := by
        intro j _
        exact div_nonneg (norm_nonneg _) (by positivity)
      have hsingle : ‖f k‖ / ρ ^ k
          ≤ ∑ j ∈ Finset.range m, ‖f j‖ / ρ ^ j :=
        summand_le_sum _ (Finset.range m) k (Finset.mem_range.mpr hkm) hnn
      have hident : (‖f k‖ / ρ ^ k) * ρ ^ k = ‖f k‖ := by
        rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne_zero k hρne), mul_one]
      have hC : (0 : ℝ) ≤ ∑ j ∈ Finset.range m, ‖f j‖ / ρ ^ j :=
        Finset.sum_nonneg fun j _ => div_nonneg (norm_nonneg _) (by positivity)
      have hρk : (0 : ℝ) ≤ ρ ^ k := by positivity
      have hX1 : (∑ j ∈ Finset.range m, ‖f j‖ / ρ ^ j) * (1 : ℝ)
          ≤ (∑ j ∈ Finset.range m, ‖f j‖ / ρ ^ j)
            * ((k : ℝ) + 1) ^ (m - 1) :=
        mul_le_mul_of_nonneg_left hB hC
      have hX : (∑ j ∈ Finset.range m, ‖f j‖ / ρ ^ j)
          ≤ (∑ j ∈ Finset.range m, ‖f j‖ / ρ ^ j)
            * ((k : ℝ) + 1) ^ (m - 1) := by
        simpa using hX1
      calc ‖f k‖
          = (‖f k‖ / ρ ^ k) * ρ ^ k := hident.symm
        _ ≤ (∑ j ∈ Finset.range m, ‖f j‖ / ρ ^ j) * ρ ^ k :=
            mul_le_mul_of_nonneg_right hsingle hρk
        _ ≤ (∑ j ∈ Finset.range m, ‖f j‖ / ρ ^ j)
            * ((k : ℝ) + 1) ^ (m - 1) * ρ ^ k :=
            mul_le_mul_of_nonneg_right hX hρk
    · -- past the death: f k = 0 and the bound is nonnegative
      have hk0 : f k = 0 := by
        have h := hdie (k - m)
        have hkeq : k = (k - m) + m := by omega
        rw [hkeq]
        exact h
      rw [hk0, norm_zero]
      have hC : (0 : ℝ) ≤ ∑ j ∈ Finset.range m, ‖f j‖ / ρ ^ j :=
        Finset.sum_nonneg fun j _ => div_nonneg (norm_nonneg _) (by positivity)
      have hρk : (0 : ℝ) ≤ ρ ^ k := by positivity
      have hB0 : (0 : ℝ) ≤ ((k : ℝ) + 1) ^ (m - 1) :=
        le_trans (by linarith : (0 : ℝ) ≤ 1) hB
      exact mul_nonneg (mul_nonneg hC hB0) hρk
  · -- the toll branch: the root's exponential times the binomial span
    obtain ⟨c, hc⟩ := r298_toll_form mu hmu0 m f hf
    refine ⟨∑ j ∈ Finset.range m, ‖c j‖, fun k => ?_⟩
    rw [hc k, norm_mul, norm_pow, mul_comm]
    have hspan := r298_span_abs m c k
    have hmuk : ‖mu‖ ^ k ≤ ρ ^ k :=
      pow_le_pow_left₀ (norm_nonneg mu) hab k
    have hA : (0 : ℝ) ≤ ∑ j ∈ Finset.range m, ‖c j‖ :=
      Finset.sum_nonneg fun j _ => norm_nonneg _
    have hB : (0 : ℝ) ≤ ((k : ℝ) + 1) ^ (m - 1) := by positivity
    calc ‖∑ j ∈ Finset.range m, c j * bino j k‖ * ‖mu‖ ^ k
        ≤ ((∑ j ∈ Finset.range m, ‖c j‖) * ((k : ℝ) + 1) ^ (m - 1))
            * ‖mu‖ ^ k :=
          mul_le_mul_of_nonneg_right hspan (pow_nonneg (norm_nonneg mu) k)
      _ ≤ ((∑ j ∈ Finset.range m, ‖c j‖) * ((k : ℝ) + 1) ^ (m - 1)) * ρ ^ k :=
          mul_le_mul_of_nonneg_left hmuk (mul_nonneg hA hB)
      _ = (∑ j ∈ Finset.range m, ‖c j‖) * ((k : ℝ) + 1) ^ (m - 1) * ρ ^ k := by
          ring

/-- THE UNIFORM TOLL IN L (the capstone): every scale's toll ladder — multiplicity
`m i` at root `mu i` — obeys `|f i k| ≤ C i·(k+1)^(m i - 1)·ρ^k` under ONE ρ for the
whole family. A root held m times buys m - 1 polynomial factors, at every scale,
forever — R296's capstone climbed to general multiplicity. -/
theorem r298_uniform_toll_in_L {ι : Type*} (m : ι → ℕ) (mu : ι → ℂ)
    (f : ι → ℕ → ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (hab : ∀ i, ‖mu i‖ ≤ ρ)
    (hann : ∀ i k, ddmum (mu i) (m i) (f i) k = 0) :
    ∃ C : ι → ℝ, ∀ i k,
      ‖f i k‖ ≤ C i * ((k : ℝ) + 1) ^ (m i - 1) * ρ ^ k := by
  have hall : ∀ i : ι, ∃ C : ℝ, ∀ k,
      ‖f i k‖ ≤ C * ((k : ℝ) + 1) ^ (m i - 1) * ρ ^ k :=
    fun i => r298_toll_contraction (mu i) (m i) (f i) ρ hρ (hab i) (fun k => hann i k)
  choose C hC using hall
  exact ⟨C, hC⟩

/-! ## Section D — the accounting on the data (m = 3, the root 8, the x0 = 1 book) -/

/-- THE TOLL TOOTH: the would-be triple voice `(2 + 3k + 5·C(k,2))·8^k` of the x0 = 1
family — what a triple root would sound like if the toll did not die — satisfies the
triple window `f(k+3) - 24·f(k+2) + 192·f(k+1) - 512·f(k) = 0` on k = 0, 1, 2, 3, 4
(kernel decide). -/
theorem r298_toll_data :
    (List.range 5).all (fun k =>
      decide ((2 + 3 * (k + 3) + 5 * ((k + 3).choose 2)) * (8 : ℤ) ^ (k + 3)
        - 24 * (2 + 3 * (k + 2) + 5 * ((k + 2).choose 2)) * (8 : ℤ) ^ (k + 2)
        + 192 * (2 + 3 * (k + 1) + 5 * ((k + 1).choose 2)) * (8 : ℤ) ^ (k + 1)
        - 512 * (2 + 3 * k + 5 * (k).choose 2) * (8 : ℤ) ^ k = 0)) = true := by
  decide

/-- THE THIRD RUNG IS REAL: the triple voice REFUSES the doubled window — its
doubled-window residual at k = 0 is the MEASURED 320, not zero (kernel decide). The
m = 2 family does not contain the m = 3 toll: the ladder has a genuine third rung. -/
theorem r298_toll_resists_doubled :
    decide ((2 + 3 * 2 + 5 * (2 : ℕ).choose 2) * (64 : ℤ)
      - 16 * (2 + 3 * 1 + 5 * (1 : ℕ).choose 2) * (8 : ℤ)
      + 64 * (2 + 0 + 0) = 320) = true := by
  decide

/-- THE ACCOUNTING TOOTH: the ACTUAL x1 book (R295's sixteen certified values) also
satisfies the triple window — the geometric voice sits inside the depth-3 ladder on
the whole certified overlap (kernel decide). -/
theorem r298_x1_triple_data :
    (List.range 13).all (fun k =>
      decide (SquarefreeBooks.x1Book.getD (k + 3) 0
        - 24 * SquarefreeBooks.x1Book.getD (k + 2) 0
        + 192 * SquarefreeBooks.x1Book.getD (k + 1) 0
        - 512 * SquarefreeBooks.x1Book.getD k 0 = 0)) = true := by
  decide

/-- THE ONE-SIDED TRIPLE SPLIT: the book's triple amplitudes are (8, 0, 0) — the pure
geometric voice with BOTH toll amplitudes dead reproduces the book on the whole
certified window (kernel decide): R296's accounting, climbed one rung. -/
theorem r298_x1_triple_split_data :
    (List.range 16).all (fun k =>
      decide ((8 + 0 * k + 0 * (k).choose 2) * (8 : ℤ) ^ k
        = SquarefreeBooks.x1Book.getD k 0)) = true := by
  decide

/-- THE TRIPLE COLLAPSE ON THE DATA: any triple-window sequence agreeing with the
data's first three values is the pure exponential `8·8^k` — over ANY field. The data
speaks three times and the whole toll dies: the window-pins-the-future law at
depth 3. -/
theorem r298_x1_triple_collapse (f : ℕ → F)
    (hf : ∀ k, ddmum (8 : F) 3 f k = 0) (h0 : f 0 = 8) (h1 : f 1 = 64) (h2 : f 2 = 512) :
    ∀ k, f k = 8 * (8 : F) ^ k := by
  by_cases h8 : (8 : F) = 0
  · have h64z : (64 : F) = 0 := by
      calc (64 : F) = 8 * 8 := by norm_num
        _ = 0 := by rw [h8, mul_zero]
    have h512z : (512 : F) = 0 := by
      calc (512 : F) = 8 * 64 := by norm_num
        _ = 0 := by rw [h8, zero_mul]
    rw [h8] at hf h0 ⊢
    rw [h64z] at h1
    rw [h512z] at h2
    have hdie := r298_nil_block 3 f hf
    intro k
    match k with
    | 0 => simp [h0]
    | 1 => simp [h1]
    | 2 => simp [h2]
    | m + 3 => simpa using hdie m
  · obtain ⟨c, hc⟩ := r298_toll_form (8 : F) h8 3 f hf
    -- the span at a general k opens to three columns
    have hexp : ∀ k, ∑ j ∈ Finset.range 3, c j * bino j k
        = c 0 * bino 0 k + c 1 * bino 1 k + c 2 * bino 2 k := by
      intro k
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      simp
    -- the binomial values at the three data points
    have hb0 : (bino 0 0 : F) = 1 := by simp [bino]
    have hb10 : (bino 1 0 : F) = 0 := by simp [bino]
    have hb20 : (bino 2 0 : F) = 0 := by simp [bino]
    have hb01 : (bino 0 1 : F) = 1 := by simp [bino]
    have hb11 : (bino 1 1 : F) = 1 := by simp [bino]
    have hb21 : (bino 2 1 : F) = 0 := by simp [bino]
    have hb02 : (bino 0 2 : F) = 1 := by simp [bino]
    have hb12 : (bino 1 2 : F) = 2 := by simp [bino]
    have hb22 : (bino 2 2 : F) = 1 := by simp [bino]
    -- k = 0 pins c 0
    have he0 : f 0 = 1 * (c 0 * bino 0 0 + c 1 * bino 1 0 + c 2 * bino 2 0) := by
      have hk0 := hc 0
      rw [hexp, pow_zero] at hk0
      exact hk0
    rw [hb0, hb10, hb20] at he0
    simp only [mul_one, mul_zero, add_zero, one_mul] at he0
    rw [h0] at he0
    have hc0 : c 0 = 8 := he0.symm
    -- k = 1 pins c 1
    have he1 : f 1 = 8 * (c 0 * bino 0 1 + c 1 * bino 1 1 + c 2 * bino 2 1) := by
      have hk1 := hc 1
      rw [hexp, pow_one] at hk1
      exact hk1
    rw [hb01, hb11, hb21] at he1
    simp only [mul_one, mul_zero, add_zero] at he1
    rw [h1, hc0] at he1
    have hc1 : c 1 = 0 := by
      have hmul : (8 : F) * c 1 = 0 := by
        calc (8 : F) * c 1 = 8 * (8 + c 1) - 64 := by ring
          _ = 64 - 64 := by rw [← he1]
          _ = 0 := by ring
      exact (mul_eq_zero.mp hmul).resolve_left h8
    -- k = 2 pins c 2
    have he2 : f 2 = 8 ^ 2 * (c 0 * bino 0 2 + c 1 * bino 1 2 + c 2 * bino 2 2) := by
      have hk2 := hc 2
      rw [hexp] at hk2
      exact hk2
    rw [hb02, hb12, hb22] at he2
    simp only [mul_one] at he2
    rw [h2, hc0, hc1] at he2
    have h64 : (64 : F) ≠ 0 := by
      have h64eq : (64 : F) = 8 * 8 := by norm_num
      rw [h64eq]
      exact mul_ne_zero h8 h8
    have hc2 : c 2 = 0 := by
      have hmul : (64 : F) * c 2 = 0 := by
        calc (64 : F) * c 2 = 8 ^ 2 * (8 + 0 * 2 + c 2) - 512 := by ring
          _ = 512 - 512 := by rw [← he2]
          _ = 0 := by ring
      exact (mul_eq_zero.mp hmul).resolve_left h64
    -- the collapse: the toll amplitudes vanish, the voice is the pure exponential
    intro k
    have hform := hc k
    rw [hexp, hc0, hc1, hc2] at hform
    simp only [bino_zero, mul_one] at hform
    rw [hform]
    ring

/-
### The notary (axiom audit) — every public theorem audited in-module.
Expected: [propext, Classical.choice, Quot.sound] only.
-/

#print axioms bino_zero
#print axioms bino_succ
#print axioms bino_step
#print axioms bino_succ_zero
#print axioms sum_range_shift
#print axioms dd_add
#print axioms dd_sub
#print axioms dd_smul
#print axioms dd_sum
#print axioms dd_bino_step
#print axioms dd_bino_zero
#print axioms dd_zero_const
#print axioms ddm_zero
#print axioms ddm_succ
#print axioms ddmum_zero
#print axioms ddmum_succ
#print axioms r298_block
#print axioms r298_span_ann
#print axioms ddmu_scale
#print axioms ddm_smul
#print axioms ddmum_scale
#print axioms ddmum_nil
#print axioms r298_toll_form
#print axioms r298_nil_block
#print axioms pow_mono_base
#print axioms pow_mono_exp
#print axioms choose_bound
#print axioms bino_bound_real
#print axioms abs_natCast
#print axioms r298_span_abs
#print axioms summand_le_sum
#print axioms one_le_pow_base
#print axioms r298_toll_contraction
#print axioms r298_uniform_toll_in_L
#print axioms r298_toll_data
#print axioms r298_toll_resists_doubled
#print axioms r298_x1_triple_data
#print axioms r298_x1_triple_split_data
#print axioms r298_x1_triple_collapse

end TollLadder
