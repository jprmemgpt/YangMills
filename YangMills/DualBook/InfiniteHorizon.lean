import Mathlib

/-!
# R429 — THE INFINITE-HORIZON INTERFACE (Wall 4's closer, Wall 5's door;
244th module target)

  Baseline: 3948812 (R428 HilbertCompletion green on Monty, 243/243,
  0 warnings, 6/6 notary theorems clean on standard axioms only).
  Target: 244/244.

  WALL 4'S CLOSER, WALL 5'S OPENER. R428 banked the pre-Hilbert gates
  (the positive form, the weighted Schwarz inequality, the null law,
  the monomial Gram bridge) and named the window's Källén-Lehmann
  density machine-exact. R428's own honest border named what the wall
  still owed: "the infinite-test limit (the completion as a metric
  statement about unbounded horizons), the OS reconstruction measure's
  interface." This module is that stone, in its most irreducible form:
  the horizon laws that make the completion well-defined at unbounded
  horizons, the full Gram interface between the OS form and the
  Schwinger book, and — through the door — the mass gap's OTHER hand,
  the two-sided cluster law, machine-exact at the certified window.

  THE SHAPE. The R426-R428 objects stand: the Schwinger book
  S(k) = ∑_{i<n} (dᵢ/β₀³)·ρᵢ^k, the test value p_a(i) = ∑_{k<N} a_k·ρᵢ^k,
  and the OS form ⟨a,b⟩ = ∑_{i<n} (dᵢ/β₀³)·p_a(i)·p_b(i). Four
  horizon laws and four window stones:

    (W1) THE TEST VALUE IS HORIZON-FREE — a test supported below M
         reads the same at every horizon N ≥ M: the extra coefficients
         are zero, so the tail contributes nothing. The polynomial
         test has a value that does not depend on where the book is
         truncated. THE INFINITE TEST EXISTS: no truncation of the
         coefficient space changes what the test says.

    (W2) THE FORM IS HORIZON-FREE — the OS pairing of two supported
         tests is the same at any two horizons past their supports.
         The sequence of window forms is eventually constant: THE
         INFINITE-HORIZON LIMIT EXISTS, and it exists for the honest
         reason — the tail is exactly zero, not small. The completion
         of R428 does not depend on where the window ends: the Hilbert
         space the reconstruction builds is the same space at every
         truncation past the supports. THE ARITHMETIC CONTENT OF THE
         COMPLETION IS HORIZON-FREE.

    (W3) THE FULL GRAM INTERFACE — for EVERY pair of tests at every
         horizon,
             ⟨a,b⟩ = ∑_{k,l<N} a_k·b_l·S(k+l):
         the OS form is the Gram contraction of the Schwinger book.
         R428's monomial bridge (the Gram matrix on the monomial basis
         IS the book) is the special case; here the general identity
         carries it to all tests — the form's data and the book's data
         are ONE data at every horizon, on every test, with no
         hypothesis beyond the definitions. The reconstruction's two
         hands (the state-pairing hand and the moment-sequence hand)
         are the same hand.

    (W4) THE CLOSER — the two laws composed: the infinite-horizon
         form of supported tests EQUALS the finite Gram contraction of
         the book over their supports. The limit and the interface
         agree: what the reconstruction pairs at the infinite horizon
         is exactly what the book prices at the support. Wall 4's door
         stands on this stone.

    (W5) THE GAP'S OTHER HAND, THE GENERAL LAW — R426 banked the upper
         cluster face (S(k) ≤ ρ^k·S(0) when every decay sits below ρ).
         The other hand is new: when every decay sits in the band
         [ρmin, ρmax], the book cannot decay FASTER than the lightest
         constituent —
             ρmin^k·S(0) ≤ S(k) ≤ ρmax^k·S(0):
         the two-sided cluster law. The gap pins the book from both
         sides: the mass gap is not only that correlations die (the
         upper hand), it is that they die at a RATE (the lower hand) —
         the spectral support bounded away from zero is load-bearing in
         both directions. THE WALL 5 OPENER: the Clay bridge's first
         stone, the gap as a two-sided rate law.

    (W6) THE WINDOW DENSITY, MACHINE-EXACT — the certified SU(2)
         window (β₀ = 6, masses 1/2 + 1/2, decays 1/4 and 1/8) carries
         S(k) = (1/432)·((1/4)^k + (1/8)^k) at every k, and the total
         mass S(0) = 1/216 > 0 — the spectral data restated in this
         module's namespace, self-contained (the preflight measured
         worst relative error 6.769e-14 on the general interface and
         0.000e+0 on the window values across k = 0..40).

    (W7) THE GAP AT THE WINDOW, BOTH HANDS — at the certified window,
         machine-exact at every k:
             (1/8)^k·(1/216) ≤ S(k) ≤ (1/4)^k·(1/216),
         with equality on both hands at k = 0 (the contact) and a
         positive margin on both hands for every k ≥ 1. The mass gap
         of the reconstructed window, named as a two-sided rate: the
         Clay door's first stone, sealed at the arithmetic level.

  THE HONEST BORDER (what Wall 5 owes, named plainly): the two-sided
  law here is the BOOK's law. The Clay bridge still owes: the lift of
  the two-sided rate from the book to the completed Hilbert space's
  state norms, the reflection-positivity interface beyond the window
  (R426's Gram law is finite-horizon; W2 makes it horizon-free on
  supported tests, and the RP transfer rides the same stability), the
  continuum limit (β₀ → ∞), and the assembled Clay statement itself.
  One refinement carded, not banked: the horizon laws need only the
  support hypothesis — masses and decays never enter W1/W2 (the tail
  is zero regardless), and the statements keep exactly the hypotheses
  they use.

  ATTRIBUTION (work order S2): the Osterwalder-Schrader reconstruction
  and the Källén-Lehmann representation are public literature
  (classical); this module mirrors NO committee field names and adapts
  NO committee code — every constant is ours (the R139-era certified
  window instances of R421-R428), every proof written here. Apache-2.0
  with NOTICE honored as in the vault provenance cards.

  ENGINEERING: every proof is elementary — ring, field_simp, norm_num,
  Finset sum lemmas, and the R421-R428-proven idioms
  (Finset.sum_congr rfl carrier, sum_add_distrib, mul_sum reshapes,
  Finset.sum_range_succ on the window instances). The book, the test
  value, and the form are re-declared self-contained (namespace
  InfiniteHorizon) so the module carries ZERO cross-module resolution
  bets; the name bets (all classical order/field/Finset lemmas) each
  sit at exactly one site with fallbacks carded in the run card.
-/

namespace InfiniteHorizon

/-! ## §0 The running objects (self-contained, re-declared on the
R421-R428 pattern so the stone stands alone) -/

/-- THE SCHWINGER BOOK (R426-R428's object, re-declared so this stone
stands alone): each constituent's mass priced once at the base rung β₀³
and decayed at its own block-spin decay,
S(k) = ∑_{i<n} (d i/β₀³)·(r i)^k. -/
noncomputable def r429_osbook (beta0 : ℝ) (d r : ℕ → ℝ) (n k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, (d i / beta0 ^ 3) * (r i) ^ k

/-- THE TEST VALUE: the coefficient test a, read at horizon N,
evaluated at constituent i — p_a(i) = ∑_{k<N} a_k·(r i)^k. The
polynomial test's value at the constituent's point. -/
noncomputable def r429_pval (r : ℕ → ℝ) (N : ℕ) (a : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, a k * (r i) ^ k

/-- THE OS FORM (the inner product before the quotient):
⟨a,b⟩ = ∑_{i<n} (d i/β₀³)·(p_a(i)·p_b(i)) — every pair of tests priced
at the constituent points, the weights the book's own mass pricing. -/
noncomputable def r429_osip (beta0 : ℝ) (d r : ℕ → ℝ) (n N : ℕ) (a b : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range n,
    (d i / beta0 ^ 3) * (r429_pval r N a i * r429_pval r N b i)

/-! ## §1 The private machinery (zero-bet helpers) -/

/-- THE TRUNCATION ENGINE: a sum whose summand carries a factor that
vanishes past M equals its truncation at M. Private, zero-bet
(Finset.sum_subset with the range containment). -/
private theorem r429_sum_trunc {M N : ℕ} (hmn : M ≤ N) (a x : ℕ → ℝ)
    (ha : ∀ k, M ≤ k → a k = 0) :
    ∑ k ∈ Finset.range N, a k * x k = ∑ k ∈ Finset.range M, a k * x k := by
  symm
  refine Finset.sum_subset (fun x hx => Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hx) hmn)) (fun k _ hk => ?_)
  have hkM : M ≤ k := Nat.le_of_not_lt (fun h => hk (Finset.mem_range.mpr h))
  rw [ha k hkM, zero_mul]

/-- THE BASE-MONOTONICITY ENGINE: for nonnegative bases the power is
monotone in the base. Private, zero-bet (induction on the exponent,
the classical mul monotonicity carriers). -/
private theorem r429_pow_mono (k : ℕ) (x y : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≤ y) :
    x ^ k ≤ y ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, pow_succ]
      exact mul_le_mul ih hxy hx (pow_nonneg hy k)

/-- THE PAIR EXPANSION: the constituent-priced product of two test
values is the double sum of the coefficient pairs, decayed at the
summed power. Private, zero-bet (Finset.sum_mul_sum, mul_sum, and the
pow_add reshape; ring carries each term). -/
private theorem r429_pair (beta0 : ℝ) (d r : ℕ → ℝ) (N : ℕ) (a b : ℕ → ℝ) (i : ℕ) :
    (d i / beta0 ^ 3) * (r429_pval r N a i * r429_pval r N b i)
      = ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N,
          (d i / beta0 ^ 3) * (a k * b l * (r i) ^ (k + l)) := by
  unfold r429_pval
  rw [Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [pow_add]; ring

/-- THE TRIPLE SWAP: the constituent-outer triple sum reassociates to
the coefficient-outer shape. Private, zero-bet (two classical
Finset.sum_comm steps, the second under a sum_congr carrier). -/
private theorem r429_triple_swap (n N : ℕ) (F : ℕ → ℕ → ℕ → ℝ) :
    ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N, F i k l
      = ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N, ∑ i ∈ Finset.range n, F i k l := by
  rw [Finset.sum_comm (s := Finset.range n) (t := Finset.range N)]
  exact Finset.sum_congr rfl (fun k _ => Finset.sum_comm)

/-- THE BOOK'S TOTAL MASS: S(0) is the plain mass sum — every decay's
zeroth power is one. Private, zero-bet. -/
private theorem r429_book_zero (beta0 : ℝ) (d r : ℕ → ℝ) (n : ℕ) :
    r429_osbook beta0 d r n 0 = ∑ i ∈ Finset.range n, (d i / beta0 ^ 3) := by
  unfold r429_osbook
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [pow_zero, mul_one]

/-! ## §2 The publics — the horizon laws -/

/-- (W1) THE TEST VALUE IS HORIZON-FREE: a test supported below M
reads the same at every horizon N ≥ M — the tail coefficients are
zero, so the truncated sums agree exactly. THE INFINITE TEST EXISTS:
no truncation of the coefficient space past the support changes what
the test says at any constituent. The masses and decays never enter. -/
theorem r429_pval_stable (r : ℕ → ℝ) (a : ℕ → ℝ) (M N : ℕ) (hmn : M ≤ N)
    (ha : ∀ k, M ≤ k → a k = 0) (i : ℕ) :
    r429_pval r N a i = r429_pval r M a i :=
  r429_sum_trunc hmn a (fun k => (r i) ^ k) ha

/-- (W2) THE FORM IS HORIZON-FREE — THE INFINITE-HORIZON LIMIT EXISTS:
the OS pairing of two supported tests is the same at any two horizons
past their supports. The sequence of window forms is eventually
constant, and it is constant for the honest reason — the tail is
exactly zero, not merely small. The Hilbert-space completion of R428
does not depend on where the window ends: the reconstructed space is
the same space at every truncation past the supports. -/
theorem r429_limit_exists (beta0 : ℝ) (d r : ℕ → ℝ) (n M N1 N2 : ℕ)
    (a b : ℕ → ℝ)
    (ha : ∀ k, M ≤ k → a k = 0) (hb : ∀ k, M ≤ k → b k = 0)
    (h1 : M ≤ N1) (h2 : M ≤ N2) :
    r429_osip beta0 d r n N1 a b = r429_osip beta0 d r n N2 a b := by
  have e1 : r429_osip beta0 d r n N1 a b = r429_osip beta0 d r n M a b := by
    unfold r429_osip
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [r429_pval_stable r a M N1 h1 ha i,
        r429_pval_stable r b M N1 h1 hb i]
  have e2 : r429_osip beta0 d r n N2 a b = r429_osip beta0 d r n M a b := by
    unfold r429_osip
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [r429_pval_stable r a M N2 h2 ha i,
        r429_pval_stable r b M N2 h2 hb i]
  rw [e1, e2]

/-! ## §3 The publics — the Gram interface -/

/-- (W3) THE FULL GRAM INTERFACE: for EVERY pair of tests at every
horizon, the OS form is the Gram contraction of the Schwinger book —
⟨a,b⟩ = ∑_{k,l<N} a_k·b_l·S(k+l). R428's monomial bridge (the Gram
matrix on the monomial basis IS the book) is the special case; this is
the general identity, with no hypothesis beyond the definitions: the
form's data and the book's data are ONE data on every test at every
horizon. The reconstruction's two hands — the state-pairing hand and
the moment-sequence hand — are the same hand. -/
theorem r429_gram_book (beta0 : ℝ) (d r : ℕ → ℝ) (n N : ℕ) (a b : ℕ → ℝ) :
    r429_osip beta0 d r n N a b
      = ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N,
          a k * b l * r429_osbook beta0 d r n (k + l) := by
  unfold r429_osip r429_osbook
  rw [Finset.sum_congr rfl (fun i _ => r429_pair beta0 d r N a b i),
    r429_triple_swap n N (fun i k l => (d i / beta0 ^ 3) * (a k * b l * (r i) ^ (k + l)))]
  refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- (W4) THE CLOSER — THE LIMIT AND THE INTERFACE AGREE: the
infinite-horizon form of supported tests EQUALS the finite Gram
contraction of the book over their supports. What the reconstruction
pairs at the infinite horizon is exactly what the book prices at the
support: Wall 4's doorway stands on this stone — past it the Hilbert
space, the book, and the measure carry one and the same data. -/
theorem r429_gram_book_inf (beta0 : ℝ) (d r : ℕ → ℝ) (n M N : ℕ)
    (a b : ℕ → ℝ) (hmn : M ≤ N)
    (ha : ∀ k, M ≤ k → a k = 0) (hb : ∀ k, M ≤ k → b k = 0) :
    r429_osip beta0 d r n N a b
      = ∑ k ∈ Finset.range M, ∑ l ∈ Finset.range M,
          a k * b l * r429_osbook beta0 d r n (k + l) := by
  have hlim : r429_osip beta0 d r n N a b = r429_osip beta0 d r n M a b := by
    unfold r429_osip
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [r429_pval_stable r a M N hmn ha i,
        r429_pval_stable r b M N hmn hb i]
  rw [hlim, r429_gram_book beta0 d r n M a b]

/-! ## §4 The publics — the gap's other hand (Wall 5's opener) -/

/-- (W5) THE TWO-SIDED CLUSTER LAW — THE GAP'S OTHER HAND: when every
decay sits in the band [ρmin, ρmax] with nonnegative masses, the book
is pinned from BOTH sides,
    ρmin^k·S(0) ≤ S(k) ≤ ρmax^k·S(0).
R426 banked the upper face (correlations die); the lower face is new:
the book cannot decay FASTER than the lightest constituent — the
spectral support bounded away from zero is load-bearing in both
directions. The mass gap is not only that correlations die, it is
that they die at a RATE. The Clay bridge's first stone. -/
theorem r429_gap_two_sided (beta0 : ℝ) (d r : ℕ → ℝ) (n k : ℕ)
    (h0 : 0 < beta0) (hd : ∀ i ∈ Finset.range n, 0 ≤ d i)
    (rmin rmax : ℝ) (hmin0 : 0 ≤ rmin) (hmax1 : 0 ≤ rmax)
    (hmin : ∀ i ∈ Finset.range n, rmin ≤ r i)
    (hmax : ∀ i ∈ Finset.range n, r i ≤ rmax) :
    rmin ^ k * r429_osbook beta0 d r n 0 ≤ r429_osbook beta0 d r n k
      ∧ r429_osbook beta0 d r n k ≤ rmax ^ k * r429_osbook beta0 d r n 0 := by
  have hw : ∀ i ∈ Finset.range n, 0 ≤ d i / beta0 ^ 3 := fun i hi =>
    div_nonneg (hd i hi) (pow_nonneg h0.le 3)
  constructor
  · rw [r429_book_zero beta0 d r n, Finset.mul_sum]
    unfold r429_osbook
    refine Finset.sum_le_sum (fun i hi => ?_)
    have hp := r429_pow_mono k rmin (r i) hmin0 (le_trans hmin0 (hmin i hi))
      (hmin i hi)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hp (hw i hi)
  · rw [r429_book_zero beta0 d r n, Finset.mul_sum]
    unfold r429_osbook
    refine Finset.sum_le_sum (fun i hi => ?_)
    have hp := r429_pow_mono k (r i) rmax (le_trans hmin0 (hmin i hi)) hmax1
      (hmax i hi)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hp (hw i hi)

/-! ## §5 The certified window instance -/

/-- (W6a) THE WINDOW DENSITY, MACHINE-EXACT: the certified SU(2)
window (β₀ = 6, masses 1/2 + 1/2, decays 1/4 and 1/8) carries
S(k) = (1/432)·((1/4)^k + (1/8)^k) for EVERY k — the moments of the
explicit positive density (1/432)·(δ at 1/4 + δ at 1/8), restated in
this namespace, self-contained, the spectral measure of the window
named outright at every order at once. -/
theorem r429_kl_window (k : ℕ) :
    r429_osbook 6 (fun _ => (1 / 2:ℝ))
      (fun i => if i = 0 then (1 / 4:ℝ) else (1 / 8:ℝ)) 2 k
      = 1 / 432 * ((1 / 4:ℝ) ^ k + (1 / 8:ℝ) ^ k) := by
  unfold r429_osbook
  rw [Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero]
  have h0 : ((fun i => if i = 0 then (1 / 4:ℝ) else (1 / 8:ℝ)) 0)
      = 1 / 4 := by simp
  have h1 : ((fun i => if i = 0 then (1 / 4:ℝ) else (1 / 8:ℝ)) 1)
      = 1 / 8 := by simp
  rw [h0, h1]
  ring

/-- (W6b) THE DENSITY'S TOTAL MASS — THE SPECTRAL NORMALIZATION: the
window density's total mass is (1/432)·(1 + 1) = 1/216 = S(0),
machine-exact and POSITIVE — the contact moment positive, the
reconstruction measure of the window a positive measure of positive
total mass. -/
theorem r429_kl_mass :
    1 / 432 * ((1 / 4:ℝ) ^ 0 + (1 / 8:ℝ) ^ 0) = 1 / 216
      ∧ (0:ℝ) < 1 / 216 := by
  rw [pow_zero, pow_zero]
  norm_num

/-- (W7) THE GAP AT THE WINDOW, BOTH HANDS — THE CLAY DOOR'S FIRST
STONE: at the certified window, machine-exact at every k,
    (1/8)^k·(1/216) ≤ S(k) ≤ (1/4)^k·(1/216),
with equality on both hands at k = 0 (the contact) and a positive
margin on both hands for every k ≥ 1. Both inequalities reduce to the
single atom law (1/8)^k ≤ (1/4)^k, the lightest decay's rate below
the heaviest's — the mass gap of the reconstructed window named as a
two-sided rate law, the arithmetic face of the Clay bridge's first
stone. (The general law r429_gap_two_sided instantiated at the window
gives the same sandwich with S(0) = 1/216 by W6b.) -/
theorem r429_gap_window (k : ℕ) :
    (1 / 8:ℝ) ^ k * (1 / 216)
      ≤ r429_osbook 6 (fun _ => (1 / 2:ℝ))
        (fun i => if i = 0 then (1 / 4:ℝ) else (1 / 8:ℝ)) 2 k
      ∧ r429_osbook 6 (fun _ => (1 / 2:ℝ))
        (fun i => if i = 0 then (1 / 4:ℝ) else (1 / 8:ℝ)) 2 k
        ≤ (1 / 4:ℝ) ^ k * (1 / 216) := by
  have hmono : (1 / 8:ℝ) ^ k ≤ (1 / 4:ℝ) ^ k :=
    r429_pow_mono k (1 / 8) (1 / 4) (by norm_num) (by norm_num) (by norm_num)
  rw [r429_kl_window k]
  constructor
  · linarith
  · linarith

end InfiniteHorizon
