/-
  R332 — THE VOLUME-UNIFORM OS BOUND (THE FIRST INFINITE-VOLUME STONE).

  The card R331 named at its close: "the next card this one names: the
  volume-uniform OS bound — uniformity in L of the assembled slice
  positivity, the first stone of the infinite-volume limit." This is
  that card, in its most irreducible form.

  THE IRREDUCIBLE CUT: the assemblies (R330 spatial, R331 mixed) prove
  the slice form nonnegative AT EACH VOLUME SEPARATELY — for every L
  on its own. The infinite-volume limit needs UNIFORMITY: one set of
  constants serving every volume. Two facts make the uniformity
  honest, and both are already volume-blind:

  1. THE POSITIVITY CERTIFICATE IS L-FREE. The Gram collapse (R329)
     writes the slice form as a channel sum with coefficients
     `rcoef t n k = t^n * C(n,k) / n!` — no L, no index set, no
     volume anywhere. The 0 leg of the bracket is the SAME proof at
     every volume.

  2. THE MAGNITUDE IS CONTROLLED BY UNITARITY ALONE. For unitary link
     fields the plaquettes are unitary (products of unitaries), so
     ‖tr(P Q†)‖ ≤ N (the AM-GM/Frobenius bound, sharp at P = Q = 1), and the
     kernel obeys ‖K(P, Q)‖ ≤ exp(2tN) — no L. The bracket's upper
     leg is then

         ‖form‖ ≤ exp(2tN) * (∑ x, ‖c x‖)^2,

     with the ONLY volume dependence living in the coefficients' own
     budget ∑‖c‖ — the observable's size, never the lattice's.

  THE NAMED CARD (`r332_volume_uniform_os_bound`) makes the uniformity
  syntactic: at ANY two volumes L and L', for the SAME t, N and budget
  m, both planes' assembled slice forms (R330's spatial, R331's mixed)
  sit inside the SAME bracket [0, exp(2tN) * m^2]. One constant serves
  every torus: for a fixed observable budget the family of slice forms
  across volumes is uniformly bounded — the boundedness that lets
  infinite-volume limits exist. The card consumes unitarity (the OS
  measure's own hypothesis, the first card in the family to do so);
  the assemblies themselves consumed none.

  THE HONEST BORDER (the design's corpses, named):
  - THE BOUND WITHOUT UNITARITY IS FALSE: arbitrary complex entries
    scale the kernel's exponent without bound — no L-free constant
    exists for unbounded fields (the preflight's unitarity tooth).
  - THE BOUND WITHOUT THE BUDGET FACTOR IS FALSE: c = 1 everywhere
    grows the form like |torus|^2 (the preflight's budget tooth).
  - THE CONSTANT CANNOT SHRINK: at the identity field, ‖K‖ = exp(2tN)
    EXACTLY — the trace bound is sharp at P = Q = 1.
  - THIS CARD IS THE FIRST STONE ONLY. It does NOT claim the
    infinite-volume limit itself: no cross-volume consistency, no
    cylinder embedding L | L', no tightness, no OS reconstruction.
    OS reflection positivity is NOT claimed whole; the Balaban RG /
    continuum bridge stands. The next card this one names: the
    CYLINDER CONSISTENCY — the agreement of the slice forms under the
    torus embeddings, the second stone of the infinite-volume limit.

  Baseline: deb7e1b (R331 green, 146/146, notary 6/6 clean). Target
  147/147. Authoring hygiene carried from R331's Monty rulings:
  `unfold` + `simp only [↓reduceIte]` for the ite mirrors (no
  `if_pos`/`if_neg`), `Matrix.trace_mul_comm` over `trace_mul_cycle`,
  `[NeZero L]` wherever `Fintype (Fin 4 → ZMod L)` must synthesize.
-/

import YangMills.DualBook.MixedPlane

noncomputable section
namespace VolumeUniform
open NonabelianWilson TimeReflection WilsonChannel OSAssembly MixedPlane

local notation "conj" => starRingEnd ℂ

/-! ### 1. Unitary products, unitary plaquettes (the magnitude control) -/

/-- Products of unitary matrices are unitary. -/

private theorem unitary_mul332 {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : A * A.conjTranspose = 1) (hB : B * B.conjTranspose = 1) :
    (A * B) * (A * B).conjTranspose = 1 := by
  calc (A * B) * (A * B).conjTranspose
      = (A * B) * (B.conjTranspose * A.conjTranspose) := by rw [Matrix.conjTranspose_mul]
    _ = A * ((B * B.conjTranspose) * A.conjTranspose) := by simp only [Matrix.mul_assoc]
    _ = A * (1 * A.conjTranspose) := by rw [hB]
    _ = A * A.conjTranspose := by rw [one_mul]
    _ = 1 := hA

/-- THE UNITARY PLAQUETTE: the plaquette of a unitary link field is a
product of four unitaries, hence unitary. The only hypothesis the
volume-uniform bound consumes. -/

theorem r332_plaq_unitary {L : ℕ} {N : ℕ}
    {U Uinv : (Fin 4 → ZMod L) → Fin 4 → Matrix (Fin N) (Fin N) ℂ}
    (hUu : ∀ (x : Fin 4 → ZMod L) (μ : Fin 4), U x μ * (U x μ).conjTranspose = 1)
    (hUiu : ∀ (x : Fin 4 → ZMod L) (μ : Fin 4), Uinv x μ * (Uinv x μ).conjTranspose = 1)
    (x : Fin 4 → ZMod L) (μ ν : Fin 4) :
    plaq U Uinv x μ ν * (plaq U Uinv x μ ν).conjTranspose = 1 := by
  simp only [plaq]
  exact unitary_mul332
    (unitary_mul332 (unitary_mul332 (hUu x μ) (hUu (shift x μ) ν)) (hUiu (shift x ν) μ))
    (hUiu x ν)

/-- The corner-rotated plaquette (R331's `rotPlaq`) is unitary too —
the mixed-plane form's family has the same magnitude control. -/

theorem r332_rot_plaq_unitary {L : ℕ} {N : ℕ}
    {U Uinv : (Fin 4 → ZMod L) → Fin 4 → Matrix (Fin N) (Fin N) ℂ}
    (hUu : ∀ (x : Fin 4 → ZMod L) (μ : Fin 4), U x μ * (U x μ).conjTranspose = 1)
    (hUiu : ∀ (x : Fin 4 → ZMod L) (μ : Fin 4), Uinv x μ * (Uinv x μ).conjTranspose = 1)
    (x : Fin 4 → ZMod L) (μ ν : Fin 4) :
    rotPlaq U Uinv x μ ν * (rotPlaq U Uinv x μ ν).conjTranspose = 1 := by
  simp only [rotPlaq]
  exact unitary_mul332
    (unitary_mul332 (unitary_mul332 (hUu (shift x μ) ν) (hUiu (shift x ν) μ)) (hUiu x ν))
    (hUu x μ)

/-! ### 2. The reflected field's links are unitary (the ite mirrors,
rebuilt per the R330/R331 precedent, in the Monty-green shape) -/

private theorem reflU_unitary332 {L : ℕ} {N : ℕ}
    {U Uinv : (Fin 4 → ZMod L) → Fin 4 → Matrix (Fin N) (Fin N) ℂ}
    (hUu : ∀ (x : Fin 4 → ZMod L) (μ : Fin 4), U x μ * (U x μ).conjTranspose = 1)
    (hUiu : ∀ (x : Fin 4 → ZMod L) (μ : Fin 4), Uinv x μ * (Uinv x μ).conjTranspose = 1)
    (x : Fin 4 → ZMod L) (μ : Fin 4) :
    reflU U Uinv x μ * (reflU U Uinv x μ).conjTranspose = 1 := by
  by_cases hμ : μ = Fin.last 3
  · rw [hμ]
    unfold reflU
    simp only [↓reduceIte]
    exact hUiu (reflS x) (Fin.last 3)
  · unfold reflU
    simp only [hμ, ↓reduceIte]
    exact hUu (reflT x) μ

private theorem reflUinv_unitary332 {L : ℕ} {N : ℕ}
    {U Uinv : (Fin 4 → ZMod L) → Fin 4 → Matrix (Fin N) (Fin N) ℂ}
    (hUu : ∀ (x : Fin 4 → ZMod L) (μ : Fin 4), U x μ * (U x μ).conjTranspose = 1)
    (hUiu : ∀ (x : Fin 4 → ZMod L) (μ : Fin 4), Uinv x μ * (Uinv x μ).conjTranspose = 1)
    (x : Fin 4 → ZMod L) (μ : Fin 4) :
    reflUinv U Uinv x μ * (reflUinv U Uinv x μ).conjTranspose = 1 := by
  by_cases hμ : μ = Fin.last 3
  · rw [hμ]
    unfold reflUinv
    simp only [↓reduceIte]
    exact hUu (reflS x) (Fin.last 3)
  · unfold reflUinv
    simp only [hμ, ↓reduceIte]
    exact hUiu (reflT x) μ

/-! ### 3. The Frobenius law and the trace-pair magnitude -/

/-- The per-entry law `‖z‖^2 = (z * conj z).re` (the `Complex.mul_conj`
route, green since R329). -/

private theorem abs_sq_conj332 (z : ℂ) : ‖z‖ ^ 2 = (z * conj z).re := by
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- THE FROBENIUS LAW: a unitary matrix's entries have total squared
modulus N — each row is a unit vector, read off the diagonal of
`P P† = 1`. -/

private theorem frob_sq332 {N : ℕ} {P : Matrix (Fin N) (Fin N) ℂ}
    (hPu : P * P.conjTranspose = 1) :
    ∑ p : Fin N × Fin N, ‖P p.1 p.2‖ ^ 2 = (N : ℝ) := by
  have hdiag : ∀ i : Fin N, ∑ j : Fin N, (P i j * conj (P i j)).re = 1 := by
    intro i
    have h1 : (P * P.conjTranspose) i i = ∑ j : Fin N, P i j * conj (P i j) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def]
    rw [hPu, Matrix.one_apply_eq] at h1
    have h2 := congrArg Complex.re h1.symm
    simpa only [Complex.re_sum, Complex.one_re] using h2
  rw [Finset.sum_congr rfl fun p _ => abs_sq_conj332 (P p.1 p.2)]
  calc ∑ p : Fin N × Fin N, (P p.1 p.2 * conj (P p.1 p.2)).re
      = ∑ i : Fin N, ∑ j : Fin N, (P i j * conj (P i j)).re :=
        Fintype.sum_prod_type _
    _ = ∑ _i : Fin N, (1 : ℝ) := Finset.sum_congr rfl fun i _ => hdiag i
    _ = (N : ℝ) := by simp [Fintype.card_fin]

/-- THE TRACE-PAIR MAGNITUDE: for unitary matrices the conjugate-paired
trace obeys `‖tr(P Q†)‖ ≤ N` — the AM-GM route (2ab ≤ a² + b², sharp
at a = b), never Cauchy-Schwarz, so no inner-product machinery rides
the module. -/

private theorem abs_trace_bound332 {N : ℕ} {P Q : Matrix (Fin N) (Fin N) ℂ}
    (hPu : P * P.conjTranspose = 1) (hQu : Q * Q.conjTranspose = 1) :
    ‖(P * Q.conjTranspose).trace‖ ≤ (N : ℝ) := by
  have hfP := frob_sq332 hPu
  have hfQ := frob_sq332 hQu
  rw [r329_trace_pair P Q]
  have h1 : ‖∑ p : Fin N × Fin N, P p.1 p.2 * conj (Q p.1 p.2)‖
      ≤ ∑ p : Fin N × Fin N, ‖P p.1 p.2 * conj (Q p.1 p.2)‖ :=
    norm_sum_le Finset.univ _
  have h2 : ∑ p : Fin N × Fin N, ‖P p.1 p.2 * conj (Q p.1 p.2)‖
      = ∑ p : Fin N × Fin N, ‖P p.1 p.2‖ * ‖Q p.1 p.2‖ :=
    Finset.sum_congr rfl fun p _ => by rw [norm_mul, ← Complex.star_def, norm_star]
  have hpoint : ∀ p : Fin N × Fin N,
      2 * (‖P p.1 p.2‖ * ‖Q p.1 p.2‖)
        ≤ ‖P p.1 p.2‖ ^ 2 + ‖Q p.1 p.2‖ ^ 2 := by
    intro p
    have h3 : 0 ≤ (‖P p.1 p.2‖ - ‖Q p.1 p.2‖) ^ 2 := sq_nonneg _
    have h4 : (‖P p.1 p.2‖ - ‖Q p.1 p.2‖) ^ 2
        = ‖P p.1 p.2‖ ^ 2 - 2 * ‖P p.1 p.2‖ * ‖Q p.1 p.2‖ + ‖Q p.1 p.2‖ ^ 2 := by
      ring
    rw [h4] at h3
    linarith
  have h5 : 2 * ∑ p : Fin N × Fin N, ‖P p.1 p.2‖ * ‖Q p.1 p.2‖
      ≤ ∑ p : Fin N × Fin N, (‖P p.1 p.2‖ ^ 2 + ‖Q p.1 p.2‖ ^ 2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun p _ => hpoint p
  have h6 : ∑ p : Fin N × Fin N, (‖P p.1 p.2‖ ^ 2 + ‖Q p.1 p.2‖ ^ 2)
      = (N : ℝ) + (N : ℝ) := by
    rw [Finset.sum_add_distrib, hfP, hfQ]
  linarith

/-! ### 4. The kernel bound (L-free) -/

/-- THE KERNEL MAGNITUDE BOUND: for unitary matrices the OS kernel
obeys `‖K(P, Q)‖ ≤ exp(2tN)` — `‖exp z‖ = exp (Re z)` and the two
trace-pair magnitudes. The constant is sharp at `P = Q = 1` and
mentions no volume. -/

theorem r332_kernel_bound {N : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {P Q : Matrix (Fin N) (Fin N) ℂ}
    (hPu : P * P.conjTranspose = 1) (hQu : Q * Q.conjTranspose = 1) :
    ‖r329_kernel t P Q‖ ≤ Real.exp (2 * t * (N : ℝ)) := by
  have h1 := abs_trace_bound332 hPu hQu
  have h2 := abs_trace_bound332 hQu hPu
  have hre : (kernArg t P Q).re ≤ 2 * t * (N : ℝ) := by
    simp only [kernArg, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, zero_mul, sub_zero]
    have h3 : (P * Q.conjTranspose).trace.re ≤ (N : ℝ) :=
      le_trans (Complex.re_le_norm _) h1
    have h4 : (Q * P.conjTranspose).trace.re ≤ (N : ℝ) :=
      le_trans (Complex.re_le_norm _) h2
    have h5 : (P * Q.conjTranspose).trace.re + (Q * P.conjTranspose).trace.re ≤ 2 * (N : ℝ) := by
      linarith
    calc t * ((P * Q.conjTranspose).trace.re + (Q * P.conjTranspose).trace.re)
        ≤ t * (2 * (N : ℝ)) := mul_le_mul_of_nonneg_left h5 ht
      _ = 2 * t * (N : ℝ) := by ring
  simp only [r329_kernel]
  rw [Complex.norm_exp]
  exact Real.exp_le_exp.mpr hre

/-! ### 5. The form bound (the budget law) -/

/-- THE FORM BOUND: the OS quadratic form of a unitary family obeys
`‖form‖ ≤ exp(2tN) * (∑ ‖c‖)^2` — the triangle inequality over the
double sum, the kernel bound per pair, and `Finset.sum_mul_sum` for
the budget. The ONLY size the bound sees is the coefficients' own
`l^1` budget; the index set (the volume) never enters. -/

theorem r332_form_bound {N : ℕ} {S : Type} [Fintype S] {t : ℝ} (ht : 0 ≤ t)
    {P : S → Matrix (Fin N) (Fin N) ℂ}
    (hPu : ∀ a, P a * (P a).conjTranspose = 1)
    (c : S → ℂ) :
    ‖∑ a : S, ∑ b : S, conj (c a) * c b * r329_kernel t (P a) (P b)‖
      ≤ Real.exp (2 * t * (N : ℝ)) * (∑ a : S, ‖c a‖) ^ 2 := by
  have hK : ∀ a b, ‖r329_kernel t (P a) (P b)‖
      ≤ Real.exp (2 * t * (N : ℝ)) :=
    fun a b => r332_kernel_bound ht (hPu a) (hPu b)
  have h1 : ‖∑ a : S, ∑ b : S, conj (c a) * c b * r329_kernel t (P a) (P b)‖
      ≤ ∑ a : S, ‖∑ b : S, conj (c a) * c b * r329_kernel t (P a) (P b)‖ :=
    norm_sum_le Finset.univ _
  have h2 : ∀ a : S,
      ‖∑ b : S, conj (c a) * c b * r329_kernel t (P a) (P b)‖
        ≤ ∑ b : S, ‖conj (c a) * c b * r329_kernel t (P a) (P b)‖ :=
    fun a => norm_sum_le Finset.univ _
  have h3 : ∑ a : S, ∑ b : S, ‖conj (c a) * c b * r329_kernel t (P a) (P b)‖
      ≤ ∑ a : S, ∑ b : S, ‖c a‖ * ‖c b‖ * Real.exp (2 * t * (N : ℝ)) := by
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
    have heq : ‖conj (c a) * c b * r329_kernel t (P a) (P b)‖
        = ‖c a‖ * ‖c b‖ * ‖r329_kernel t (P a) (P b)‖ := by
      rw [norm_mul, norm_mul, ← Complex.star_def, norm_star]
    rw [heq]
    exact mul_le_mul_of_nonneg_left (hK a b) (by positivity)
  have h4 : ∑ a : S, ∑ b : S, ‖c a‖ * ‖c b‖ * Real.exp (2 * t * (N : ℝ))
      = Real.exp (2 * t * (N : ℝ)) * (∑ a : S, ‖c a‖) ^ 2 := by
    calc ∑ a : S, ∑ b : S, ‖c a‖ * ‖c b‖ * Real.exp (2 * t * (N : ℝ))
        = ∑ a : S, ∑ b : S,
            Real.exp (2 * t * (N : ℝ)) * (‖c a‖ * ‖c b‖) :=
          Finset.sum_congr rfl fun a _ =>
            Finset.sum_congr rfl fun b _ => by ring
      _ = Real.exp (2 * t * (N : ℝ)) * (∑ a : S, ∑ b : S, ‖c a‖ * ‖c b‖) := by
          simp_rw [← Finset.mul_sum]
      _ = Real.exp (2 * t * (N : ℝ)) * ((∑ a : S, ‖c a‖) * (∑ b : S, ‖c b‖)) := by
          rw [Finset.sum_mul_sum]
      _ = Real.exp (2 * t * (N : ℝ)) * (∑ a : S, ‖c a‖) ^ 2 := by
          rw [pow_two]
  exact le_trans (le_trans h1 (Finset.sum_le_sum fun a _ => h2 a))
    (le_trans h3 (le_of_eq h4))

/-! ### 6. The involution pullback (for the mixed plane's budget) -/

private theorem reflS_invol332 {L : ℕ} (x : Fin 4 → ZMod L) :
    reflS (reflS x) = x := by
  funext k
  by_cases hk : k = Fin.last 3
  · rw [hk]
    unfold reflS
    simp only [↓reduceIte]
    ring
  · unfold reflS
    simp only [hk, ↓reduceIte]

private def reflSEquiv332 {L : ℕ} : (Fin 4 → ZMod L) ≃ (Fin 4 → ZMod L) where
  toFun := reflS
  invFun := reflS
  left_inv := reflS_invol332
  right_inv := reflS_invol332

/-- THE BUDGET PULLBACK: reflecting the coefficients does not change
their `l^1` budget — the involution reindexes the sum. -/

theorem r332_abs_pullback {L : ℕ} [NeZero L] (c : (Fin 4 → ZMod L) → ℂ) :
    ∑ x : Fin 4 → ZMod L, ‖c (reflS x)‖ = ∑ x : Fin 4 → ZMod L, ‖c x‖ :=
  Equiv.sum_comp reflSEquiv332 (fun x => ‖c x‖)

/-! ### 7. The single-volume brackets (both planes) -/

/-- THE SPATIAL BRACKET: the assembled OS slice form of the REFLECTED
field (R330's spatial assembly) sits inside `[0, exp(2tN) * ‖c‖₁^2]` —
the lower leg R330's Gram positivity, the upper leg the form bound
through the reflected field's unitary plaquettes. -/

theorem r332_spatial_bracket {L : ℕ} [NeZero L] {N : ℕ}
    {U Uinv : (Fin 4 → ZMod L) → Fin 4 → Matrix (Fin N) (Fin N) ℂ}
    (hUu : ∀ (x : Fin 4 → ZMod L) (μ : Fin 4), U x μ * (U x μ).conjTranspose = 1)
    (hUiu : ∀ (x : Fin 4 → ZMod L) (μ : Fin 4), Uinv x μ * (Uinv x μ).conjTranspose = 1)
    (t : ℝ) (ht : 0 ≤ t) (μ ν : Fin 4)
    (c : (Fin 4 → ZMod L) → ℂ) :
    0 ≤ (∑ x : Fin 4 → ZMod L, ∑ y : Fin 4 → ZMod L,
        conj (c x) * c y
          * r329_kernel t
              (plaq (reflU U Uinv) (reflUinv U Uinv) x μ ν)
              (plaq (reflU U Uinv) (reflUinv U Uinv) y μ ν)).re
    ∧ (∑ x : Fin 4 → ZMod L, ∑ y : Fin 4 → ZMod L,
        conj (c x) * c y
          * r329_kernel t
              (plaq (reflU U Uinv) (reflUinv U Uinv) x μ ν)
              (plaq (reflU U Uinv) (reflUinv U Uinv) y μ ν)).re
      ≤ Real.exp (2 * t * (N : ℝ)) * (∑ x : Fin 4 → ZMod L, ‖c x‖) ^ 2 := by
  refine ⟨?_, ?_⟩
  · exact r330_os_refl_slice_pos t ht (fun a => a) (fun _ => μ) (fun _ => ν) c
  · have hPu : ∀ x : Fin 4 → ZMod L,
        plaq (reflU U Uinv) (reflUinv U Uinv) x μ ν
          * (plaq (reflU U Uinv) (reflUinv U Uinv) x μ ν).conjTranspose = 1 :=
      fun x => r332_plaq_unitary
        (reflU_unitary332 hUu hUiu) (reflUinv_unitary332 hUu hUiu) x μ ν
    have hb := r332_form_bound ht hPu c
    exact le_trans (Complex.re_le_norm _) hb

/-- THE MIXED BRACKET: the assembled OS mixed-plane slice form (R331's
assembly — the corner-rotated plaquettes with reflection-pulled
coefficients) sits inside the SAME bracket `[0, exp(2tN) * ‖c‖₁^2]`,
the pulled budget reindexed by the involution. -/

theorem r332_mixed_bracket {L : ℕ} [NeZero L] {N : ℕ}
    {U Uinv : (Fin 4 → ZMod L) → Fin 4 → Matrix (Fin N) (Fin N) ℂ}
    (hUu : ∀ (x : Fin 4 → ZMod L) (μ : Fin 4), U x μ * (U x μ).conjTranspose = 1)
    (hUiu : ∀ (x : Fin 4 → ZMod L) (μ : Fin 4), Uinv x μ * (Uinv x μ).conjTranspose = 1)
    {μ : Fin 4} (hμ : μ ≠ Fin.last 3)
    (t : ℝ) (ht : 0 ≤ t)
    (c : (Fin 4 → ZMod L) → ℂ) :
    0 ≤ (∑ x : Fin 4 → ZMod L, ∑ y : Fin 4 → ZMod L,
        conj (c (reflS x)) * c (reflS y)
          * r329_kernel t
              (rotPlaq U Uinv x (Fin.last 3) μ)
              (rotPlaq U Uinv y (Fin.last 3) μ)).re
    ∧ (∑ x : Fin 4 → ZMod L, ∑ y : Fin 4 → ZMod L,
        conj (c (reflS x)) * c (reflS y)
          * r329_kernel t
              (rotPlaq U Uinv x (Fin.last 3) μ)
              (rotPlaq U Uinv y (Fin.last 3) μ)).re
      ≤ Real.exp (2 * t * (N : ℝ)) * (∑ x : Fin 4 → ZMod L, ‖c x‖) ^ 2 := by
  refine ⟨?_, ?_⟩
  · exact r331_mixed_assembly U Uinv hμ t ht c
  · have hPu : ∀ x : Fin 4 → ZMod L,
        rotPlaq U Uinv x (Fin.last 3) μ
          * (rotPlaq U Uinv x (Fin.last 3) μ).conjTranspose = 1 :=
      fun x => r332_rot_plaq_unitary hUu hUiu x (Fin.last 3) μ
    have hb := r332_form_bound ht hPu (fun x => c (reflS x))
    rw [r332_abs_pullback c] at hb
    exact le_trans (Complex.re_le_norm _) hb

/-! ### 8. THE NAMED CARD: one constant serves every volume -/

/-- THE BUDGET SQUARE: a bounded budget bounds its square. -/

private theorem budget_sq332 {S : Type} [Fintype S] (c : S → ℂ) {m : ℝ}
    (hm : 0 ≤ m) (hc : ∑ a : S, ‖c a‖ ≤ m) :
    (∑ a : S, ‖c a‖) ^ 2 ≤ m ^ 2 := by
  have hnn : 0 ≤ ∑ a : S, ‖c a‖ :=
    Finset.sum_nonneg fun a _ => norm_nonneg _
  calc (∑ a : S, ‖c a‖) ^ 2
      = (∑ a : S, ‖c a‖) * (∑ a : S, ‖c a‖) := (pow_two _)
    _ ≤ m * m := mul_le_mul hc hc hnn hm
    _ = m ^ 2 := (pow_two _).symm

/-- THE VOLUME-UNIFORM OS BOUND: at ANY two volumes `L` and `L'`, for
the SAME `t`, `N` and budget `m`, the assembled slice positivity (BOTH
planes — R330's spatial, R331's mixed) sits inside the SAME bracket
`[0, exp(2tN) * m^2]` at both volumes. The constant mentions neither
volume: uniformity in `L` made syntactic — the first stone of the
infinite-volume limit. The 0 legs ride the green assemblies; the
upper legs are this card's magnitude control. -/

theorem r332_volume_uniform_os_bound {L L' : ℕ} [NeZero L] [NeZero L'] {N : ℕ}
    {U Uinv : (Fin 4 → ZMod L) → Fin 4 → Matrix (Fin N) (Fin N) ℂ}
    (hUu : ∀ (x : Fin 4 → ZMod L) (μ : Fin 4), U x μ * (U x μ).conjTranspose = 1)
    (hUiu : ∀ (x : Fin 4 → ZMod L) (μ : Fin 4), Uinv x μ * (Uinv x μ).conjTranspose = 1)
    {U' Uinv' : (Fin 4 → ZMod L') → Fin 4 → Matrix (Fin N) (Fin N) ℂ}
    (hUu' : ∀ (x : Fin 4 → ZMod L') (μ : Fin 4), U' x μ * (U' x μ).conjTranspose = 1)
    (hUiu' : ∀ (x : Fin 4 → ZMod L') (μ : Fin 4), Uinv' x μ * (Uinv' x μ).conjTranspose = 1)
    (t : ℝ) (ht : 0 ≤ t) {μ : Fin 4} (hμ : μ ≠ Fin.last 3) (ν : Fin 4)
    (c : (Fin 4 → ZMod L) → ℂ) (c' : (Fin 4 → ZMod L') → ℂ)
    (m : ℝ) (hm : 0 ≤ m)
    (hc : ∑ x : Fin 4 → ZMod L, ‖c x‖ ≤ m)
    (hc' : ∑ x : Fin 4 → ZMod L', ‖c' x‖ ≤ m) :
    0 ≤ (∑ x : Fin 4 → ZMod L, ∑ y : Fin 4 → ZMod L,
        conj (c x) * c y
          * r329_kernel t
              (plaq (reflU U Uinv) (reflUinv U Uinv) x μ ν)
              (plaq (reflU U Uinv) (reflUinv U Uinv) y μ ν)).re
    ∧ (∑ x : Fin 4 → ZMod L, ∑ y : Fin 4 → ZMod L,
        conj (c x) * c y
          * r329_kernel t
              (plaq (reflU U Uinv) (reflUinv U Uinv) x μ ν)
              (plaq (reflU U Uinv) (reflUinv U Uinv) y μ ν)).re
      ≤ Real.exp (2 * t * (N : ℝ)) * m ^ 2
    ∧ 0 ≤ (∑ x : Fin 4 → ZMod L, ∑ y : Fin 4 → ZMod L,
        conj (c (reflS x)) * c (reflS y)
          * r329_kernel t
              (rotPlaq U Uinv x (Fin.last 3) μ)
              (rotPlaq U Uinv y (Fin.last 3) μ)).re
    ∧ (∑ x : Fin 4 → ZMod L, ∑ y : Fin 4 → ZMod L,
        conj (c (reflS x)) * c (reflS y)
          * r329_kernel t
              (rotPlaq U Uinv x (Fin.last 3) μ)
              (rotPlaq U Uinv y (Fin.last 3) μ)).re
      ≤ Real.exp (2 * t * (N : ℝ)) * m ^ 2
    ∧ 0 ≤ (∑ x : Fin 4 → ZMod L', ∑ y : Fin 4 → ZMod L',
        conj (c' x) * c' y
          * r329_kernel t
              (plaq (reflU U' Uinv') (reflUinv U' Uinv') x μ ν)
              (plaq (reflU U' Uinv') (reflUinv U' Uinv') y μ ν)).re
    ∧ (∑ x : Fin 4 → ZMod L', ∑ y : Fin 4 → ZMod L',
        conj (c' x) * c' y
          * r329_kernel t
              (plaq (reflU U' Uinv') (reflUinv U' Uinv') x μ ν)
              (plaq (reflU U' Uinv') (reflUinv U' Uinv') y μ ν)).re
      ≤ Real.exp (2 * t * (N : ℝ)) * m ^ 2
    ∧ 0 ≤ (∑ x : Fin 4 → ZMod L', ∑ y : Fin 4 → ZMod L',
        conj (c' (reflS x)) * c' (reflS y)
          * r329_kernel t
              (rotPlaq U' Uinv' x (Fin.last 3) μ)
              (rotPlaq U' Uinv' y (Fin.last 3) μ)).re
    ∧ (∑ x : Fin 4 → ZMod L', ∑ y : Fin 4 → ZMod L',
        conj (c' (reflS x)) * c' (reflS y)
          * r329_kernel t
              (rotPlaq U' Uinv' x (Fin.last 3) μ)
              (rotPlaq U' Uinv' y (Fin.last 3) μ)).re
      ≤ Real.exp (2 * t * (N : ℝ)) * m ^ 2 := by
  have hsL := r332_spatial_bracket hUu hUiu t ht μ ν c
  have hmL := r332_mixed_bracket hUu hUiu hμ t ht c
  have hsL' := r332_spatial_bracket hUu' hUiu' t ht μ ν c'
  have hmL' := r332_mixed_bracket hUu' hUiu' hμ t ht c'
  have hE : 0 ≤ Real.exp (2 * t * (N : ℝ)) := Real.exp_nonneg _
  have bL : Real.exp (2 * t * (N : ℝ)) * (∑ x : Fin 4 → ZMod L, ‖c x‖) ^ 2
      ≤ Real.exp (2 * t * (N : ℝ)) * m ^ 2 :=
    mul_le_mul_of_nonneg_left (budget_sq332 c hm hc) hE
  have bL' : Real.exp (2 * t * (N : ℝ)) * (∑ x : Fin 4 → ZMod L', ‖c' x‖) ^ 2
      ≤ Real.exp (2 * t * (N : ℝ)) * m ^ 2 :=
    mul_le_mul_of_nonneg_left (budget_sq332 c' hm hc') hE
  exact ⟨hsL.1, le_trans hsL.2 bL, hmL.1, le_trans hmL.2 bL,
    hsL'.1, le_trans hsL'.2 bL', hmL'.1, le_trans hmL'.2 bL'⟩

end VolumeUniform
end
