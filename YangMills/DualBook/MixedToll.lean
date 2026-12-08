/-
R299 — THE GENERAL-M MIXED SPLIT (q · (X - mu)^m, the CRT/Bézout fusion)
=========================================================================

YangMills/DualBook/MixedToll.lean — namespace MixedToll — baseline d121e75
(R298, 114/114 green, notary 39/39 clean) — +1 import to FullComposite expecting 115/115.

THE STONE (one idea). R297 fused ONE doubled root with the coprime clean half at m = 2;
R298 priced the pure toll ladder at every multiplicity. R299 closes the seam R298
carded as its honest border #2: the general mixed family q · (X - mu)^m — one root
held m times beside a coprime clean half — SPLITS, and the split prices the whole
family under ONE rho. Three moves, no operator algebra, no convolution:

  (A) THE ROOT-SHIFTED CALCULUS AT DEPTH m, first principles. The operator ddmu mu
      (R298's X - mu on sequences) is pointwise additive, subtractive, and kills the
      zero function; the m-th iterate ddmum mu m inherits all three by induction.
      Its EIGENVALUE LAW at depth m — ddmum mu m (a·nu^k) = a·(nu - mu)^m·nu^k
      (ddmum_geom) — is one pow_succ and one ring per rung: the Bézout inversion's
      engine at every multiplicity.
  (B) THE SPLIT (the CRT/Bézout theorem at general m). If f is m-mixed-annihilated
      (MixedAnnM: its m-th root-shifted difference is clean-window annihilated, the
      composition form of q · (X - mu)^m) and the toll root shares NO root with the
      clean window, then f = g + u with g clean-annihilated and u annihilated by the
      iterated operator (r299_mixed_split). The Bézout coefficients are EXECUTED, not
      cited: each clean voice has a preimage under the operator — the same voice
      scaled by 1/(nu - mu)^m, which exists exactly because mu is not nu — and the
      residual lands in the kernel. When mu is nonzero the split sharpens to the
      FUSED BOOK LAW (r299_mixed_closed_form): clean geometric voices plus the R298
      toll form mu^k · span_m(k) — R294's amplitudes and R298's span in one closed
      form, at every multiplicity.
  (C) THE FUSED UNIFORMITY AT EVERY MULTIPLICITY. Over C the general-m mixed family
      carries exactly its toll: |f k| <= C·(k+1)^(m-1)·rho^k (r299_mixed_contraction)
      — the clean half pays no toll (R295's law, lifted one polynomial rung), the
      multiplicity-m half pays the whole ladder (R298's toll contraction), and the
      family carries the sum of the constants. The capstone binds every scale under
      ONE rho with per-scale multiplicity m i (r299_uniform_mixed_in_L): R297's fused
      capstone, climbed from the single (k+1) toll to the whole ladder.
  (D) THE WITNESS AND THE DATA. The both-halves witness at m = 3 (symbolic,
      non-vacuity): the clean voice 2·0^k ALIVE beside the depth-3 span (2, 3, 5) at
      the root 8 ALIVE (r299_witness_mixed) — and the span's annihilation
      (r299_witness_toll) upgrades R298's five-point kernel check (r298_toll_data) to
      EVERY index, symbolically, through the scaling law and Pascal's span law. The
      x0 = 1 book satisfies the COMPOSED depth-3 mixed window at the clean half X and
      the root 8 (r299_x1_mixed_data, kernel decide) and its fused split is ONE-SIDED
      — clean amplitude 0, toll span (8, 0, 0) (r299_x1_split_data, kernel decide):
      R297's mixed tooth and R298's triple tooth, certified in ONE window.

HONEST BORDERS (named debts, receipted in MixedToll_R299_receipt.txt).
1. The window-vs-window bridge (R298's border #1, carried forward unchanged):
   ddmum mu m f = 0 is the ITERATED-OPERATOR form of annihilation by (X - mu)^m; the
   split's toll half u is stated in the operator form, and its explicit coefficient
   vector (the depth-m annihilator c with Annihilated c m u) is a mechanical binomial
   expansion away, deliberately not authored.
2. The count identification (the torus configuration-count seam) — unchanged, still
   awaiting its precise statement (the R285 refute-before-author law holds it
   closed).
3. Window-bounded constants (the m-dependence of C, the binomial conditioning) — cut
   for irreducibility; per-scale existential constants ARE the uniformity-in-L claim.
4. Several DISTINCT toll roots at one scale (the full general annihilator
   q · the product of the (X - mu_j)^(m j)): this module fuses ONE multiplicity-m toll
   root per scale with the clean half; several toll roots per scale is the natural
   next seam.

HOUSE RULES. 0 errors, 0 warnings, 0 sorry, standard axioms
[propext, Classical.choice, Quot.sound] only. Kernel decides confined to the two
data teeth (small integer identities, milliseconds). Pure applications of the
R294/R295/R297/R298 laws plus first-principles ring algebra. Import: the R298 module
(which carries the chain back through R297 and R296 to Mathlib); nothing else. The
reserved keyword lambda is never used as a binder (the R296 Monty patch lesson): the
shifted root is mu throughout.
-/

import YangMills.DualBook.TollLadder

set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

namespace MixedToll

open CompanionSpectrum UniformJordan

variable {R : Type*} [CommRing R]

variable {F : Type*} [Field F]

/-! ## Section A — the root-shifted calculus at depth m (first principles) -/

/-- Pointwise additivity of the operator (the proof is `ring` after the unfold). -/
theorem ddmu_add (mu : R) (f g : ℕ → R) (k : ℕ) :
    TollLadder.ddmu mu (fun k => f k + g k) k
      = TollLadder.ddmu mu f k + TollLadder.ddmu mu g k := by
  show (f (k + 1) + g (k + 1)) - mu * (f k + g k)
      = (f (k + 1) - mu * f k) + (g (k + 1) - mu * g k)
  ring

/-- Pointwise subtractivity of the operator. -/
theorem ddmu_sub (mu : R) (f g : ℕ → R) (k : ℕ) :
    TollLadder.ddmu mu (fun k => f k - g k) k
      = TollLadder.ddmu mu f k - TollLadder.ddmu mu g k := by
  show (f (k + 1) - g (k + 1)) - mu * (f k - g k)
      = (f (k + 1) - mu * f k) - (g (k + 1) - mu * g k)
  ring

/-- The operator kills the zero function. -/
theorem ddmu_zero (mu : R) :
    TollLadder.ddmu mu (fun _ => (0 : R)) = fun _ => (0 : R) := by
  funext j
  show (0 : R) - mu * (0 : R) = (0 : R)
  ring

/-- Pointwise additivity of the m-th root-shifted difference (the induction that
lifts `ddmu_add` through the iterate). -/
theorem ddmum_add (mu : R) (m : ℕ) : ∀ f g : ℕ → R, ∀ k : ℕ,
    TollLadder.ddmum mu m (fun k => f k + g k) k
      = TollLadder.ddmum mu m f k + TollLadder.ddmum mu m g k := by
  induction m with
  | zero => intro f g k; rfl
  | succ n ih =>
      intro f g k
      have hstep : TollLadder.ddmu mu (fun k => f k + g k)
          = fun k => TollLadder.ddmu mu f k + TollLadder.ddmu mu g k := by
        funext j
        exact ddmu_add mu f g j
      show TollLadder.ddmum mu n (TollLadder.ddmu mu (fun k => f k + g k)) k
          = TollLadder.ddmum mu n (TollLadder.ddmu mu f) k
              + TollLadder.ddmum mu n (TollLadder.ddmu mu g) k
      rw [hstep, ih (TollLadder.ddmu mu f) (TollLadder.ddmu mu g) k]

/-- Pointwise subtractivity of the m-th root-shifted difference. -/
theorem ddmum_sub (mu : R) (m : ℕ) : ∀ f g : ℕ → R, ∀ k : ℕ,
    TollLadder.ddmum mu m (fun k => f k - g k) k
      = TollLadder.ddmum mu m f k - TollLadder.ddmum mu m g k := by
  induction m with
  | zero => intro f g k; rfl
  | succ n ih =>
      intro f g k
      have hstep : TollLadder.ddmu mu (fun k => f k - g k)
          = fun k => TollLadder.ddmu mu f k - TollLadder.ddmu mu g k := by
        funext j
        exact ddmu_sub mu f g j
      show TollLadder.ddmum mu n (TollLadder.ddmu mu (fun k => f k - g k)) k
          = TollLadder.ddmum mu n (TollLadder.ddmu mu f) k
              - TollLadder.ddmum mu n (TollLadder.ddmu mu g) k
      rw [hstep, ih (TollLadder.ddmu mu f) (TollLadder.ddmu mu g) k]

/-- The m-th root-shifted difference kills the zero function (the empty-sum leg of
the finite-additivity induction). -/
theorem ddmum_zero_fun (mu : R) (m : ℕ) :
    ∀ k : ℕ, TollLadder.ddmum mu m (fun _ => (0 : R)) k = 0 := by
  induction m with
  | zero => intro k; rfl
  | succ n ih =>
      intro k
      show TollLadder.ddmum mu n (TollLadder.ddmu mu (fun _ => (0 : R))) k = 0
      rw [ddmu_zero]
      exact ih k

/-- Finite additivity of the m-th root-shifted difference (the induction that lifts
`ddmum_add` to sums — the R297 `dd2_finset_sum` pattern, at every multiplicity). -/
theorem ddmum_sum (mu : R) (m : ℕ) {α : Type*} (s : α → ℕ → R) (S : Finset α) (k : ℕ) :
    TollLadder.ddmum mu m (fun k => ∑ i ∈ S, s i k) k
      = ∑ i ∈ S, TollLadder.ddmum mu m (s i) k := by
  classical
  induction S using Finset.induction with
  | empty =>
      have h0 : (fun k => ∑ i ∈ (∅ : Finset α), s i k) = fun _ => (0 : R) := by
        funext j
        simp
      rw [h0, ddmum_zero_fun mu m k]
      simp
  | insert a S' h ih =>
      have hfun : (fun k => ∑ i ∈ insert a S', s i k)
          = fun k => s a k + ∑ i ∈ S', s i k := by
        funext j
        rw [Finset.sum_insert h]
      have hstep : TollLadder.ddmum mu m (fun k => s a k + ∑ i ∈ S', s i k) k
          = TollLadder.ddmum mu m (fun k => s a k) k
              + TollLadder.ddmum mu m (fun k => ∑ i ∈ S', s i k) k :=
        ddmum_add mu m (fun k => s a k) (fun k => ∑ i ∈ S', s i k) k
      rw [hfun, hstep, ih, Finset.sum_insert h]

/-- THE EIGENVALUE LAW AT DEPTH m: the m-th root-shifted difference acts on each
geometric voice by multiplication by `(nu - mu)^m` — the Bézout inversion's engine at
every multiplicity. One `pow_succ` and one `ring` per rung. -/
theorem ddmum_geom (mu ν : R) (m : ℕ) : ∀ a : R, ∀ k : ℕ,
    TollLadder.ddmum mu m (fun k => a * ν ^ k) k = a * (ν - mu) ^ m * ν ^ k := by
  induction m with
  | zero =>
      intro a k
      show a * ν ^ k = a * (ν - mu) ^ 0 * ν ^ k
      rw [pow_zero, mul_one]
  | succ n ih =>
      intro a k
      have hstep : TollLadder.ddmu mu (fun k => a * ν ^ k)
          = fun k => (a * (ν - mu)) * ν ^ k := by
        funext j
        show a * ν ^ (j + 1) - mu * (a * ν ^ j) = (a * (ν - mu)) * ν ^ j
        rw [pow_succ]
        ring
      show TollLadder.ddmum mu n (TollLadder.ddmu mu (fun k => a * ν ^ k)) k
          = a * (ν - mu) ^ (n + 1) * ν ^ k
      rw [hstep, ih (a * (ν - mu)) k, pow_succ]
      ring

/-! ## Section B — the mixed window and the split (the CRT/Bézout theorem at general m) -/

/-- THE MIXED WINDOW AT GENERAL m: a sequence is m-mixed-annihilated when its m-th
root-shifted difference is clean-window annihilated — the window of `q · (X - mu)^m`
acting on `f`, as a composition, by construction (R297's composition law, climbed
from the doubled root to every multiplicity). -/
def MixedAnnM (c : ℕ → R) (d : ℕ) (mu : R) (m : ℕ) (f : ℕ → R) : Prop :=
  Annihilated c d (TollLadder.ddmum mu m f)

/-- THE CLEAN VOICES ARE MIXED AT EVERY MULTIPLICITY: a geometric voice at a root of
the clean window belongs to every m-mixed family with that clean half — its m-th
root-shifted difference is again a clean voice (the eigenvalue law rescales the
amplitude, the root is unchanged). -/
theorem r299_geom_mixed (c : ℕ → R) (d : ℕ) (mu : R) (m : ℕ) (a ν : R)
    (hroot : ν ^ d + ∑ j ∈ Finset.range d, c j * ν ^ j = 0) :
    MixedAnnM c d mu m (fun k => a * ν ^ k) := by
  have hdd : TollLadder.ddmum mu m (fun k => a * ν ^ k)
      = fun k => (a * (ν - mu) ^ m) * ν ^ k := by
    funext k
    rw [ddmum_geom]
  rw [MixedAnnM, hdd]
  exact geom_annihilated c d (a * (ν - mu) ^ m) ν hroot

/-- THE TOLL VOICES ARE MIXED IN EVERY FAMILY: any (X - mu)^m-annihilated sequence
(the operator form) is m-mixed for every clean half — the one-sided law the x0 = 1
book rides, at every multiplicity. -/
theorem r299_one_sided (c : ℕ → R) (d : ℕ) (mu : R) (m : ℕ) (f : ℕ → R)
    (hf : ∀ k, TollLadder.ddmum mu m f k = 0) : MixedAnnM c d mu m f := by
  have h0 : TollLadder.ddmum mu m f = fun _ => (0 : R) := by
    funext k
    exact hf k
  rw [MixedAnnM, h0]
  exact annihilated_zero c d

/-- THE GENERAL-M MIXED DECOMPOSITION (the CRT/Bézout split at every multiplicity,
in its most irreducible form): any m-mixed sequence splits as a clean half plus a
toll half — `f = g + u` with `g` annihilated by the clean window alone and `u` by
the root-shifted operator alone (the iterated form of `(X - mu)^m`). The Bézout
coefficients are EXECUTED, not cited: the preimage amplitudes `h i / (v i - mu)^m`
are the inverse of the root-shifted operator on each clean voice, which exists
exactly because the toll root shares no root with the clean window (the coprimality
hypothesis `hν` — the split's one load-bearing input, R297's law climbed from m = 2
to every m). -/
theorem r299_mixed_split (c : ℕ → F) (d : ℕ) (mu : F) (m : ℕ) (f : ℕ → F) (v : Fin d → F)
    (hroots : ∀ i : Fin d, v i ^ d + ∑ j ∈ Finset.range d, c j * v i ^ j = 0)
    (hdist : ∀ i j : Fin d, i ≠ j → v i ≠ v j)
    (hν : ∀ i : Fin d, mu ≠ v i)
    (hf : MixedAnnM c d mu m f) :
    ∃ g u : ℕ → F, Annihilated c d g ∧ (∀ k, TollLadder.ddmum mu m u k = 0)
      ∧ ∀ k, f k = g k + u k := by
  -- the m-th difference is clean: R294's closed form gives its amplitudes
  have hfa : Annihilated c d (TollLadder.ddmum mu m f) := hf
  obtain ⟨h, hh⟩ := r294_closed_form c v hroots hdist (TollLadder.ddmum mu m f) hfa
  -- the preimage amplitudes: the Bézout coefficients, executed at depth m
  have hvoice : ∀ (i : Fin d) (k : ℕ),
      TollLadder.ddmum mu m (fun k => (h i / (v i - mu) ^ m) * v i ^ k) k
        = h i * v i ^ k := by
    intro i k
    have hv : v i - mu ≠ 0 := fun hcon => hν i (eq_of_sub_eq_zero hcon).symm
    have hne := pow_ne_zero m hv
    have hcan : (h i / (v i - mu) ^ m) * (v i - mu) ^ m = h i := by
      rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hne, mul_one]
    have hgeom := ddmum_geom mu (v i) m (h i / (v i - mu) ^ m) k
    rw [hgeom, hcan]
  refine ⟨fun k => ∑ i : Fin d, (h i / (v i - mu) ^ m) * v i ^ k,
    fun k => f k - ∑ i : Fin d, (h i / (v i - mu) ^ m) * v i ^ k, ?_, ?_, ?_⟩
  · -- the clean half: a sum of clean geometric voices
    refine annihilated_finset_sum c d
      (fun i k => (h i / (v i - mu) ^ m) * v i ^ k) Finset.univ ?_
    intro i _
    exact geom_annihilated c d _ (v i) (hroots i)
  · -- the toll half: its m-th root-shifted difference vanishes (the preimage
    -- inverts the operator)
    intro k
    have hdd : TollLadder.ddmum mu m
        (fun k => f k - ∑ i : Fin d, (h i / (v i - mu) ^ m) * v i ^ k) k
        = TollLadder.ddmum mu m f k
          - TollLadder.ddmum mu m
              (fun k => ∑ i : Fin d, (h i / (v i - mu) ^ m) * v i ^ k) k :=
      ddmum_sub mu m f
        (fun k => ∑ i : Fin d, (h i / (v i - mu) ^ m) * v i ^ k) k
    have hsum : TollLadder.ddmum mu m
        (fun k => ∑ i : Fin d, (h i / (v i - mu) ^ m) * v i ^ k) k
        = ∑ i : Fin d,
            TollLadder.ddmum mu m (fun k => (h i / (v i - mu) ^ m) * v i ^ k) k :=
      ddmum_sum mu m (fun i k => (h i / (v i - mu) ^ m) * v i ^ k) Finset.univ k
    rw [hdd, hsum, Finset.sum_congr rfl (fun i _ => hvoice i k), ← hh k]
    ring
  · -- the assembly: f is the sum of its halves
    intro k
    ring

/-- THE FUSED BOOK LAW AT GENERAL m: when the toll root is nonzero, the split
sharpens to the amplitude statement — every m-mixed sequence is a sum of clean
geometric voices plus the R298 toll form `mu^k · span_m(k)`. R294's clean amplitudes
and R298's binomial span in one closed form, at every multiplicity. -/
theorem r299_mixed_closed_form (c : ℕ → F) (d : ℕ) (mu : F) (m : ℕ) (f : ℕ → F)
    (v : Fin d → F)
    (hroots : ∀ i : Fin d, v i ^ d + ∑ j ∈ Finset.range d, c j * v i ^ j = 0)
    (hdist : ∀ i j : Fin d, i ≠ j → v i ≠ v j)
    (hν : ∀ i : Fin d, mu ≠ v i) (hmu : mu ≠ 0)
    (hf : MixedAnnM c d mu m f) :
    ∃ (a : Fin d → F) (b : ℕ → F),
      ∀ k, f k = (∑ i : Fin d, a i * v i ^ k)
        + mu ^ k * ∑ j ∈ Finset.range m, b j * TollLadder.bino j k := by
  obtain ⟨g, u, hg, hu, hsplit⟩ := r299_mixed_split c d mu m f v hroots hdist hν hf
  obtain ⟨a, ha⟩ := r294_closed_form c v hroots hdist g hg
  obtain ⟨b, hb⟩ := TollLadder.r298_toll_form mu hmu m u hu
  refine ⟨a, b, fun k => ?_⟩
  rw [hsplit k, ha k, hb k]

/-! ## Section C — the fused uniformity at every multiplicity (over ℂ) -/

/-- THE GENERAL-M MIXED TOLL LAW: one m-mixed sequence, exactly its toll —
`|f k| ≤ C·(k+1)^(m-1)·rho^k`. The clean half pays no toll (R295's sequence-level
law, lifted one polynomial rung), the multiplicity-m half pays the whole ladder
(R298's toll contraction), and the family carries the sum of the constants. The
degenerate scales are honest: at m = 0 and m = 1 the exponent (m - 1) vanishes in ℕ
and the bound is the clean family's own. -/
theorem r299_mixed_contraction (c : ℕ → ℂ) (d : ℕ) (mu : ℂ) (m : ℕ) (f : ℕ → ℂ)
    (v : Fin d → ℂ)
    (hroots : ∀ i : Fin d, v i ^ d + ∑ j ∈ Finset.range d, c j * v i ^ j = 0)
    (hdist : ∀ i j : Fin d, i ≠ j → v i ≠ v j)
    (hν : ∀ i : Fin d, mu ≠ v i)
    (hf : MixedAnnM c d mu m f) (ρ : ℝ) (hρ : 0 < ρ)
    (hmu : ‖mu‖ ≤ ρ) (hρv : ∀ i : Fin d, ‖v i‖ ≤ ρ) :
    ∃ C : ℝ, ∀ k, ‖f k‖
      ≤ C * ((k : ℝ) + 1) ^ (m - 1) * ρ ^ k := by
  obtain ⟨g, u, hg, hu, hsplit⟩ := r299_mixed_split c d mu m f v hroots hdist hν hf
  obtain ⟨A, hA⟩ := r296_clean_contraction c g hg v hroots hdist ρ hρv
  obtain ⟨B, hB⟩ := TollLadder.r298_toll_contraction mu m u ρ hρ hmu hu
  -- normalize the constants nonnegative and lift to the (k+1)^(m-1) scale
  have hA2 : ∀ j, ‖g j‖ ≤ |A| * ((j : ℝ) + 1) ^ (m - 1) * ρ ^ j := by
    intro j
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith
    have hjρ : (0 : ℝ) ≤ ρ ^ j := by positivity
    have hjpow : (1 : ℝ) ≤ ((j : ℝ) + 1) ^ (m - 1) :=
      TollLadder.one_le_pow_base ((j : ℝ) + 1) hj1 (m - 1)
    have hjp : (1 : ℝ) * ρ ^ j ≤ ((j : ℝ) + 1) ^ (m - 1) * ρ ^ j :=
      mul_le_mul_of_nonneg_right hjpow hjρ
    have hA1 : ‖g j‖ ≤ |A| * ρ ^ j := by
      have hAj := hA j
      calc ‖g j‖ ≤ A * ρ ^ j := hAj
        _ ≤ |A| * ρ ^ j := mul_le_mul_of_nonneg_right (le_abs_self A) hjρ
    calc ‖g j‖ ≤ |A| * ρ ^ j := hA1
      _ = |A| * (1 * ρ ^ j) := by ring
      _ ≤ |A| * (((j : ℝ) + 1) ^ (m - 1) * ρ ^ j) :=
          mul_le_mul_of_nonneg_left hjp (abs_nonneg A)
      _ = |A| * ((j : ℝ) + 1) ^ (m - 1) * ρ ^ j := by ring
  have hB2 : ∀ j, ‖u j‖ ≤ |B| * ((j : ℝ) + 1) ^ (m - 1) * ρ ^ j := by
    intro j
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith
    have hjρ : (0 : ℝ) ≤ ρ ^ j := by positivity
    have hjpow : (1 : ℝ) ≤ ((j : ℝ) + 1) ^ (m - 1) :=
      TollLadder.one_le_pow_base ((j : ℝ) + 1) hj1 (m - 1)
    have hjt : (0 : ℝ) ≤ ((j : ℝ) + 1) ^ (m - 1) := by linarith
    have hBj := hB j
    calc ‖u j‖ ≤ B * ((j : ℝ) + 1) ^ (m - 1) * ρ ^ j := hBj
      _ ≤ |B| * ((j : ℝ) + 1) ^ (m - 1) * ρ ^ j :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self B) hjt) hjρ
  refine ⟨|A| + |B|, fun k => ?_⟩
  calc ‖f k‖ = ‖g k + u k‖ := by rw [hsplit k]
    _ ≤ ‖g k‖ + ‖u k‖ := norm_add_le _ _
    _ ≤ (|A| * ((k : ℝ) + 1) ^ (m - 1) * ρ ^ k)
          + (|B| * ((k : ℝ) + 1) ^ (m - 1) * ρ ^ k) := add_le_add (hA2 k) (hB2 k)
    _ = (|A| + |B|) * ((k : ℝ) + 1) ^ (m - 1) * ρ ^ k := by ring

/-- THE FUSED UNIFORMITY-IN-L AT EVERY MULTIPLICITY: every scale's m-mixed book —
clean half `c i` with root splitting `v i`, toll root `mu i` held `m i` times — obeys
`|f i k| ≤ C i·(k+1)^(m i - 1)·rho^k` under ONE rho for the whole family. The general
family book law: the (k+1)^(m i - 1) toll is carried exactly where the multiplicity
lives, at every scale, forever — R297's capstone, climbed to the whole ladder. -/
theorem r299_uniform_mixed_in_L {ι : Type*} (d : ι → ℕ) (m : ι → ℕ) (c : ι → ℕ → ℂ)
    (mu : ι → ℂ) (v : ∀ i, Fin (d i) → ℂ) (f : ι → ℕ → ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (hroots : ∀ i (j : Fin (d i)),
      v i j ^ (d i) + ∑ r ∈ Finset.range (d i), c i r * v i j ^ r = 0)
    (hdist : ∀ i (j j' : Fin (d i)), j ≠ j' → v i j ≠ v i j')
    (hν : ∀ i (j : Fin (d i)), mu i ≠ v i j)
    (hmu : ∀ i, ‖mu i‖ ≤ ρ)
    (hρv : ∀ i (j : Fin (d i)), ‖v i j‖ ≤ ρ)
    (hann : ∀ i, MixedAnnM (c i) (d i) (mu i) (m i) (f i)) :
    ∃ C : ι → ℝ, ∀ i k, ‖f i k‖
      ≤ C i * ((k : ℝ) + 1) ^ (m i - 1) * ρ ^ k := by
  have hall : ∀ i : ι, ∃ C : ℝ, ∀ k,
      ‖f i k‖ ≤ C * ((k : ℝ) + 1) ^ (m i - 1) * ρ ^ k := by
    intro i
    exact r299_mixed_contraction (c i) (d i) (mu i) (m i) (f i) (v i) (hroots i)
      (hdist i) (hν i) (hann i) ρ hρ (hmu i) (hρv i)
  choose C hC using hall
  exact ⟨C, hC⟩

/-! ## Section D — the witness and the data (m = 3, the root 8, the x0 = 1 book) -/

/-- The witness's toll amplitudes: the depth-3 span (2, 3, 5) — R298's would-be
triple voice. -/
def wtoll : ℕ → ℤ :=
  fun j => match j with
    | 0 => 2
    | 1 => 3
    | _ => 5

/-- THE SPELLING BRIDGE: the witness's span IS R298's triple voice —
`2·C(k,0) + 3·C(k,1) + 5·C(k,2) = 2 + 3k + 5·C(k,2)` — three binomial evaluations
(first principles: the left edge is one, the step voice is k, the second voice is
the diagonal). -/
theorem r299_witness_voice (k : ℕ) :
    ∑ j ∈ Finset.range 3, wtoll j * TollLadder.bino j k
      = (2 : ℤ) + 3 * ((k : ℕ) : ℤ) + 5 * (((k : ℕ).choose 2) : ℤ) := by
  have h0 : wtoll 0 = (2 : ℤ) := rfl
  have h1 : wtoll 1 = (3 : ℤ) := rfl
  have h2 : wtoll 2 = (5 : ℤ) := rfl
  have hb0 : TollLadder.bino 0 k = (1 : ℤ) := TollLadder.bino_zero k
  have hb1 : TollLadder.bino 1 k = ((k : ℕ) : ℤ) := by
    show (((k : ℕ).choose 1) : ℤ) = ((k : ℕ) : ℤ)
    rw [Nat.choose_one_right]
  have hb2 : TollLadder.bino 2 k = (((k : ℕ).choose 2) : ℤ) := rfl
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, h0, h1, h2, hb0, hb1, hb2]
  ring

/-- THE CLEAN PART OF THE WITNESS: the m-th root-shifted difference of the 0-voice
vanishes from the first step on (the mixed window at depth 1 tests exactly the
positive indices — the eigenvalue law turns the voice into `2·(-8)^3·0^k`, and the
exponential dies from k = 1 on). -/
theorem r299_witness_clean (j : ℕ) (hj : 1 ≤ j) :
    TollLadder.ddmum (8 : ℤ) 3 (fun k => 2 * (0 : ℤ) ^ k) j = 0 := by
  have hgeom := ddmum_geom (8 : ℤ) (0 : ℤ) 3 2 j
  rw [hgeom, zero_pow (by omega)]
  ring

/-- THE WITNESS'S TOLL VOICE, SYMBOLICALLY: the depth-3 span (2, 3, 5) at the root 8
is annihilated by the root-shifted window `(X - 8)^3` at EVERY index — the scaling
law slides the exponential out and Pascal's span law (R298) kills the difference.
R298's five-point kernel tooth (`r298_toll_data`) is hereby certified for all k. -/
theorem r299_witness_toll (j : ℕ) :
    TollLadder.ddmum (8 : ℤ) 3
      (fun k => (8 : ℤ) ^ k * ∑ i ∈ Finset.range 3, wtoll i * TollLadder.bino i k) j
      = 0 := by
  have hsc : TollLadder.ddmum (8 : ℤ) 3
      (fun k => (8 : ℤ) ^ k * ∑ i ∈ Finset.range 3, wtoll i * TollLadder.bino i k) j
      = (8 : ℤ) ^ (j + 3)
          * TollLadder.ddm 3
              (fun k => ∑ i ∈ Finset.range 3, wtoll i * TollLadder.bino i k) j :=
    TollLadder.ddmum_scale (8 : ℤ) 3
      (fun k => ∑ i ∈ Finset.range 3, wtoll i * TollLadder.bino i k) j
  have hzero : TollLadder.ddm 3
      (fun k => ∑ i ∈ Finset.range 3, wtoll i * TollLadder.bino i k) j = 0 :=
    TollLadder.r298_span_ann 3 wtoll j
  rw [hsc, hzero]
  ring

/-- THE BOTH-HALVES WITNESS AT GENERAL m (symbolic, non-vacuity): the clean voice
`2·0^k` ALIVE beside the depth-3 span (2, 3, 5) at the root 8 ALIVE — `MixedAnnM`
at the clean half X (the depth-1 zero window) with the root 8 held three times. The
general-m mixed family is neither the clean family nor the toll family, and the
fusion carries both voices at once. -/
theorem r299_witness_mixed :
    MixedAnnM (fun _ => (0 : ℤ)) 1 (8 : ℤ) 3
      (fun k => 2 * (0 : ℤ) ^ k
        + (8 : ℤ) ^ k * ∑ i ∈ Finset.range 3, wtoll i * TollLadder.bino i k) := by
  intro k
  have hsplit : TollLadder.ddmum (8 : ℤ) 3
      (fun k => 2 * (0 : ℤ) ^ k
        + (8 : ℤ) ^ k * ∑ i ∈ Finset.range 3, wtoll i * TollLadder.bino i k) (k + 1)
      = TollLadder.ddmum (8 : ℤ) 3 (fun k => 2 * (0 : ℤ) ^ k) (k + 1)
          + TollLadder.ddmum (8 : ℤ) 3
              (fun k => (8 : ℤ) ^ k
                * ∑ i ∈ Finset.range 3, wtoll i * TollLadder.bino i k) (k + 1) :=
    ddmum_add (8 : ℤ) 3 (fun k => 2 * (0 : ℤ) ^ k)
      (fun k => (8 : ℤ) ^ k * ∑ i ∈ Finset.range 3, wtoll i * TollLadder.bino i k)
        (k + 1)
  show TollLadder.ddmum (8 : ℤ) 3
      (fun k => 2 * (0 : ℤ) ^ k
        + (8 : ℤ) ^ k * ∑ i ∈ Finset.range 3, wtoll i * TollLadder.bino i k) (k + 1)
      + ∑ i ∈ Finset.range 1, (fun _ => (0 : ℤ)) i
          * TollLadder.ddmum (8 : ℤ) 3
              (fun k => 2 * (0 : ℤ) ^ k
                + (8 : ℤ) ^ k * ∑ i ∈ Finset.range 3, wtoll i * TollLadder.bino i k)
                  (k + i) = 0
  rw [hsplit, r299_witness_clean (k + 1) (Nat.le_add_left 1 k),
    r299_witness_toll (k + 1)]
  simp

/-- THE COMPOSED-WINDOW TOOTH: the x0 = 1 book — R295's sixteen certified values —
satisfies the general-m mixed window at the clean half X and the root 8 held three
times: the composed window `book(k+4) - 24·book(k+3) + 192·book(k+2) - 512·book(k+1)
= 0` on the whole certified overlap (kernel decide). The book lives in the general-m
mixed family — R297's mixed tooth and R298's triple tooth, certified in ONE window. -/
theorem r299_x1_mixed_data :
    (List.range 12).all (fun k =>
      decide (SquarefreeBooks.x1Book.getD (k + 4) 0
        - 24 * SquarefreeBooks.x1Book.getD (k + 3) 0
        + 192 * SquarefreeBooks.x1Book.getD (k + 2) 0
        - 512 * SquarefreeBooks.x1Book.getD (k + 1) 0 = 0)) = true := by
  decide

/-- THE ONE-SIDED FUSED SPLIT TOOTH: the book's general-m mixed amplitudes — clean
voice at the root 0 with amplitude ZERO, toll span at the root 8 with amplitudes
(8, 0, 0) — reproduce the book on the whole certified window (kernel decide): the CRT
split of the data at multiplicity 3 is ONE-SIDED, the clean half empty, both higher
toll amplitudes dead. R297's split tooth and R298's triple split, fused. -/
theorem r299_x1_split_data :
    (List.range 16).all (fun k =>
      decide ((0 : ℤ) * (0 : ℤ) ^ k
        + ((8 : ℤ) + 0 * ((k : ℕ) : ℤ) + 0 * (((k : ℕ).choose 2) : ℤ)) * (8 : ℤ) ^ k
        = SquarefreeBooks.x1Book.getD k 0)) = true := by
  decide

/-
### The notary (axiom audit) — 20 public theorems, every one audited in-module.
Expected: [propext, Classical.choice, Quot.sound] only.
-/

#print axioms ddmu_add
#print axioms ddmu_sub
#print axioms ddmu_zero
#print axioms ddmum_add
#print axioms ddmum_sub
#print axioms ddmum_zero_fun
#print axioms ddmum_sum
#print axioms ddmum_geom
#print axioms r299_geom_mixed
#print axioms r299_one_sided
#print axioms r299_mixed_split
#print axioms r299_mixed_closed_form
#print axioms r299_mixed_contraction
#print axioms r299_uniform_mixed_in_L
#print axioms r299_witness_voice
#print axioms r299_witness_clean
#print axioms r299_witness_toll
#print axioms r299_witness_mixed
#print axioms r299_x1_mixed_data
#print axioms r299_x1_split_data

end MixedToll
