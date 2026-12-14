/-
  R355 — THE CONDITIONAL KERNEL'S OPERATOR ALGEBRA
  (THE TWENTY-FOURTH INFINITE-VOLUME STONE).

  1. OPERATOR ALGEBRA (§1): `r355_conditional_linear`,
     `r355_conditional_nonneg`, `r355_conditional_mono`,
     `r355_conditional_abs`.
  2. REFINEMENT BOOKS (§2): `r355_conditional_congr`,
     `r355_conditional_factor`.
  3. PARTIAL-AVERAGING SEAL (§3): `r355_conditional_expectation_factor`.

  Baseline: 4c3f4a2 (R354 GaugeConditional green, 169/169, 0 warnings,
  7/7 notary clean). Target: 170/170.
-/

import YangMills.DualBook.GaugeConditional

noncomputable section
open scoped Classical
namespace GaugeKernel
open NonabelianWilson TimeReflection WilsonChannel OSAssembly MixedPlane VolumeUniform
open CylinderConsistency CylinderZMod CylinderFraction CylinderPushforward CylinderState
open CylinderFamily CylinderWeight CylinderFlow CylinderSemigroup PlaquetteFlow PlaquetteAction
open PlaquetteStabilizer ConnectivityCut GaugeQuotient GaugeMeasure GaugeProb GaugeLaplace
open GaugeGibbs GaugeFree GaugeUniform GaugeWhole GaugeConditional

/-! ### 0. Hoisted cards: width positivity, kernel zero, and kernel neg -/

/-- THE GAUGE-WIDTH IS POSITIVE (private): `0 < M` in ℝ. -/
private theorem r355_M_pos {M : ℕ} [NeZero M] :
    (0 : ℝ) < (M : ℝ) :=
  Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))

/-- THE KERNEL'S ZERO ENGINE (private): `γ_q(0) = 0`. -/
private theorem r355_kernel_zero {M : ℕ} [NeZero M] (q : r346_classes M) :
    r354_conditional (fun _ => (0 : ℝ)) q = 0 := by
  simp only [r354_conditional, Finset.sum_const, nsmul_eq_mul, mul_zero]

/-- THE KERNEL'S NEG ENGINE (private): `γ_q(-H) = -γ_q(H)`. -/
private theorem r355_kernel_neg {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (q : r346_classes M) :
    r354_conditional (fun g => -H g) q = -r354_conditional H q := by
  simp only [r354_conditional, Finset.sum_neg_distrib, mul_neg]

/-! ### 1. Operator algebra: linearity, positivity, monotonicity, Jensen bound -/

/-- THE KERNEL IS LINEAR IN ITS BOOK (§1's first law): `γ_q(aF + G) = a * γ_q(F) + γ_q(G)`. -/
theorem r355_conditional_linear {M : ℕ} [NeZero M] (a : ℝ)
    (F G : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (q : r346_classes M) :
    r354_conditional (fun g => a * F g + G g) q
      = a * r354_conditional F q + r354_conditional G q := by
  simp only [r354_conditional, Finset.sum_add_distrib]
  rw [← Finset.mul_sum]
  ring

/-- THE POSITIVITY BOOK (§1's second law): `0 ≤ H → 0 ≤ γ_q(H)`. -/
theorem r355_conditional_nonneg {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (q : r346_classes M)
    (hH : ∀ g, 0 ≤ H g) :
    0 ≤ r354_conditional H q := by
  simp only [r354_conditional]
  exact mul_nonneg (le_of_lt (div_pos one_pos (r355_M_pos (M := M))))
    (Finset.sum_nonneg fun g _ => hH g)

/-- THE KERNEL IS MONOTONE (§1's third law): `H ≤ K → γ_q(H) ≤ γ_q(K)`. -/
theorem r355_conditional_mono {M : ℕ} [NeZero M]
    (H K : ((Fin 4 → ZMod M) → ZMod M) → ℝ)
    (hHK : ∀ g, H g ≤ K g) (q : r346_classes M) :
    r354_conditional H q ≤ r354_conditional K q := by
  have h1 := r355_conditional_linear (1 : ℝ) K (fun g => -H g) q
  simp only [one_mul] at h1
  rw [r355_kernel_neg H q] at h1
  have h0 := r355_conditional_nonneg (fun g => K g + -H g) q
    (fun g => by linarith [hHK g])
  rw [h1] at h0
  linarith

/-- THE JENSEN BOUND (§1's fourth law): `|γ_q(H)| ≤ γ_q(|H|)`. -/
theorem r355_conditional_abs {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (q : r346_classes M) :
    |r354_conditional H q| ≤ r354_conditional (fun g => |H g|) q := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · rw [← r355_kernel_neg (fun g => |H g|) q]
    exact r355_conditional_mono (fun g => -(|H g|)) H
      (fun g => (abs_le.mp (le_refl |H g|)).1) q
  · exact r355_conditional_mono H (fun g => |H g|)
      (fun g => (abs_le.mp (le_refl |H g|)).2) q

/-! ### 2. Refinement books: support law and class-factor card -/

/-- THE SUPPORT LAW (§2's first law): books agreeing on `fiber q` share `γ_q`. -/
theorem r355_conditional_congr {M : ℕ} [NeZero M]
    (H H' : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (q : r346_classes M)
    (h : ∀ g ∈ r354_fiber q, H g = H' g) :
    r354_conditional H q = r354_conditional H' q := by
  simp only [r354_conditional]
  exact congrArg (fun S => (1 / (M : ℝ)) * S)
    (Finset.sum_congr rfl fun g hg => h g hg)

/-- THE CLASS-FACTOR REFINEMENT (§2's named card): `γ_q(K(π ·) * H) = K q * γ_q(H)`. -/
theorem r355_conditional_factor {M : ℕ} [NeZero M]
    (K : r346_classes M → ℝ) (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ)
    (q : r346_classes M) :
    r354_conditional (fun g => K (Quotient.mk (r346_setoid M) g) * H g) q
      = K q * r354_conditional H q := by
  simp only [r354_conditional]
  rw [Finset.sum_congr rfl
      (fun g (hg : g ∈ r354_fiber q) => by rw [(r354_fiber_mem q g).mp hg]),
    ← Finset.mul_sum]
  ring

/-! ### 3. Partial-averaging seal: DLR pull to the observed level -/

/-- THE PARTIAL-AVERAGING SEAL (§3's capstone): `∑_g (K(π g) * H g) * w_t(g) = E_t[K * γ(H)]`. -/
theorem r355_conditional_expectation_factor {M : ℕ} [NeZero M]
    (φ : ZMod M → ℝ) (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ)
    (K : r346_classes M → ℝ)
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) :
    ∑ g : ((Fin 4 → ZMod M) → ZMod M),
        K (Quotient.mk (r346_setoid M) g) * H g * r353_gibbs_whole φ A t g
      = r350_gexp φ A t (fun q => K q * r354_conditional H q) := by
  have hT := r354_conditional_expectation φ A t
    (fun g => K (Quotient.mk (r346_setoid M) g) * H g)
  have hR : r350_gexp φ A t (fun q => K q * r354_conditional H q)
      = ∑ q : r346_classes M,
          (K q * r354_conditional H q)
            * (1 / (Fintype.card (r346_classes M) : ℝ)) := by
    simp only [r350_gexp]
    exact Finset.sum_congr rfl fun _ _ => by rw [r352_gibbs_uniform]
  have hM : r350_gexp φ A t
      (fun q => r354_conditional
        (fun g => K (Quotient.mk (r346_setoid M) g) * H g) q)
      = ∑ q : r346_classes M,
          (r354_conditional
            (fun g => K (Quotient.mk (r346_setoid M) g) * H g) q)
            * (1 / (Fintype.card (r346_classes M) : ℝ)) := by
    simp only [r350_gexp]
    exact Finset.sum_congr rfl fun _ _ => by rw [r352_gibbs_uniform]
  have hBridge : ∑ q : r346_classes M,
      (r354_conditional (fun g => K (Quotient.mk (r346_setoid M) g) * H g) q)
        * (1 / (Fintype.card (r346_classes M) : ℝ))
      = ∑ q : r346_classes M,
          (K q * r354_conditional H q)
            * (1 / (Fintype.card (r346_classes M) : ℝ)) :=
    Finset.sum_congr rfl fun q _ => by rw [r355_conditional_factor K H q]
  exact hT.trans (hM.trans (hBridge.trans hR.symm))

end GaugeKernel
end
