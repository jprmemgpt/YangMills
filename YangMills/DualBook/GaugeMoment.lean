/-
  R357 — THE MOMENT BOOK
  (THE TWENTY-SIXTH INFINITE-VOLUME STONE).

  1. FIBER MOMENT LAWS (§1): `r357_conditional_sq_bound`,
     `r357_conditional_var_bound`, `r357_conditional_abs_bound`.
  2. CLASS-EXPECTATION BOUND (§2): `r357_gexp_bound`.
  3. TWO-LEVEL CAPSTONES (§3): `r357_whole_moment_tower`,
     `r357_whole_moment_bound`.

  Baseline: ff8248c (R356 GaugeFluctuation green, 171/171, 0 warnings,
  6/6 notary clean). Target: 172/172.
-/

import YangMills.DualBook.GaugeFluctuation

noncomputable section
open scoped Classical
namespace GaugeMoment
open NonabelianWilson TimeReflection WilsonChannel OSAssembly MixedPlane VolumeUniform
open CylinderConsistency CylinderZMod CylinderFraction CylinderPushforward CylinderState
open CylinderFamily CylinderWeight CylinderFlow CylinderSemigroup PlaquetteFlow PlaquetteAction
open PlaquetteStabilizer ConnectivityCut GaugeQuotient GaugeMeasure GaugeProb GaugeLaplace
open GaugeGibbs GaugeFree GaugeUniform GaugeWhole GaugeConditional GaugeKernel GaugeFluctuation

/-! ### 0. Hoisted engines: zero book and constant book -/

/-- THE KERNEL'S ZERO ENGINE (private): `γ_q(0) = 0`. -/
private theorem r357_kernel_zero {M : ℕ} [NeZero M] (q : r346_classes M) :
    r354_conditional (fun _ => (0 : ℝ)) q = 0 := by
  simp only [r354_conditional, Finset.sum_const, nsmul_eq_mul, mul_zero]

/-- THE CONSTANT-BOOK PRICING (private): `γ_q(fun _ => c) = c`. -/
private theorem r357_conditional_const {M : ℕ} [NeZero M] (c : ℝ)
    (q : r346_classes M) :
    r354_conditional (fun _ => c) q = c := by
  have h1 := r355_conditional_linear c (fun _ => (1 : ℝ)) (fun _ => (0 : ℝ)) q
  rw [r354_conditional_mass q, r357_kernel_zero q] at h1
  have h2 := r355_conditional_congr (fun _ => c)
    (fun g => c * (fun _ => (1 : ℝ)) g + (fun _ => (0 : ℝ)) g) q
    (fun g _ => by ring)
  rw [h2, h1]
  ring

/-! ### 1. Fiber moment laws: second moment, sharper variance, modulus -/

/-- THE FIBER MOMENT BOUND (§1's first law): `(∀ g, (H g)^2 ≤ c) → γ_q(H^2) ≤ c`. -/
theorem r357_conditional_sq_bound {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (c : ℝ)
    (h : ∀ g, (H g) ^ 2 ≤ c) (q : r346_classes M) :
    r354_conditional (fun g => (H g) ^ 2) q ≤ c := by
  have h1 := r355_conditional_mono (fun g => (H g) ^ 2) (fun _ => c) h q
  rw [r357_conditional_const c q] at h1
  exact h1

/-- THE SHARPER VARIANCE BOUND (§1's second law): `Var_q(H) ≤ c - (γ_q H)^2`. -/
theorem r357_conditional_var_bound {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (c : ℝ)
    (h : ∀ g, (H g) ^ 2 ≤ c) (q : r346_classes M) :
    r354_conditional (fun g => (H g) ^ 2) q - (r354_conditional H q) ^ 2
      ≤ c - (r354_conditional H q) ^ 2 := by
  have h1 := r357_conditional_sq_bound H c h q
  linarith

/-- THE MODULUS BOUND (§1's third law): `(∀ g, |H g| ≤ c) → |γ_q(H)| ≤ c`. -/
theorem r357_conditional_abs_bound {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (c : ℝ)
    (h : ∀ g, |H g| ≤ c) (q : r346_classes M) :
    |r354_conditional H q| ≤ c := by
  have h1 := r355_conditional_abs H q
  have h2 := r355_conditional_mono (fun g => |H g|) (fun _ => c) h q
  rw [r357_conditional_const c q] at h2
  linarith

/-! ### 2. Class level: expectation bound -/

/-- THE CLASS-EXPECTATION BOUND (§2's law): `(∀ q, F q ≤ c) → E_t[F] ≤ c`. -/
theorem r357_gexp_bound {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ)
    (F : r346_classes M → ℝ) (c : ℝ) (hF : ∀ q, F q ≤ c) :
    r350_gexp φ A t F ≤ c := by
  simp only [r350_gexp]
  have hw : ∀ q : r346_classes M, 0 ≤ r350_gibbs φ A t q :=
    fun q => (r350_gibbs_pos φ A t q).le
  have hsum : ∑ q : r346_classes M, F q * r350_gibbs φ A t q
      ≤ ∑ q : r346_classes M, c * r350_gibbs φ A t q :=
    Finset.sum_le_sum fun q _ =>
      mul_le_mul_of_nonneg_right (hF q) (hw q)
  have hR : ∑ q : r346_classes M, c * r350_gibbs φ A t q = c := by
    rw [← Finset.mul_sum, r350_gibbs_sum φ A t, mul_one]
  linarith

/-! ### 3. Two-level capstones: moment tower and whole-group moment bound -/

/-- THE MOMENT TOWER (§3's first law):
`∑_g (H g)^2 * w_t(g) = E_t[q ↦ γ_q(H^2)]`. -/
theorem r357_whole_moment_tower {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ)
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) :
    ∑ g : (Fin 4 → ZMod M) → ZMod M, (H g) ^ 2 * r353_gibbs_whole φ A t g
      = r350_gexp φ A t (fun q => r354_conditional (fun g => (H g) ^ 2) q) := by
  exact r354_conditional_expectation φ A t (fun g => (H g) ^ 2)

/-- THE WHOLE-GROUP MOMENT BOUND (§3's capstone):
`(∀ g, (H g)^2 ≤ c) → ∑_g (H g)^2 * w_t(g) ≤ c`. -/
theorem r357_whole_moment_bound {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ)
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (c : ℝ)
    (h : ∀ g, (H g) ^ 2 ≤ c) :
    ∑ g : (Fin 4 → ZMod M) → ZMod M, (H g) ^ 2 * r353_gibbs_whole φ A t g ≤ c := by
  rw [r357_whole_moment_tower φ A t H]
  exact r357_gexp_bound φ A t
    (fun q => r354_conditional (fun g => (H g) ^ 2) q) c
    (fun q => r357_conditional_sq_bound H c h q)

end GaugeMoment
end
