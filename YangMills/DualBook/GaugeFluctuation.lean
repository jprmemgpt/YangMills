/-
  R356 — THE CONDITIONAL FLUCTUATION BOOK
  (THE TWENTY-FIFTH INFINITE-VOLUME STONE).

  1. CONDITIONAL CAUCHY-SCHWARZ & VARIANCE (§1): `r356_conditional_cs`,
     `r356_conditional_var_nonneg`.
  2. CENTERING IDENTITIES (§2): `r356_conditional_var_center`,
     `r356_conditional_cov_center`.
  3. FLUCTUATION BOOK (§3): `r356_conditional_cov_cs`.
  4. CLASS-FACTOR FLUCTUATION SEAL (§4): `r356_conditional_var_factor`.

  Baseline: cae7ff4 (R355 GaugeKernel green, 170/170, 0 warnings,
  7/7 notary clean). Target: 171/171.
-/

import YangMills.DualBook.GaugeKernel

noncomputable section
open scoped Classical
namespace GaugeFluctuation
open NonabelianWilson TimeReflection WilsonChannel OSAssembly MixedPlane VolumeUniform
open CylinderConsistency CylinderZMod CylinderFraction CylinderPushforward CylinderState
open CylinderFamily CylinderWeight CylinderFlow CylinderSemigroup PlaquetteFlow PlaquetteAction
open PlaquetteStabilizer ConnectivityCut GaugeQuotient GaugeMeasure GaugeProb GaugeLaplace
open GaugeGibbs GaugeFree GaugeUniform GaugeWhole GaugeConditional GaugeKernel

/-! ### 0. Hoisted engines: zero book, constant book, and fiber Cauchy-Schwarz -/

/-- THE KERNEL'S ZERO ENGINE (private): `γ_q(0) = 0`. -/
private theorem r356_kernel_zero {M : ℕ} [NeZero M] (q : r346_classes M) :
    r354_conditional (fun _ => (0 : ℝ)) q = 0 := by
  simp only [r354_conditional, Finset.sum_const, nsmul_eq_mul, mul_zero]

/-- THE CONSTANT-BOOK PRICING (private): `γ_q(fun _ => c) = c`. -/
private theorem r356_conditional_const {M : ℕ} [NeZero M] (c : ℝ)
    (q : r346_classes M) :
    r354_conditional (fun _ => c) q = c := by
  have h1 := r355_conditional_linear c (fun _ => (1 : ℝ)) (fun _ => (0 : ℝ)) q
  rw [r354_conditional_mass q, r356_kernel_zero q] at h1
  have h2 := r355_conditional_congr (fun _ => c)
    (fun g => c * (fun _ => (1 : ℝ)) g + (fun _ => (0 : ℝ)) g) q
    (fun g _ => by ring)
  rw [h2, h1]
  ring

/-- THE FIBER CAUCHY-SCHWARZ (private, THE ENGINE):
`(∑_{g ∈ fiber q} F g * G g)^2 ≤ (∑_{g ∈ fiber q} (F g)^2) * (∑_{g ∈ fiber q} (G g)^2)`. -/
private theorem r356_fiber_cs {M : ℕ} [NeZero M]
    (F G : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (q : r346_classes M) :
    (∑ g ∈ r354_fiber q, F g * G g) ^ 2
      ≤ (∑ g ∈ r354_fiber q, (F g) ^ 2) * (∑ g ∈ r354_fiber q, (G g) ^ 2) := by
  have ham : ∀ h ∈ r354_fiber q, ∀ g ∈ r354_fiber q,
      2 * (F g * G g) * (F h * G h)
        ≤ (F g) ^ 2 * (G h) ^ 2 + (F h) ^ 2 * (G g) ^ 2 := by
    intro h _ g _
    have h2 : (F g * G h - F h * G g) ^ 2
        = (F g) ^ 2 * (G h) ^ 2 - 2 * (F g * G g) * (F h * G h)
            + (F h) ^ 2 * (G g) ^ 2 := by ring
    have h3 := sq_nonneg (F g * G h - F h * G g)
    rw [h2] at h3
    linarith
  have hsum : ∑ h ∈ r354_fiber q, ∑ g ∈ r354_fiber q,
        2 * (F g * G g) * (F h * G h)
      ≤ ∑ h ∈ r354_fiber q, ∑ g ∈ r354_fiber q,
        ((F g) ^ 2 * (G h) ^ 2 + (F h) ^ 2 * (G g) ^ 2) :=
    Finset.sum_le_sum fun h hh => Finset.sum_le_sum fun g hg => ham h hh g hg
  have hL : ∑ h ∈ r354_fiber q, ∑ g ∈ r354_fiber q,
        2 * (F g * G g) * (F h * G h)
      = 2 * (∑ g ∈ r354_fiber q, F g * G g) * (∑ h ∈ r354_fiber q, F h * G h) := by
    have hIn : ∀ h ∈ r354_fiber q,
        ∑ g ∈ r354_fiber q, 2 * (F g * G g) * (F h * G h)
          = ∑ g ∈ r354_fiber q, (2 * (F h * G h)) * (F g * G g) :=
      fun h _ => Finset.sum_congr rfl fun g _ => by ring
    rw [Finset.sum_congr rfl hIn]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
  have h1 : ∑ h ∈ r354_fiber q, ∑ g ∈ r354_fiber q,
        (F g) ^ 2 * (G h) ^ 2
      = (∑ g ∈ r354_fiber q, (F g) ^ 2) * (∑ g ∈ r354_fiber q, (G g) ^ 2) := by
    simp_rw [← Finset.sum_mul]
    rw [← Finset.mul_sum]
  have h2 : ∑ h ∈ r354_fiber q, ∑ g ∈ r354_fiber q,
        (F h) ^ 2 * (G g) ^ 2
      = (∑ g ∈ r354_fiber q, (F g) ^ 2) * (∑ g ∈ r354_fiber q, (G g) ^ 2) := by
    simp_rw [← Finset.mul_sum, Finset.sum_mul]
  rw [hL] at hsum
  simp_rw [Finset.sum_add_distrib] at hsum
  rw [h1, h2] at hsum
  have hC : 2 * (∑ g ∈ r354_fiber q, F g * G g) * (∑ h ∈ r354_fiber q, F h * G h)
      = 2 * (∑ g ∈ r354_fiber q, F g * G g) ^ 2 := by ring
  rw [hC] at hsum
  linarith

/-! ### 1. Operator laws: conditional Cauchy-Schwarz and variance book -/

/-- THE FIBER CONDITIONAL CAUCHY-SCHWARZ (§1's first law):
`(γ_q(H * K))^2 ≤ γ_q(H^2) * γ_q(K^2)`. -/
theorem r356_conditional_cs {M : ℕ} [NeZero M]
    (H K : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (q : r346_classes M) :
    (r354_conditional (fun g => H g * K g) q) ^ 2
      ≤ r354_conditional (fun g => (H g) ^ 2) q
        * r354_conditional (fun g => (K g) ^ 2) q := by
  simp only [r354_conditional]
  rw [mul_pow]
  have hE := r356_fiber_cs H K q
  have hp : (0 : ℝ) ≤ (1 / (M : ℝ)) ^ 2 := sq_nonneg _
  have key := mul_le_mul_of_nonneg_left hE hp
  have hR : ((1 / (M : ℝ)) ^ 2) * ((∑ g ∈ r354_fiber q, (H g) ^ 2)
        * (∑ g ∈ r354_fiber q, (K g) ^ 2))
      = ((1 / (M : ℝ)) * ∑ g ∈ r354_fiber q, (H g) ^ 2)
        * ((1 / (M : ℝ)) * ∑ g ∈ r354_fiber q, (K g) ^ 2) := by ring
  rw [← hR]
  exact key

/-- THE VARIANCE BOOK (§1's second law): `0 ≤ γ_q(H^2) - (γ_q H)^2`. -/
theorem r356_conditional_var_nonneg {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (q : r346_classes M) :
    0 ≤ r354_conditional (fun g => (H g) ^ 2) q - (r354_conditional H q) ^ 2 := by
  have h1 := r356_conditional_cs H (fun _ => (1 : ℝ)) q
  have h1' : (r354_conditional (fun g => H g * (1 : ℝ)) q) ^ 2
      ≤ r354_conditional (fun g => (H g) ^ 2) q
        * r354_conditional (fun g => ((1 : ℝ)) ^ 2) q := h1
  have hb1 : r354_conditional (fun g => H g * (1 : ℝ)) q
      = r354_conditional H q :=
    r355_conditional_congr (fun g => H g * (1 : ℝ)) H q
      (fun g _ => mul_one (H g))
  have hb2 : r354_conditional (fun g => ((1 : ℝ)) ^ 2) q = 1 := by
    rw [r355_conditional_congr (fun g => ((1 : ℝ)) ^ 2) (fun _ => (1 : ℝ)) q
      (fun g _ => by ring), r354_conditional_mass q]
  rw [hb1, hb2, mul_one] at h1'
  exact sub_nonneg.mpr h1'

/-! ### 2. Centering identities: variance and covariance -/

/-- THE CENTERED VARIANCE (§2's first law):
`γ_q((H - γ_q H)^2) = γ_q(H^2) - (γ_q H)^2`. -/
theorem r356_conditional_var_center {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (q : r346_classes M) :
    r354_conditional (fun g => (H g - r354_conditional H q) ^ 2) q
      = r354_conditional (fun g => (H g) ^ 2) q
        - (r354_conditional H q) ^ 2 := by
  have hbr := r355_conditional_congr
    (fun g => (H g - r354_conditional H q) ^ 2)
    (fun g => (1 : ℝ) * (H g) ^ 2
      + (-2 * r354_conditional H q * H g
          + (r354_conditional H q) * r354_conditional H q)) q
    (fun g _ => by ring)
  have hL := r355_conditional_linear (1 : ℝ)
    (fun g => (H g) ^ 2)
    (fun g => -2 * r354_conditional H q * H g
      + (r354_conditional H q) * r354_conditional H q) q
  have hG := r355_conditional_linear (-2 * r354_conditional H q) H
    (fun g => (r354_conditional H q) * r354_conditional H q) q
  rw [r356_conditional_const
    ((r354_conditional H q) * (r354_conditional H q)) q] at hG
  have hG' : r354_conditional
      (fun g => -2 * r354_conditional H q * H g
        + (r354_conditional H q) * r354_conditional H q) q
      = -2 * r354_conditional H q * r354_conditional H q
        + r354_conditional H q * r354_conditional H q := hG
  rw [hbr, hL, hG', one_mul]
  ring

/-- THE CENTERED COVARIANCE (§2's second law):
`γ_q((H - γ_q H)*(K - γ_q K)) = γ_q(H*K) - γ_q(H)*γ_q(K)`. -/
theorem r356_conditional_cov_center {M : ℕ} [NeZero M]
    (H K : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (q : r346_classes M) :
    r354_conditional
        (fun g => (H g - r354_conditional H q) * (K g - r354_conditional K q)) q
      = r354_conditional (fun g => H g * K g) q
        - r354_conditional H q * r354_conditional K q := by
  have hbr := r355_conditional_congr
    (fun g => (H g - r354_conditional H q) * (K g - r354_conditional K q))
    (fun g => (1 : ℝ) * (H g * K g)
      + (- (r354_conditional K q) * H g
          + (- (r354_conditional H q) * K g
              + (r354_conditional H q) * r354_conditional K q))) q
    (fun g _ => by ring)
  have hL1 := r355_conditional_linear (1 : ℝ)
    (fun g => H g * K g)
    (fun g => - (r354_conditional K q) * H g
      + (- (r354_conditional H q) * K g
          + (r354_conditional H q) * r354_conditional K q)) q
  have hL2 := r355_conditional_linear (- (r354_conditional K q)) H
    (fun g => - (r354_conditional H q) * K g
      + (r354_conditional H q) * r354_conditional K q) q
  have hL3 := r355_conditional_linear (- (r354_conditional H q)) K
    (fun g => (r354_conditional H q) * r354_conditional K q) q
  rw [r356_conditional_const
    ((r354_conditional H q) * (r354_conditional K q)) q] at hL3
  have hL3' : r354_conditional
      (fun g => - (r354_conditional H q) * K g
        + (r354_conditional H q) * r354_conditional K q) q
      = - (r354_conditional H q) * r354_conditional K q
        + (r354_conditional H q) * r354_conditional K q := hL3
  rw [hbr, hL1, hL2, hL3', one_mul]
  ring

/-! ### 3. The fluctuation book: tightness window bound -/

/-- THE FLUCTUATION BOOK (§3's capstone):
`(γ_q(H*K) - γ_q(H)*γ_q(K))^2 ≤ Var_q(H) * Var_q(K)`. -/
theorem r356_conditional_cov_cs {M : ℕ} [NeZero M]
    (H K : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (q : r346_classes M) :
    (r354_conditional (fun g => H g * K g) q
       - r354_conditional H q * r354_conditional K q) ^ 2
      ≤ (r354_conditional (fun g => (H g) ^ 2) q - (r354_conditional H q) ^ 2)
        * (r354_conditional (fun g => (K g) ^ 2) q - (r354_conditional K q) ^ 2) := by
  have h1 := r356_conditional_cs
    (fun g => H g - r354_conditional H q)
    (fun g => K g - r354_conditional K q) q
  have h1' : (r354_conditional
        (fun g => (H g - r354_conditional H q) * (K g - r354_conditional K q)) q) ^ 2
      ≤ (r354_conditional
          (fun g => (H g - r354_conditional H q) ^ 2) q)
        * (r354_conditional
          (fun g => (K g - r354_conditional K q) ^ 2) q) := h1
  rw [r356_conditional_var_center H q, r356_conditional_var_center K q,
    r356_conditional_cov_center H K q] at h1'
  exact h1'

/-! ### 4. Class-factor fluctuation seal -/

/-- THE CLASS-FACTOR FLUCTUATION SEAL (§4): class books have zero fiber variance. -/
theorem r356_conditional_var_factor {M : ℕ} [NeZero M]
    (K : r346_classes M → ℝ) (q : r346_classes M) :
    r354_conditional (fun g => (K (Quotient.mk (r346_setoid M) g)) ^ 2) q
        - (r354_conditional (fun g => K (Quotient.mk (r346_setoid M) g)) q) ^ 2
      = 0 := by
  have h1 := r354_conditional_class (fun q' => (K q') ^ 2) q
  have h1' : r354_conditional
      (fun g => (K (Quotient.mk (r346_setoid M) g)) ^ 2) q
      = (K q) ^ 2 := h1
  have h2 := r354_conditional_class K q
  rw [h1', h2]
  ring

end GaugeFluctuation
end
