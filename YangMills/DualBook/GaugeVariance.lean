/-
  R358 — THE VARIANCE TOWER
  (THE TWENTY-SEVENTH INFINITE-VOLUME STONE).

  1. CLASS EXPECTATION ALGEBRA (§1): `r358_gexp_congr`,
     `r358_gexp_linear`, `r358_gexp_const`, `r358_gexp_nonneg`,
     `r358_gexp_sub`.
  2. CLASS VARIANCE BOOK (§2): `r358_class_var_center`,
     `r358_class_var_nonneg`.
  3. TOWER & LAW OF TOTAL VARIANCE (§3): `r358_whole_first_tower`,
     `r358_total_variance`, `r358_whole_var_nonneg`.

  Baseline: 44770ac (R357 GaugeMoment green, 172/172, 0 warnings,
  6/6 notary clean). Target: 173/173.
-/

import YangMills.DualBook.GaugeMoment

noncomputable section
open scoped Classical
namespace GaugeVariance
open NonabelianWilson TimeReflection WilsonChannel OSAssembly MixedPlane VolumeUniform
open CylinderConsistency CylinderZMod CylinderFraction CylinderPushforward CylinderState
open CylinderFamily CylinderWeight CylinderFlow CylinderSemigroup PlaquetteFlow PlaquetteAction
open PlaquetteStabilizer ConnectivityCut GaugeQuotient GaugeMeasure GaugeProb GaugeLaplace
open GaugeGibbs GaugeFree GaugeUniform GaugeWhole GaugeConditional GaugeKernel GaugeFluctuation

/-! ### 1. Class expectation algebra: congruence, linearity,
the constant book, nonnegativity, the difference book -/

/-- THE CONGRUENCE LAW (§1's first law): `(∀ q, F q = G q) → E_t[F] = E_t[G]`. -/
theorem r358_gexp_congr {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ)
    (F G : r346_classes M → ℝ) (h : ∀ q, F q = G q) :
    r350_gexp φ A t F = r350_gexp φ A t G := by
  simp only [r350_gexp]
  exact Finset.sum_congr rfl (fun q _ => by rw [h q])

/-- THE LINEARITY (§1's second law): `E_t[a·F + G] = a·E_t[F] + E_t[G]`. -/
theorem r358_gexp_linear {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ) (a : ℝ)
    (F G : r346_classes M → ℝ) :
    r350_gexp φ A t (fun q => a * F q + G q)
      = a * r350_gexp φ A t F + r350_gexp φ A t G := by
  have hpt : ∀ q : r346_classes M,
      (a * F q + G q) * r350_gibbs φ A t q
        = a * (F q * r350_gibbs φ A t q) + G q * r350_gibbs φ A t q :=
    fun q => by ring
  simp only [r350_gexp]
  rw [Finset.sum_congr rfl (fun q _ => hpt q), Finset.sum_add_distrib,
    ← Finset.mul_sum]

/-- THE CONSTANT BOOK (§1's third law): `E_t[fun _ => c] = c`. -/
theorem r358_gexp_const {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ) (c : ℝ) :
    r350_gexp φ A t (fun _ => c) = c := by
  simp only [r350_gexp]
  rw [← Finset.mul_sum, r350_gibbs_sum φ A t, mul_one]

/-- THE NONNEGATIVITY (§1's fourth law): `(∀ q, 0 ≤ F q) → 0 ≤ E_t[F]`. -/
theorem r358_gexp_nonneg {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ)
    (F : r346_classes M → ℝ) (hF : ∀ q, 0 ≤ F q) :
    0 ≤ r350_gexp φ A t F := by
  simp only [r350_gexp]
  exact Finset.sum_nonneg
    (fun q _ => mul_nonneg (hF q) (r350_gibbs_pos φ A t q).le)

/-- THE DIFFERENCE BOOK (§1's fifth law): `E_t[F - G] = E_t[F] - E_t[G]`. -/
theorem r358_gexp_sub {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ)
    (F G : r346_classes M → ℝ) :
    r350_gexp φ A t (fun q => F q - G q)
      = r350_gexp φ A t F - r350_gexp φ A t G := by
  have hbr := r358_gexp_congr φ A t (fun q => F q - G q)
    (fun q => (1 : ℝ) * F q + -(G q)) (fun q => by ring)
  have hL := r358_gexp_linear φ A t (1 : ℝ) F (fun q => -(G q))
  have hL' : r350_gexp φ A t (fun q => (1 : ℝ) * F q + -(G q))
      = (1 : ℝ) * r350_gexp φ A t F
        + r350_gexp φ A t (fun q => -(G q)) := hL
  have hneg : r350_gexp φ A t (fun q => -(G q))
      = -(r350_gexp φ A t G) := by
    have hpt : ∀ q : r346_classes M,
        (-(G q)) * r350_gibbs φ A t q
          = (-1 : ℝ) * (G q * r350_gibbs φ A t q) := fun q => by ring
    simp only [r350_gexp]
    rw [Finset.sum_congr rfl (fun q _ => hpt q), ← Finset.mul_sum]
    ring
  rw [hbr, hL', hneg, one_mul]
  ring

/-! ### 2. Class variance book: centered identity and nonneg floor -/

/-- THE CENTERED IDENTITY (§2's first law):
`E_t[(F - E_t F)^2] = E_t[F^2] - (E_t F)^2`. -/
theorem r358_class_var_center {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ)
    (F : r346_classes M → ℝ) :
    r350_gexp φ A t (fun q => (F q - r350_gexp φ A t F) ^ 2)
      = r350_gexp φ A t (fun q => (F q) ^ 2)
        - (r350_gexp φ A t F) ^ 2 := by
  have hbr := r358_gexp_congr φ A t
    (fun q => (F q - r350_gexp φ A t F) ^ 2)
    (fun q => (1 : ℝ) * (F q) ^ 2
      + (-2 * r350_gexp φ A t F * F q
          + r350_gexp φ A t F * r350_gexp φ A t F))
    (fun q => by ring)
  have hL := r358_gexp_linear φ A t (1 : ℝ) (fun q => (F q) ^ 2)
    (fun q => -2 * r350_gexp φ A t F * F q
      + r350_gexp φ A t F * r350_gexp φ A t F)
  have hG := r358_gexp_linear φ A t (-2 * r350_gexp φ A t F) F
    (fun _ => r350_gexp φ A t F * r350_gexp φ A t F)
  rw [r358_gexp_const φ A t
    (r350_gexp φ A t F * r350_gexp φ A t F)] at hG
  have hG' : r350_gexp φ A t (fun q => -2 * r350_gexp φ A t F * F q
      + r350_gexp φ A t F * r350_gexp φ A t F)
      = -2 * r350_gexp φ A t F * r350_gexp φ A t F
        + r350_gexp φ A t F * r350_gexp φ A t F := hG
  have hL' : r350_gexp φ A t (fun q => (1 : ℝ) * (F q) ^ 2
      + (-2 * r350_gexp φ A t F * F q
          + r350_gexp φ A t F * r350_gexp φ A t F))
      = (1 : ℝ) * r350_gexp φ A t (fun q => (F q) ^ 2)
        + r350_gexp φ A t (fun q => -2 * r350_gexp φ A t F * F q
            + r350_gexp φ A t F * r350_gexp φ A t F) := hL
  rw [hbr, hL', hG', one_mul]
  ring

/-- THE NONNEG FLOOR (§2's second law): `0 ≤ E_t[F^2] - (E_t F)^2`. -/
theorem r358_class_var_nonneg {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ)
    (F : r346_classes M → ℝ) :
    0 ≤ r350_gexp φ A t (fun q => (F q) ^ 2)
      - (r350_gexp φ A t F) ^ 2 := by
  rw [← r358_class_var_center φ A t F]
  exact r358_gexp_nonneg φ A t
    (fun q => (F q - r350_gexp φ A t F) ^ 2)
    (fun q => sq_nonneg _)

/-! ### 3. Tower, law of total variance, and whole variance floor -/

/-- THE FIRST-MOMENT TOWER (§3's first law):
`∑_g H g * w_t(g) = E_t[q ↦ γ_q(H)]`. -/
theorem r358_whole_first_tower {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ)
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) :
    ∑ g : (Fin 4 → ZMod M) → ZMod M, H g * r353_gibbs_whole φ A t g
      = r350_gexp φ A t (fun q => r354_conditional H q) :=
  r354_conditional_expectation φ A t H

/-- THE LAW OF TOTAL VARIANCE (§3's capstone):
`E_whole[H^2] - E_whole[H]^2 = E_t[γ_·(H^2) - (γ_· H)^2] + (E_t[(γ_· H)^2] - (E_t(γ_· H))^2)`. -/
theorem r358_total_variance {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ)
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) :
    ∑ g : (Fin 4 → ZMod M) → ZMod M, (H g) ^ 2 * r353_gibbs_whole φ A t g
      - (∑ g : (Fin 4 → ZMod M) → ZMod M,
          H g * r353_gibbs_whole φ A t g) ^ 2
      = r350_gexp φ A t (fun q => r354_conditional (fun g => (H g) ^ 2) q
            - (r354_conditional H q) ^ 2)
        + (r350_gexp φ A t (fun q => (r354_conditional H q) ^ 2)
            - (r350_gexp φ A t (fun q => r354_conditional H q)) ^ 2) := by
  rw [r358_whole_first_tower φ A t (fun g => (H g) ^ 2), r358_whole_first_tower φ A t H]
  have hsub := r358_gexp_sub φ A t
    (fun q => r354_conditional (fun g => (H g) ^ 2) q)
    (fun q => (r354_conditional H q) ^ 2)
  have hsub' : r350_gexp φ A t
      (fun q => r354_conditional (fun g => (H g) ^ 2) q
        - (r354_conditional H q) ^ 2)
      = r350_gexp φ A t
          (fun q => r354_conditional (fun g => (H g) ^ 2) q)
        - r350_gexp φ A t (fun q => (r354_conditional H q) ^ 2) := hsub
  rw [hsub']
  linarith

/-- THE WHOLE VARIANCE FLOOR (§3's corollary): `0 ≤ Var_whole(H)`. -/
theorem r358_whole_var_nonneg {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ)
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) :
    0 ≤ ∑ g : (Fin 4 → ZMod M) → ZMod M,
        (H g) ^ 2 * r353_gibbs_whole φ A t g
      - (∑ g : (Fin 4 → ZMod M) → ZMod M,
          H g * r353_gibbs_whole φ A t g) ^ 2 := by
  have hv := r358_total_variance φ A t H
  have hsub := r358_gexp_sub φ A t
    (fun q => r354_conditional (fun g => (H g) ^ 2) q)
    (fun q => (r354_conditional H q) ^ 2)
  have hsub' : r350_gexp φ A t
      (fun q => r354_conditional (fun g => (H g) ^ 2) q
        - (r354_conditional H q) ^ 2)
      = r350_gexp φ A t
          (fun q => r354_conditional (fun g => (H g) ^ 2) q)
        - r350_gexp φ A t (fun q => (r354_conditional H q) ^ 2) := hsub
  rw [hsub'] at hv
  have h1 := r358_gexp_nonneg φ A t
    (fun q => r354_conditional (fun g => (H g) ^ 2) q
      - (r354_conditional H q) ^ 2)
    (fun q => r356_conditional_var_nonneg H q)
  rw [hsub'] at h1
  have h2 := r358_class_var_nonneg φ A t (fun q => r354_conditional H q)
  linarith

end GaugeVariance
end
