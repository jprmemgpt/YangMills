/-
  R359 — THE CHEBYSHEV BOOK
  (THE TWENTY-EIGHTH INFINITE-VOLUME STONE).

  1. TAIL BRIDGE & CLASS CHEBYSHEV (§0–§1): `r359_tail_sq`,
     `r359_class_tail_bound`, `r359_class_chebyshev`.
  2. WHOLE-LEVEL CENTERED & CHEBYSHEV (§2): `r359_wexp`,
     `r359_whole_centered`, `r359_whole_tail_bound`,
     `r359_whole_chebyshev`.
  3. CHEBYSHEV SPLIT (§3): `r359_chebyshev_split`.

  Baseline: 35d4b8f (R358 GaugeVariance green, 173/173, 0 warnings,
  10/10 notary clean). Target: 174/174.
-/

import YangMills.DualBook.GaugeVariance

noncomputable section
open scoped Classical
namespace GaugeChebyshev
open NonabelianWilson TimeReflection WilsonChannel OSAssembly MixedPlane VolumeUniform
open CylinderConsistency CylinderZMod CylinderFraction CylinderPushforward CylinderState
open CylinderFamily CylinderWeight CylinderFlow CylinderSemigroup PlaquetteFlow PlaquetteAction
open PlaquetteStabilizer ConnectivityCut GaugeQuotient GaugeMeasure GaugeProb GaugeLaplace
open GaugeGibbs GaugeFree GaugeUniform GaugeWhole GaugeConditional GaugeKernel GaugeFluctuation
open GaugeVariance

/-! ### 0. Pointwise tail bridge -/

/-- THE TAIL BRIDGE (§0): `0 ≤ ε → ε ≤ |x| → ε^2 ≤ x^2`. -/
theorem r359_tail_sq {x ε : ℝ} (hε : 0 ≤ ε) (h : ε ≤ |x|) :
    ε ^ 2 ≤ x ^ 2 := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx] at h
    nlinarith
  · rw [abs_of_nonpos hx] at h
    nlinarith

/-! ### 1. Class-level tail book -/

/-- THE CLASS TAIL BOUND (§1's first law):
`ε^2 * ∑_{q ∈ S} w_t(q) ≤ E_t[(F - E_t F)^2]`. -/
theorem r359_class_tail_bound {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ)
    (F : r346_classes M → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (S : Finset (r346_classes M))
    (hS : ∀ q ∈ S, ε ≤ |F q - r350_gexp φ A t F|) :
    ε ^ 2 * ∑ q ∈ S, r350_gibbs φ A t q
      ≤ r350_gexp φ A t (fun q => (F q - r350_gexp φ A t F) ^ 2) := by
  have key : ∀ q ∈ S, ε ^ 2 * r350_gibbs φ A t q
      ≤ (F q - r350_gexp φ A t F) ^ 2 * r350_gibbs φ A t q :=
    fun q hq => mul_le_mul_of_nonneg_right (r359_tail_sq hε (hS q hq))
      (r350_gibbs_pos φ A t q).le
  have h1 : ε ^ 2 * ∑ q ∈ S, r350_gibbs φ A t q
      ≤ ∑ q ∈ S, (F q - r350_gexp φ A t F) ^ 2
          * r350_gibbs φ A t q := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum key
  have hcompl := Finset.sum_add_sum_compl S
    (fun q => (F q - r350_gexp φ A t F) ^ 2 * r350_gibbs φ A t q)
  have hnn : 0 ≤ ∑ q ∈ Sᶜ, (F q - r350_gexp φ A t F) ^ 2
      * r350_gibbs φ A t q :=
    Finset.sum_nonneg fun q _ =>
      mul_nonneg (sq_nonneg _) (r350_gibbs_pos φ A t q).le
  have h2 : ∑ q ∈ S, (F q - r350_gexp φ A t F) ^ 2
        * r350_gibbs φ A t q
      ≤ ∑ q : r346_classes M, (F q - r350_gexp φ A t F) ^ 2
          * r350_gibbs φ A t q := by
    linarith [hcompl, hnn]
  calc ε ^ 2 * ∑ q ∈ S, r350_gibbs φ A t q
      ≤ ∑ q ∈ S, (F q - r350_gexp φ A t F) ^ 2
          * r350_gibbs φ A t q := h1
    _ ≤ ∑ q : r346_classes M, (F q - r350_gexp φ A t F) ^ 2
          * r350_gibbs φ A t q := h2
    _ = r350_gexp φ A t (fun q => (F q - r350_gexp φ A t F) ^ 2) := rfl

/-- THE CLASS CHEBYSHEV (§1's capstone):
`ε^2 * ∑_{q ∈ S} w_t(q) ≤ E_t[F^2] - (E_t F)^2`. -/
theorem r359_class_chebyshev {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ)
    (F : r346_classes M → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (S : Finset (r346_classes M))
    (hS : ∀ q ∈ S, ε ≤ |F q - r350_gexp φ A t F|) :
    ε ^ 2 * ∑ q ∈ S, r350_gibbs φ A t q
      ≤ r350_gexp φ A t (fun q => (F q) ^ 2)
        - (r350_gexp φ A t F) ^ 2 := by
  have h := r359_class_tail_bound φ A t F ε hε S hS
  rw [← r358_class_var_center φ A t F]
  exact h

/-! ### 2. Whole-level book: centered identity and tail bound -/

/-- THE WHOLE EXPECTATION (§2's carrier): Gibbs-weighted whole-group mean. -/
def r359_wexp {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ)
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) : ℝ :=
  ∑ g : (Fin 4 → ZMod M) → ZMod M, H g * r353_gibbs_whole φ A t g

/-- THE WHOLE-LEVEL CENTERED IDENTITY (§2's first law):
`∑_g (H g - r359_wexp φ A t H)^2 * w_t(g) = r359_wexp φ A t (H^2) - (r359_wexp φ A t H)^2`. -/
theorem r359_whole_centered {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ)
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) :
    ∑ g : (Fin 4 → ZMod M) → ZMod M,
        (H g - r359_wexp φ A t H) ^ 2 * r353_gibbs_whole φ A t g
      = r359_wexp φ A t (fun g => (H g) ^ 2)
        - (r359_wexp φ A t H) ^ 2 := by
  have hpt : ∀ g : (Fin 4 → ZMod M) → ZMod M,
      (H g - r359_wexp φ A t H) ^ 2 * r353_gibbs_whole φ A t g
        = (H g) ^ 2 * r353_gibbs_whole φ A t g
          + (-2 * r359_wexp φ A t H * (H g * r353_gibbs_whole φ A t g)
            + r359_wexp φ A t H
                * (r359_wexp φ A t H * r353_gibbs_whole φ A t g)) :=
    fun g => by ring
  have hsum : ∑ g : (Fin 4 → ZMod M) → ZMod M,
      (H g - r359_wexp φ A t H) ^ 2 * r353_gibbs_whole φ A t g
      = ∑ g : (Fin 4 → ZMod M) → ZMod M, (H g) ^ 2
            * r353_gibbs_whole φ A t g
        + (-2 * r359_wexp φ A t H
              * ∑ g : (Fin 4 → ZMod M) → ZMod M,
                  H g * r353_gibbs_whole φ A t g
          + r359_wexp φ A t H
              * (r359_wexp φ A t H
                  * ∑ g : (Fin 4 → ZMod M) → ZMod M,
                      r353_gibbs_whole φ A t g)) := by
    rw [Finset.sum_congr rfl (fun g _ => hpt g), Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum]
  have hW2 : ∑ g : (Fin 4 → ZMod M) → ZMod M, (H g) ^ 2
        * r353_gibbs_whole φ A t g
      = r359_wexp φ A t (fun g => (H g) ^ 2) := rfl
  have hmean : ∑ g : (Fin 4 → ZMod M) → ZMod M,
      H g * r353_gibbs_whole φ A t g
      = r359_wexp φ A t H := rfl
  have hmass : ∑ g : (Fin 4 → ZMod M) → ZMod M,
      r353_gibbs_whole φ A t g = 1 := r353_gibbs_whole_mass φ A t
  rw [hsum, hW2, hmean, hmass]
  ring

/-- THE WHOLE TAIL BOUND (§2's second law):
`ε^2 * ∑_{g ∈ S} w_t(g) ≤ ∑_g (H g - r359_wexp φ A t H)^2 * w_t(g)`. -/
theorem r359_whole_tail_bound {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ)
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (S : Finset ((Fin 4 → ZMod M) → ZMod M))
    (hS : ∀ g ∈ S, ε ≤ |H g - r359_wexp φ A t H|) :
    ε ^ 2 * ∑ g ∈ S, r353_gibbs_whole φ A t g
      ≤ ∑ g : (Fin 4 → ZMod M) → ZMod M,
          (H g - r359_wexp φ A t H) ^ 2 * r353_gibbs_whole φ A t g := by
  have key : ∀ g ∈ S, ε ^ 2 * r353_gibbs_whole φ A t g
      ≤ (H g - r359_wexp φ A t H) ^ 2 * r353_gibbs_whole φ A t g :=
    fun g hg => mul_le_mul_of_nonneg_right (r359_tail_sq hε (hS g hg))
      (r353_gibbs_whole_pos φ A t g).le
  have h1 : ε ^ 2 * ∑ g ∈ S, r353_gibbs_whole φ A t g
      ≤ ∑ g ∈ S, (H g - r359_wexp φ A t H) ^ 2
          * r353_gibbs_whole φ A t g := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum key
  have hcompl := Finset.sum_add_sum_compl S
    (fun g => (H g - r359_wexp φ A t H) ^ 2 * r353_gibbs_whole φ A t g)
  have hnn : 0 ≤ ∑ g ∈ Sᶜ, (H g - r359_wexp φ A t H) ^ 2
      * r353_gibbs_whole φ A t g :=
    Finset.sum_nonneg fun g _ =>
      mul_nonneg (sq_nonneg _) (r353_gibbs_whole_pos φ A t g).le
  have h2 : ∑ g ∈ S, (H g - r359_wexp φ A t H) ^ 2
        * r353_gibbs_whole φ A t g
      ≤ ∑ g : (Fin 4 → ZMod M) → ZMod M,
          (H g - r359_wexp φ A t H) ^ 2 * r353_gibbs_whole φ A t g := by
    linarith [hcompl, hnn]
  calc ε ^ 2 * ∑ g ∈ S, r353_gibbs_whole φ A t g
      ≤ ∑ g ∈ S, (H g - r359_wexp φ A t H) ^ 2
          * r353_gibbs_whole φ A t g := h1
    _ ≤ ∑ g : (Fin 4 → ZMod M) → ZMod M,
          (H g - r359_wexp φ A t H) ^ 2 * r353_gibbs_whole φ A t g := h2

/-- THE WHOLE CHEBYSHEV (§2's capstone):
`ε^2 * ∑_{g ∈ S} w_t(g) ≤ r359_wexp φ A t (H^2) - (r359_wexp φ A t H)^2`. -/
theorem r359_whole_chebyshev {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ)
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (S : Finset ((Fin 4 → ZMod M) → ZMod M))
    (hS : ∀ g ∈ S, ε ≤ |H g - r359_wexp φ A t H|) :
    ε ^ 2 * ∑ g ∈ S, r353_gibbs_whole φ A t g
      ≤ r359_wexp φ A t (fun g => (H g) ^ 2)
        - (r359_wexp φ A t H) ^ 2 := by
  have h := r359_whole_tail_bound φ A t H ε hε S hS
  rw [← r359_whole_centered φ A t H]
  exact h

/-! ### 3. Consumption: tail budget through the law of total variance -/

/-- THE CHEBYSHEV SPLIT (§3's capstone):
`ε^2 * ∑_{g ∈ S} w_t(g) ≤ E_t[γ_·(H^2) - (γ_· H)^2] + (E_t[(γ_· H)^2] - (E_t(γ_· H))^2)`. -/
theorem r359_chebyshev_split {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ)
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (S : Finset ((Fin 4 → ZMod M) → ZMod M))
    (hS : ∀ g ∈ S, ε ≤ |H g - r359_wexp φ A t H|) :
    ε ^ 2 * ∑ g ∈ S, r353_gibbs_whole φ A t g
      ≤ r350_gexp φ A t (fun q => r354_conditional (fun g => (H g) ^ 2) q
            - (r354_conditional H q) ^ 2)
        + (r350_gexp φ A t (fun q => (r354_conditional H q) ^ 2)
            - (r350_gexp φ A t (fun q => r354_conditional H q)) ^ 2) := by
  have h := r359_whole_chebyshev φ A t H ε hε S hS
  rw [← r358_total_variance φ A t H]
  exact h

end GaugeChebyshev
end
