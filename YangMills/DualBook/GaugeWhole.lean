/-
  R353 — THE WHOLE-GROUP MEASURE
  (THE TWENTY-SECOND INFINITE-VOLUME STONE).

  1. WHOLE-GROUP WEIGHT & UNIFORM SEAL (§1): `r353_gibbs_whole`,
     `r353_gibbs_whole_pos`, `r353_gibbs_whole_uniform`,
     `r353_gibbs_whole_zero`.
  2. TEMPERATURE-INDEPENDENCE & MASS (§2): `r353_gibbs_whole_temp_indep`,
     `r353_gibbs_whole_mass`.
  3. MARGINAL SEAL (§3): `r353_gibbs_whole_marginal`.

  Baseline: 29f17cc (R352 GaugeUniform green, 167/167, 0 warnings,
  7/7 notary clean). Target: 168/168.
-/

import YangMills.DualBook.GaugeUniform

noncomputable section
open scoped Classical
namespace GaugeWhole
open NonabelianWilson TimeReflection WilsonChannel OSAssembly MixedPlane VolumeUniform
open CylinderConsistency CylinderZMod CylinderFraction CylinderPushforward CylinderState
open CylinderFamily CylinderWeight CylinderFlow CylinderSemigroup PlaquetteFlow PlaquetteAction
open PlaquetteStabilizer ConnectivityCut GaugeQuotient GaugeMeasure GaugeProb GaugeLaplace
open GaugeGibbs GaugeFree GaugeUniform

/-! ### 0. Positivity books, cast rectangle, group closed form, and inv engines -/

/-- THE GROUP IS NONEMPTY (private). -/
private theorem r353_total_pos {M : ℕ} [NeZero M] :
    0 < Fintype.card ((Fin 4 → ZMod M) → ZMod M) :=
  Fintype.card_pos_iff.mpr ⟨0⟩

/-- THE GROUP COUNT IS POSITIVE IN ℝ (private). -/
private theorem r353_cardG_pos {M : ℕ} [NeZero M] :
    (0 : ℝ) < (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ) :=
  Nat.cast_pos.mpr (r353_total_pos (M := M))

/-- THE GAUGE-WIDTH IS POSITIVE (private): `0 < M` in ℝ. -/
private theorem r353_M_pos {M : ℕ} [NeZero M] :
    (0 : ℝ) < (M : ℝ) :=
  Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))

/-- THE CAST RECTANGLE (private): `card G = card Q * M` in ℝ. -/
private theorem r353_cardG_split {M : ℕ} [NeZero M] :
    (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ)
      = (Fintype.card (r346_classes M) : ℝ) * (M : ℝ) := by
  rw [← Nat.cast_mul, r346_quotient_card]

/-- THE GROUP PARTITION IS STRICTLY POSITIVE (private). -/
private theorem r353_boltzmann_pos {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ) :
    0 < r349_boltzmann φ A t := by
  rw [r350_zred_whole]
  exact mul_pos (r353_M_pos (M := M)) (r350_zred_pos φ A t)

/-- THE GROUP CLOSED FORM (§0's engine, private): `Z_G(t) = card G • e^{-t·E_A}`. -/
private theorem r353_boltzmann_closed {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ) :
    r349_boltzmann φ A t
      = (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ)
          * Real.exp (-(t * r343_faceEnergy φ A)) := by
  rw [r350_zred_whole, r351_zred_closed, r353_cardG_split]
  ring

/-- THE ZERO-TEMPERATURE EXPONENTIAL (private): `e^{-0} = 1`. -/
private theorem r353_exp_zero_one : Real.exp (-(0 : ℝ)) = (1 : ℝ) := by
  rw [neg_zero, Real.exp_zero]

/-- THE ZERO-TEMPERATURE WEIGHT (private): `e^{-0·H} = 1`. -/
private theorem r353_exp_zero_pot (e : ℝ) :
    Real.exp (-((0 : ℝ) * e)) = (1 : ℝ) := by
  rw [zero_mul]
  exact r353_exp_zero_one

/-- THE POINTWISE DIVISION CANCELLATION (private): `x / (c * x) = 1 / c`. -/
private theorem r353_div_cancel {c x : ℝ} (hc : c ≠ 0) (hx : x ≠ 0) :
    x / (c * x) = 1 / c := by
  rw [div_eq_div_iff (mul_ne_zero hc hx) hc]
  ring

/-- THE CROSS-CANCELLATION (private): `(c * x) * (1 / c) = x`. -/
private theorem r353_mul_div_cancel {c x : ℝ} (hc : c ≠ 0) :
    c * x * (1 / c) = x := by
  rw [one_div, mul_comm c x, mul_assoc, mul_inv_cancel₀ hc, mul_one]

/-! ### 1. The whole-group Gibbs weight and its uniform seal -/

/-- THE WHOLE-GROUP GIBBS WEIGHT (§1's instrument): `w_t(g) := e^{-t·E(A^g)} / Z_G(t)`. -/
def r353_gibbs_whole {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ)
    (g : (Fin 4 → ZMod M) → ZMod M) : ℝ :=
  Real.exp (-(t * r343_faceEnergy φ (r343_gauge A g))) / r349_boltzmann φ A t

/-- THE WEIGHT IS STRICTLY POSITIVE (§1's first seal): `0 < w_t(g)`. -/
theorem r353_gibbs_whole_pos {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ)
    (g : (Fin 4 → ZMod M) → ZMod M) :
    0 < r353_gibbs_whole φ A t g :=
  div_pos (Real.exp_pos _) (r353_boltzmann_pos φ A t)

/-- THE WHOLE-GROUP UNIFORM SEAL (§1's named card): `w_t(g) = 1 / card G`. -/
theorem r353_gibbs_whole_uniform {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ)
    (g : (Fin 4 → ZMod M) → ZMod M) :
    r353_gibbs_whole φ A t g
      = 1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ) := by
  simp only [r353_gibbs_whole]
  rw [r343_faceEnergy_gauge, r353_boltzmann_closed,
    r353_div_cancel (ne_of_gt (r353_cardG_pos (M := M)))
      (ne_of_gt (Real.exp_pos _))]

/-- THE ZERO-TEMPERATURE COLLAPSE (§1's second seal): `w_0(g) = 1 / card G`. -/
theorem r353_gibbs_whole_zero {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M)
    (g : (Fin 4 → ZMod M) → ZMod M) :
    r353_gibbs_whole φ A 0 g
      = 1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ) := by
  simp only [r353_gibbs_whole]
  rw [r353_exp_zero_pot _, r349_boltzmann_zero]

/-! ### 2. Temperature-independence and total mass -/

/-- THE TEMPERATURE-INDEPENDENCE OF THE MEASURE (§2's first seal): `w_t(g) = w_s(g)`. -/
theorem r353_gibbs_whole_temp_indep {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t s : ℝ)
    (g : (Fin 4 → ZMod M) → ZMod M) :
    r353_gibbs_whole φ A t g = r353_gibbs_whole φ A s g := by
  rw [r353_gibbs_whole_uniform, r353_gibbs_whole_uniform]

/-- THE MASS SEAL (§2's capstone): `∑_g w_t(g) = 1`. -/
theorem r353_gibbs_whole_mass {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ) :
    ∑ g : ((Fin 4 → ZMod M) → ZMod M), r353_gibbs_whole φ A t g = 1 := by
  have hsum : ∑ g : ((Fin 4 → ZMod M) → ZMod M), r353_gibbs_whole φ A t g
      = ∑ _g : ((Fin 4 → ZMod M) → ZMod M),
          1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ) :=
    Finset.sum_congr rfl fun g (_ : g ∈ Finset.univ) => by
      rw [r353_gibbs_whole_uniform]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, one_div,
    mul_inv_cancel₀ (ne_of_gt (r353_cardG_pos (M := M)))]

/-! ### 3. The marginal seal: fibration consistency law -/

/-- THE MARGINAL SEAL (§3's capstone): `∑_g F(π g) • w_t(g) = E_t[F]`. -/
theorem r353_gibbs_whole_marginal {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ)
    (F : r346_classes M → ℝ) :
    ∑ g : ((Fin 4 → ZMod M) → ZMod M),
      F (Quotient.mk (r346_setoid M) g) * r353_gibbs_whole φ A t g
      = r350_gexp φ A t F := by
  have hsum : ∑ g : ((Fin 4 → ZMod M) → ZMod M),
      F (Quotient.mk (r346_setoid M) g) * r353_gibbs_whole φ A t g
      = ∑ g : ((Fin 4 → ZMod M) → ZMod M),
          F (Quotient.mk (r346_setoid M) g)
            * (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ)) :=
    Finset.sum_congr rfl fun g (_ : g ∈ Finset.univ) => by
      rw [r353_gibbs_whole_uniform]
  rw [hsum, ← Finset.sum_mul, ← r348_ensembles F,
    r353_mul_div_cancel (ne_of_gt (r353_cardG_pos (M := M)))]
  exact ((r352_gexp_temp_indep φ A t 0 F).trans (r350_gexp_zero φ A F)).symm

end GaugeWhole
end
