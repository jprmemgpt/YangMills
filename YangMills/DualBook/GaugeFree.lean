/-
  R351 — THE FREE ENERGY
  (THE TWENTIETH INFINITE-VOLUME STONE).

  1. CLOSED FORM (§1): `r351_zred_closed`.
  2. FREE ENERGY (§2): `r351_fe`, `r351_fe_zero`, `r351_fe_closed`.
  3. MEAN-ENERGY SEAL (§3): `r351_gexp_energy`.
  4. SLOPE & FIBER SEALS (§4): `r351_fe_slope`, `r351_fe_whole`.

  Baseline: 5752e71 (R350 GaugeGibbs green, 165/165, 0 warnings,
  13/13 notary clean). Target: 166/166.
-/

import YangMills.DualBook.GaugeGibbs

noncomputable section
open scoped Classical
namespace GaugeFree
open NonabelianWilson TimeReflection WilsonChannel OSAssembly MixedPlane VolumeUniform
open CylinderConsistency CylinderZMod CylinderFraction CylinderPushforward CylinderState
open CylinderFamily CylinderWeight CylinderFlow CylinderSemigroup PlaquetteFlow PlaquetteAction
open PlaquetteStabilizer ConnectivityCut GaugeQuotient GaugeMeasure GaugeProb GaugeLaplace
open GaugeGibbs

/-! ### 0. The single price, positivity books, and log family -/

/-- THE SINGLE PRICE (private): every class's state prices `A`'s own action. -/
private theorem r351_single_price {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (q : r346_classes M) :
    r343_faceEnergy φ (r346_state A q) = r343_faceEnergy φ A := by
  obtain ⟨g, hg⟩ := Quotient.exists_rep q
  rw [← hg]
  have h1 : r346_state A (Quotient.mk (r346_setoid M) g)
      = r343_gauge A g := rfl
  rw [h1]
  exact r343_faceEnergy_gauge φ A g

/-- THE TOTAL IS POSITIVE (private). -/
private theorem r351_total_pos {M : ℕ} [NeZero M] :
    0 < Fintype.card ((Fin 4 → ZMod M) → ZMod M) :=
  Fintype.card_pos_iff.mpr ⟨0⟩

/-- THE CLASS COUNT IS POSITIVE (private, ℕ-level). -/
private theorem r351_cardQ_nat {M : ℕ} [NeZero M] :
    0 < Fintype.card (r346_classes M) := by
  have hQ : Fintype.card (r346_classes M) ≠ 0 := by
    intro hq
    have hG := r351_total_pos (M := M)
    rw [← r346_quotient_card, hq, Nat.zero_mul] at hG
    exact Nat.lt_irrefl 0 hG
  exact Nat.pos_of_ne_zero hQ

/-- THE CLASS COUNT IS POSITIVE IN ℝ (private). -/
private theorem r351_cardQ_pos {M : ℕ} [NeZero M] :
    (0 : ℝ) < (Fintype.card (r346_classes M) : ℝ) :=
  Nat.cast_pos.mpr (r351_cardQ_nat (M := M))

/-- THE GAUGE-WIDTH IS POSITIVE (private): `0 < M` in ℝ. -/
private theorem r351_M_pos {M : ℕ} [NeZero M] :
    (0 : ℝ) < (M : ℝ) :=
  Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))

/-- THE LOG OF A PRODUCT (private). -/
private theorem r351_log_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log (x * y) = Real.log x + Real.log y :=
  Real.log_mul (ne_of_gt hx) (ne_of_gt hy)

/-- THE LOG OF AN EXPONENTIAL (private). -/
private theorem r351_log_exp (x : ℝ) :
    Real.log (Real.exp x) = x :=
  Real.log_exp x

/-! ### 1. The closed form: the degeneracy made thermodynamic law -/

/-- THE CLOSED FORM (§1's named card): `Z_red(t) = card Q • e^{-t·E_A}`. -/
theorem r351_zred_closed {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ) :
    r350_zred φ A t
      = (Fintype.card (r346_classes M) : ℝ)
          * Real.exp (-(t * r343_faceEnergy φ A)) := by
  have hpw : ∀ q : r346_classes M,
      Real.exp (-(t * r343_faceEnergy φ (r346_state A q)))
        = Real.exp (-(t * r343_faceEnergy φ A)) :=
    fun q => by rw [r351_single_price φ A q]
  simp only [r350_zred]
  rw [Finset.sum_congr rfl fun q (_ : q ∈ Finset.univ) => hpw q,
    Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

/-! ### 2. The free energy: the log spent once, the law affine -/

/-- THE FREE ENERGY (§2's instrument): `F(t) := -log Z_red(t)`. -/
def r351_fe {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ) : ℝ :=
  -Real.log (r350_zred φ A t)

/-- THE ZERO-TEMPERATURE LAW (§2's first seal): `F(0) = -log(card Q)`. -/
theorem r351_fe_zero {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) :
    r351_fe φ A 0 = -Real.log ((Fintype.card (r346_classes M) : ℝ)) := by
  simp only [r351_fe]
  rw [r350_zred_zero]

/-- THE AFFINE LAW (§2's named card): `F(t) = -log(card Q) + t • E_A`. -/
theorem r351_fe_closed {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ) :
    r351_fe φ A t
      = -Real.log ((Fintype.card (r346_classes M) : ℝ))
          + t * r343_faceEnergy φ A := by
  simp only [r351_fe]
  rw [r351_zred_closed,
    r351_log_mul (r351_cardQ_pos (M := M)) (Real.exp_pos _),
    r351_log_exp]
  ring

/-! ### 3. The mean-energy seal: temperature independence -/

/-- THE MEAN-ENERGY SEAL (§3's named card): `E_t[H] = E_A` at every temperature. -/
theorem r351_gexp_energy {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ) :
    r350_gexp φ A t (fun q => r343_faceEnergy φ (r346_state A q))
      = r343_faceEnergy φ A := by
  have hE := r350_gexp_tilt φ A t
    (fun q => r343_faceEnergy φ (r346_state A q))
  have hpw : ∀ q : r346_classes M,
      Real.exp (-(t * r343_faceEnergy φ (r346_state A q)))
        * r343_faceEnergy φ (r346_state A q)
      = Real.exp (-(t * r343_faceEnergy φ (r346_state A q)))
          * r343_faceEnergy φ A :=
    fun q => by rw [r351_single_price φ A q]
  have hsum : ∑ q : r346_classes M,
      Real.exp (-(t * r343_faceEnergy φ (r346_state A q)))
        * r343_faceEnergy φ (r346_state A q)
      = ∑ q : r346_classes M,
          Real.exp (-(t * r343_faceEnergy φ (r346_state A q)))
            * r343_faceEnergy φ A :=
    Finset.sum_congr rfl fun q (_ : q ∈ Finset.univ) => hpw q
  have hreg : ∑ q : r346_classes M,
      Real.exp (-(t * r343_faceEnergy φ (r346_state A q)))
        * r343_faceEnergy φ A
      = r350_zred φ A t * r343_faceEnergy φ A := by
    simp only [r350_zred]
    rw [← Finset.sum_mul]
  have h := (hE.trans hsum).trans hreg
  exact mul_left_cancel₀ (ne_of_gt (r350_zred_pos φ A t)) h

/-! ### 4. The seals: slope seal and fiber seal -/

/-- THE SLOPE SEAL (§4's capstone): `F(t) - F(0) = t • E_t[H]`. -/
theorem r351_fe_slope {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ) :
    r351_fe φ A t - r351_fe φ A 0
      = t * r350_gexp φ A t
          (fun q => r343_faceEnergy φ (r346_state A q)) := by
  rw [r351_fe_closed, r351_fe_zero, r351_gexp_energy]
  ring

/-- THE FIBER SEAL (§4's second seal): `-log Z(t) = F_red(t) - log M`. -/
theorem r351_fe_whole {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ) :
    -Real.log (r349_boltzmann φ A t)
      = r351_fe φ A t - Real.log ((M : ℝ)) := by
  simp only [r351_fe]
  rw [r350_zred_whole,
    r351_log_mul (r351_M_pos (M := M)) (r350_zred_pos φ A t)]
  ring

end GaugeFree
end
