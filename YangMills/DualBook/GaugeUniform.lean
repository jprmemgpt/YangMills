/-
  R352 — THE UNIFORM MEASURE
  (THE TWENTY-FIRST INFINITE-VOLUME STONE).

  1. UNIFORM & PMF SEALS (§1): `r352_gibbs_uniform`, `r352_gibbs_pmf`,
     `r352_gibbs_temp_indep`.
  2. TEMPERATURE-INDEPENDENCE (§2): `r352_gexp_temp_indep`.
  3. FLUCTUATION SEAL (§3): `r352_gexp_energy_sq`, `r352_variance_zero`.
  4. ENTROPY FLOOR (§4): `r352_entropy_floor`.

  Baseline: a12b97a (R351 GaugeFree green, 166/166, 0 warnings,
  7/7 notary clean). Target: 167/167.
-/

import YangMills.DualBook.GaugeFree

noncomputable section
open scoped Classical
namespace GaugeUniform
open NonabelianWilson TimeReflection WilsonChannel OSAssembly MixedPlane VolumeUniform
open CylinderConsistency CylinderZMod CylinderFraction CylinderPushforward CylinderState
open CylinderFamily CylinderWeight CylinderFlow CylinderSemigroup PlaquetteFlow PlaquetteAction
open PlaquetteStabilizer ConnectivityCut GaugeQuotient GaugeMeasure GaugeProb GaugeLaplace
open GaugeGibbs GaugeFree

/-! ### 0. The single price, positivity books, and pointwise cancellation -/

/-- THE SINGLE PRICE (private): every class's state prices `A`'s own action. -/
private theorem r352_single_price {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (q : r346_classes M) :
    r343_faceEnergy φ (r346_state A q) = r343_faceEnergy φ A := by
  obtain ⟨g, hg⟩ := Quotient.exists_rep q
  rw [← hg]
  have h1 : r346_state A (Quotient.mk (r346_setoid M) g)
      = r343_gauge A g := rfl
  rw [h1]
  exact r343_faceEnergy_gauge φ A g

/-- THE TOTAL IS POSITIVE (private). -/
private theorem r352_total_pos {M : ℕ} [NeZero M] :
    0 < Fintype.card ((Fin 4 → ZMod M) → ZMod M) :=
  Fintype.card_pos_iff.mpr ⟨0⟩

/-- THE CLASS COUNT IS POSITIVE (private, ℕ-level). -/
private theorem r352_cardQ_nat {M : ℕ} [NeZero M] :
    0 < Fintype.card (r346_classes M) := by
  have hQ : Fintype.card (r346_classes M) ≠ 0 := by
    intro hq
    have hG := r352_total_pos (M := M)
    rw [← r346_quotient_card, hq, Nat.zero_mul] at hG
    exact Nat.lt_irrefl 0 hG
  exact Nat.pos_of_ne_zero hQ

/-- THE CLASS COUNT IS POSITIVE IN ℝ (private). -/
private theorem r352_cardQ_pos {M : ℕ} [NeZero M] :
    (0 : ℝ) < (Fintype.card (r346_classes M) : ℝ) :=
  Nat.cast_pos.mpr (r352_cardQ_nat (M := M))

/-- THE POINTWISE DIVISION CANCELLATION (private): `x / (c * x) = 1 / c`. -/
private theorem r352_div_cancel {c x : ℝ} (hc : c ≠ 0) (hx : x ≠ 0) :
    x / (c * x) = 1 / c := by
  rw [div_eq_div_iff (mul_ne_zero hc hx) hc]
  ring

/-! ### 1. The uniform seal: the Gibbs weight is uniform at every temperature -/

/-- THE UNIFORM SEAL (§1's named card): `P_t(q) = 1 / card Q`. -/
theorem r352_gibbs_uniform {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ) (q : r346_classes M) :
    r350_gibbs φ A t q
      = 1 / (Fintype.card (r346_classes M) : ℝ) := by
  simp only [r350_gibbs]
  rw [r352_single_price φ A q, r351_zred_closed,
    r352_div_cancel (ne_of_gt (r352_cardQ_pos (M := M)))
      (ne_of_gt (Real.exp_pos _))]

/-- THE PMF SEAL (§1's second seal): `P_t(q) = r348_pmf {q}` at every temperature. -/
theorem r352_gibbs_pmf {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ) (q : r346_classes M) :
    r350_gibbs φ A t q = r348_pmf {q} := by
  rw [r352_gibbs_uniform, r348_share, Finset.card_singleton, Nat.cast_one]

/-- THE TEMPERATURE-INDEPENDENCE OF THE MEASURE (§1's third seal): `P_t(q) = P_s(q)`. -/
theorem r352_gibbs_temp_indep {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t s : ℝ) (q : r346_classes M) :
    r350_gibbs φ A t q = r350_gibbs φ A s q := by
  rw [r352_gibbs_uniform, r352_gibbs_uniform]

/-! ### 2. The temperature-independence of the expectation -/

/-- THE TEMPERATURE-INDEPENDENCE OF THE EXPECTATION (§2's named card): `E_t[F] = E_s[F]`. -/
theorem r352_gexp_temp_indep {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t s : ℝ)
    (F : r346_classes M → ℝ) :
    r350_gexp φ A t F = r350_gexp φ A s F := by
  simp only [r350_gexp]
  exact Finset.sum_congr rfl fun q (_ : q ∈ Finset.univ) => by
    rw [r352_gibbs_temp_indep φ A t s q]

/-! ### 3. The fluctuation seal: second moment and zero variance -/

/-- THE SECOND-MOMENT SEAL (§3's first seal): `E_t[H²] = E_A²`. -/
theorem r352_gexp_energy_sq {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ) :
    r350_gexp φ A t (fun q => (r343_faceEnergy φ (r346_state A q))^2)
      = (r343_faceEnergy φ A)^2 := by
  have hE := r350_gexp_tilt φ A t
    (fun q => (r343_faceEnergy φ (r346_state A q))^2)
  have hpw : ∀ q : r346_classes M,
      Real.exp (-(t * r343_faceEnergy φ (r346_state A q)))
        * (r343_faceEnergy φ (r346_state A q))^2
      = Real.exp (-(t * r343_faceEnergy φ (r346_state A q)))
          * (r343_faceEnergy φ A)^2 :=
    fun q => by rw [r352_single_price φ A q]
  have hsum : ∑ q : r346_classes M,
      Real.exp (-(t * r343_faceEnergy φ (r346_state A q)))
        * (r343_faceEnergy φ (r346_state A q))^2
      = ∑ q : r346_classes M,
          Real.exp (-(t * r343_faceEnergy φ (r346_state A q)))
            * (r343_faceEnergy φ A)^2 :=
    Finset.sum_congr rfl fun q (_ : q ∈ Finset.univ) => hpw q
  have hreg : ∑ q : r346_classes M,
      Real.exp (-(t * r343_faceEnergy φ (r346_state A q)))
        * (r343_faceEnergy φ A)^2
      = r350_zred φ A t * (r343_faceEnergy φ A)^2 := by
    simp only [r350_zred]
    rw [← Finset.sum_mul]
  have h := (hE.trans hsum).trans hreg
  exact mul_left_cancel₀ (ne_of_gt (r350_zred_pos φ A t)) h

/-- THE FLUCTUATION SEAL (§3's capstone): zero energy variance at every temperature. -/
theorem r352_variance_zero {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ) :
    r350_gexp φ A t (fun q => (r343_faceEnergy φ (r346_state A q))^2)
      - (r350_gexp φ A t (fun q => r343_faceEnergy φ (r346_state A q)))^2
      = 0 := by
  rw [r352_gexp_energy_sq, r351_gexp_energy]
  ring

/-! ### 4. The entropy floor: Boltzmann entropy at every temperature -/

/-- THE ENTROPY FLOOR (§4's capstone): `-F(t) + t • E_t[H] = log(card Q)`. -/
theorem r352_entropy_floor {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ) :
    -r351_fe φ A t
      + t * r350_gexp φ A t (fun q => r343_faceEnergy φ (r346_state A q))
      = Real.log ((Fintype.card (r346_classes M) : ℝ)) := by
  rw [r351_fe_closed, r351_gexp_energy]
  ring

end GaugeUniform
end
