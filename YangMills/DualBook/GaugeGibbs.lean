/-
  R350 — THE GIBBS MEASURE
  (THE NINETEENTH INFINITE-VOLUME STONE).

  1. CLASS-SPACE PARTITION (§0): `r350_zred`, `r350_zred_laplace`,
     `r350_zred_pos`, `r350_zred_zero`, `r350_zred_whole`.
  2. GIBBS MEASURE (§1): `r350_gibbs`, `r350_gibbs_pos`, `r350_gibbs_zero`.
  3. GIBBS EXPECTATION & TILT ENGINE (§2): `r350_gexp`, `r350_gexp_tilt`.
  4. SEALS (§3): `r350_gibbs_sum`, `r350_gexp_zero`, `r350_gexp_laplace`.

  Baseline: 7d2ac60 (R349 GaugeLaplace green, 164/164, 0 warnings,
  11/11 notary clean). Target: 165/165.
-/

import YangMills.DualBook.GaugeLaplace

noncomputable section
open scoped Classical
namespace GaugeGibbs
open NonabelianWilson TimeReflection WilsonChannel OSAssembly MixedPlane VolumeUniform
open CylinderConsistency CylinderZMod CylinderFraction CylinderPushforward CylinderState
open CylinderFamily CylinderWeight CylinderFlow CylinderSemigroup PlaquetteFlow PlaquetteAction
open PlaquetteStabilizer ConnectivityCut GaugeQuotient GaugeMeasure GaugeProb GaugeLaplace

/-! ### 0. The class-space partition: the Boltzmann toll read on the quotient -/

/-- THE TOTAL IS POSITIVE (private). -/
private theorem r350_total_pos {M : ℕ} [NeZero M] :
    0 < Fintype.card ((Fin 4 → ZMod M) → ZMod M) :=
  Fintype.card_pos_iff.mpr ⟨0⟩

/-- THE CLASS COUNT IS POSITIVE (private, ℕ-level). -/
private theorem r350_cardQ_nat {M : ℕ} [NeZero M] :
    0 < Fintype.card (r346_classes M) := by
  have hQ : Fintype.card (r346_classes M) ≠ 0 := by
    intro hq
    have hG := r350_total_pos (M := M)
    rw [← r346_quotient_card, hq, Nat.zero_mul] at hG
    exact Nat.lt_irrefl 0 hG
  exact Nat.pos_of_ne_zero hQ

/-- THE CLASS COUNT IS POSITIVE IN ℝ (private). -/
private theorem r350_cardQ_pos {M : ℕ} [NeZero M] :
    (0 : ℝ) < (Fintype.card (r346_classes M) : ℝ) :=
  Nat.cast_pos.mpr r350_cardQ_nat

/-- THE EXPONENTIAL'S ZERO (private): `e^{-0} = 1`. -/
private theorem r350_exp_zero_one : Real.exp (-(0 : ℝ)) = (1 : ℝ) := by
  rw [neg_zero, Real.exp_zero]

/-- THE ZERO-TEMPERATURE WEIGHT (private): `e^{-0·H} = 1`. -/
private theorem r350_exp_zero_pot (e : ℝ) :
    Real.exp (-((0 : ℝ) * e)) = (1 : ℝ) := by
  rw [zero_mul]
  exact r350_exp_zero_one

/-- THE CONSTANT SUM (private): a Fintype's plain count of ones is its cardinality in ℝ. -/
private theorem r350_sum_one {α : Type} [Fintype α] :
    ∑ _ : α, (1 : ℝ) = (Fintype.card α : ℝ) := by
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_one]

/-- THE CLASS-SPACE PARTITION (§0's instrument): `Z_red(t) := ∑_q e^{-t·H(q)}`. -/
def r350_zred {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ) : ℝ :=
  ∑ q : r346_classes M,
    Real.exp (-(t * r343_faceEnergy φ (r346_state A q)))

/-- THE PARTITION-LAPLACE CARD: `card Q • L(t • H) = Z_red(t)`. -/
theorem r350_zred_laplace {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ) :
    (Fintype.card (r346_classes M) : ℝ)
      * r349_laplace (fun q => t * r343_faceEnergy φ (r346_state A q))
      = r350_zred φ A t :=
  r349_laplace_uniform (fun q => t * r343_faceEnergy φ (r346_state A q))

/-- THE PARTITION IS STRICTLY POSITIVE: `0 < Z_red(t)` at every temperature. -/
theorem r350_zred_pos {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ) :
    0 < r350_zred φ A t := by
  have h := mul_pos (r350_cardQ_pos (M := M))
    (r349_laplace_pos (fun q => t * r343_faceEnergy φ (r346_state A q)))
  rwa [r350_zred_laplace] at h

/-- THE ZERO-TEMPERATURE COUNT: `Z_red(0) = card Q`. -/
theorem r350_zred_zero {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) :
    r350_zred φ A 0 = (Fintype.card (r346_classes M) : ℝ) := by
  have hpw : ∀ q : r346_classes M,
      Real.exp (-((0 : ℝ) * r343_faceEnergy φ (r346_state A q))) = (1 : ℝ) :=
    fun _q => r350_exp_zero_pot _
  exact Eq.trans (Finset.sum_congr rfl fun q (_ : q ∈ Finset.univ) => hpw q)
    r350_sum_one

/-- THE FIBER SEAL (§0's capstone): `Z(t) = M • Z_red(t)`. -/
theorem r350_zred_whole {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ) :
    r349_boltzmann φ A t = (M : ℝ) * r350_zred φ A t := by
  have hcard : (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ)
      = (Fintype.card (r346_classes M) : ℝ) * (M : ℝ) := by
    rw [← Nat.cast_mul, r346_quotient_card]
  rw [r349_boltzmann_laplace, hcard, ← r350_zred_laplace]
  ring

/-! ### 1. The Gibbs measure: the exponential reweight normalized by its own partition -/

/-- THE GIBBS MEASURE (§1's instrument): `P_t(q) := e^{-t·H(q)} / Z_red(t)`. -/
def r350_gibbs {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ)
    (q : r346_classes M) : ℝ :=
  Real.exp (-(t * r343_faceEnergy φ (r346_state A q))) / r350_zred φ A t

/-- THE GIBBS WEIGHT IS STRICTLY POSITIVE: `0 < P_t(q)`. -/
theorem r350_gibbs_pos {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ) (q : r346_classes M) :
    0 < r350_gibbs φ A t q :=
  div_pos (Real.exp_pos _) (r350_zred_pos φ A t)

/-- THE ZERO-TEMPERATURE COLLAPSE (§1's named card): `P_0(q) = r348_pmf {q}`. -/
theorem r350_gibbs_zero {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (q : r346_classes M) :
    r350_gibbs φ A 0 q = r348_pmf {q} := by
  simp only [r350_gibbs]
  rw [r350_exp_zero_pot _, r350_zred_zero, r348_share,
    Finset.card_singleton, Nat.cast_one]

/-! ### 2. The Gibbs expectation and the tilt engine -/

/-- THE GIBBS EXPECTATION (§2's instrument): `E_t[F] := ∑_q F q • P_t(q)`. -/
def r350_gexp {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ)
    (F : r346_classes M → ℝ) : ℝ :=
  ∑ q : r346_classes M, F q * r350_gibbs φ A t q

/-- THE TILT ENGINE (§2's one engine): `Z_red(t) • E_t[F] = ∑_q e^{-t·H(q)} • F q`. -/
theorem r350_gexp_tilt {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ)
    (F : r346_classes M → ℝ) :
    r350_zred φ A t * r350_gexp φ A t F
      = ∑ q : r346_classes M,
          Real.exp (-(t * r343_faceEnergy φ (r346_state A q))) * F q := by
  have hZ : r350_zred φ A t ≠ 0 := ne_of_gt (r350_zred_pos φ A t)
  simp only [r350_gexp, r350_gibbs]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q (_ : q ∈ Finset.univ) => ?_
  rw [← mul_div_assoc, ← mul_div_assoc, div_eq_iff hZ]
  ring

/-! ### 3. The seals: normalization, zero-temperature recovery, and the Gibbs-Laplace capstone -/

/-- THE NORMALIZATION (§3's first seal): `∑_q P_t(q) = 1`. -/
theorem r350_gibbs_sum {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ) :
    ∑ q : r346_classes M, r350_gibbs φ A t q = 1 := by
  have hZ : r350_zred φ A t ≠ 0 := ne_of_gt (r350_zred_pos φ A t)
  have hone : r350_gexp φ A t (fun _ => (1 : ℝ))
      = ∑ q : r346_classes M, r350_gibbs φ A t q := by
    simp only [r350_gexp]
    exact Finset.sum_congr rfl fun _q (_ : _q ∈ Finset.univ) => one_mul _
  have hE := r350_gexp_tilt φ A t (fun _ => (1 : ℝ))
  have hsum' : ∑ q : r346_classes M,
      Real.exp (-(t * r343_faceEnergy φ (r346_state A q))) * (1 : ℝ)
      = r350_zred φ A t :=
    Eq.trans (Finset.sum_congr rfl
      (fun _q (_ : _q ∈ Finset.univ) => mul_one _)) rfl
  have h2 := hE.trans hsum'
  rw [hone] at h2
  exact mul_left_cancel₀ hZ (h2.trans (mul_one (r350_zred φ A t)).symm)

/-- THE ZERO-TEMPERATURE SEAL (§3's second seal): `E_0[F] = E[F]`. -/
theorem r350_gexp_zero {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M)
    (F : r346_classes M → ℝ) :
    r350_gexp φ A 0 F = r348_exp F := by
  have hE : r350_zred φ A 0 * r350_gexp φ A 0 F
      = ∑ q : r346_classes M,
          Real.exp (-((0 : ℝ) * r343_faceEnergy φ (r346_state A q))) * F q :=
    r350_gexp_tilt φ A 0 F
  have hpw : ∑ q : r346_classes M,
      Real.exp (-((0 : ℝ) * r343_faceEnergy φ (r346_state A q))) * F q
      = ∑ q : r346_classes M, F q :=
    Eq.trans (Finset.sum_congr rfl
      (fun _q (_ : _q ∈ Finset.univ) => by
        rw [r350_exp_zero_pot _, one_mul])) rfl
  have h1 : (Fintype.card (r346_classes M) : ℝ) * r350_gexp φ A 0 F
      = ∑ q : r346_classes M, F q := by
    rw [r350_zred_zero] at hE
    exact hE.trans hpw
  rw [← r348_exp_uniform F] at h1
  exact mul_left_cancel₀ (ne_of_gt (r350_cardQ_pos (M := M))) h1

/-- THE GIBBS-LAPLACE CAPSTONE (§3's capstone): `Z_red(t) • E_t[e^{-F}] = card Q • L(t • H + F)`. -/
theorem r350_gexp_laplace {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ)
    (F : r346_classes M → ℝ) :
    r350_zred φ A t * r350_gexp φ A t (fun q => Real.exp (-(F q)))
      = (Fintype.card (r346_classes M) : ℝ)
          * r349_laplace
              (fun q => t * r343_faceEnergy φ (r346_state A q) + F q) := by
  have h1 : r350_zred φ A t * r350_gexp φ A t (fun q => Real.exp (-(F q)))
      = ∑ q : r346_classes M,
          Real.exp (-(t * r343_faceEnergy φ (r346_state A q)))
            * Real.exp (-(F q)) :=
    r350_gexp_tilt φ A t (fun q => Real.exp (-(F q)))
  have hpw : ∑ q : r346_classes M,
      Real.exp (-(t * r343_faceEnergy φ (r346_state A q)))
        * Real.exp (-(F q))
      = ∑ q : r346_classes M,
          Real.exp (-((t * r343_faceEnergy φ (r346_state A q)) + F q)) :=
    Finset.sum_congr rfl fun _q (_ : _q ∈ Finset.univ) =>
      by rw [neg_add, Real.exp_add]
  have h2 : ∑ q : r346_classes M,
      Real.exp (-((t * r343_faceEnergy φ (r346_state A q)) + F q))
      = (Fintype.card (r346_classes M) : ℝ)
          * r349_laplace
              (fun q => t * r343_faceEnergy φ (r346_state A q) + F q) :=
    (r349_laplace_uniform
      (fun q => t * r343_faceEnergy φ (r346_state A q) + F q)).symm
  exact (h1.trans hpw).trans h2

end GaugeGibbs
end
