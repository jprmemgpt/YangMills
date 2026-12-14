/-
  R349 — THE LAPLACE FUNCTIONAL
  (THE EIGHTEENTH INFINITE-VOLUME STONE).

  1. LAPLACE FUNCTIONAL (§0): `r349_laplace`, `r349_laplace_uniform`,
     `r349_laplace_ensembles`, `r349_laplace_zero`, `r349_laplace_mono`,
     `r349_laplace_le_one`, `r349_laplace_pos`, `r349_laplace_shift`.
  2. BOLTZMANN CAPSTONE (§1): `r349_boltzmann`, `r349_boltzmann_laplace`,
     `r349_boltzmann_zero`.

  Baseline: e364014 (R348 GaugeProb green, 163/163, 0 warnings,
  14/14 notary clean). Target: 164/164.
-/

import YangMills.DualBook.GaugeProb

noncomputable section
open scoped Classical
namespace GaugeLaplace
open NonabelianWilson TimeReflection WilsonChannel OSAssembly MixedPlane VolumeUniform
open CylinderConsistency CylinderZMod CylinderFraction CylinderPushforward CylinderState
open CylinderFamily CylinderWeight CylinderFlow CylinderSemigroup PlaquetteFlow PlaquetteAction
open PlaquetteStabilizer ConnectivityCut GaugeQuotient GaugeMeasure GaugeProb

/-! ### 0. The Laplace functional: the probability's characteristic functional -/

/-- THE TOTAL IS POSITIVE (private). -/
private theorem r349_total_pos {M : ℕ} [NeZero M] :
    0 < Fintype.card ((Fin 4 → ZMod M) → ZMod M) :=
  Fintype.card_pos_iff.mpr ⟨0⟩

/-- THE CLASS COUNT IS POSITIVE (private, ℕ-level). -/
private theorem r349_cardQ_nat {M : ℕ} [NeZero M] :
    0 < Fintype.card (r346_classes M) := by
  have hQ : Fintype.card (r346_classes M) ≠ 0 := by
    intro hq
    have hG := r349_total_pos (M := M)
    rw [← r346_quotient_card, hq, Nat.zero_mul] at hG
    exact Nat.lt_irrefl 0 hG
  exact Nat.pos_of_ne_zero hQ

/-- THE CLASS COUNT IS POSITIVE IN ℝ (private). -/
private theorem r349_cardQ_pos {M : ℕ} [NeZero M] :
    (0 : ℝ) < (Fintype.card (r346_classes M) : ℝ) :=
  Nat.cast_pos.mpr r349_cardQ_nat

/-- THE EXPONENTIAL'S ZERO (private): `e^{-0} = 1`. -/
private theorem r349_exp_zero_one : Real.exp (-(0 : ℝ)) = (1 : ℝ) := by
  rw [neg_zero, Real.exp_zero]

/-- THE CONSTANT SUM (private): a Fintype's plain count of ones is its cardinality in ℝ. -/
private theorem r349_sum_one {α : Type} [Fintype α] :
    ∑ _ : α, (1 : ℝ) = (Fintype.card α : ℝ) := by
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_one]

/-- THE LAPLACE FUNCTIONAL (§0's instrument): `L(F) := E[exp(-F)]`. -/
def r349_laplace {M : ℕ} [NeZero M] (F : r346_classes M → ℝ) : ℝ :=
  r348_exp (fun q => Real.exp (-(F q)))

/-- THE UNIFORM AVERAGE CARD, at the exponential observable. -/
theorem r349_laplace_uniform {M : ℕ} [NeZero M] (F : r346_classes M → ℝ) :
    (Fintype.card (r346_classes M) : ℝ) * r349_laplace F
      = ∑ q : r346_classes M, Real.exp (-(F q)) :=
  r348_exp_uniform (fun q => Real.exp (-(F q)))

/-- THE TWO ENSEMBLES AGREE, at the exponential observable. -/
theorem r349_laplace_ensembles {M : ℕ} [NeZero M] (F : r346_classes M → ℝ) :
    (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ) * r349_laplace F
      = ∑ g : ((Fin 4 → ZMod M) → ZMod M),
          Real.exp (-(F (Quotient.mk (r346_setoid M) g))) :=
  r348_ensembles (fun q => Real.exp (-(F q)))

/-- THE ZERO POTENTIAL NORMALIZES: `L(0) = 1`. -/
theorem r349_laplace_zero {M : ℕ} [NeZero M] :
    r349_laplace (fun _ : r346_classes M => (0 : ℝ)) = 1 := by
  have hU : (Fintype.card (r346_classes M) : ℝ) * r349_laplace (fun _ : r346_classes M => (0 : ℝ))
      = ∑ _q : r346_classes M, Real.exp (-(0 : ℝ)) :=
    r349_laplace_uniform (fun _ : r346_classes M => (0 : ℝ))
  have hsum : ∑ _q : r346_classes M, Real.exp (-(0 : ℝ))
      = (Fintype.card (r346_classes M) : ℝ) :=
    Eq.trans (Finset.sum_congr rfl
      (fun _q (_ : _q ∈ Finset.univ) => r349_exp_zero_one)) r349_sum_one
  refine mul_left_cancel₀ (ne_of_gt (r349_cardQ_pos (M := M))) ?_
  rw [mul_one]
  exact hU.trans hsum

/-- THE FUNCTIONAL IS ANTITONE: `F ≤ G → L(G) ≤ L(F)`. -/
theorem r349_laplace_mono {M : ℕ} [NeZero M] (F G : r346_classes M → ℝ)
    (h : ∀ q, F q ≤ G q) :
    r349_laplace G ≤ r349_laplace F := by
  by_contra hcon
  push Not at hcon
  have hlt : (Fintype.card (r346_classes M) : ℝ) * r349_laplace F
      < (Fintype.card (r346_classes M) : ℝ) * r349_laplace G :=
    mul_lt_mul_of_pos_left hcon (r349_cardQ_pos (M := M))
  rw [r349_laplace_uniform F, r349_laplace_uniform G] at hlt
  have hle : ∑ q : r346_classes M, Real.exp (-(G q))
      ≤ ∑ q : r346_classes M, Real.exp (-(F q)) :=
    Finset.sum_le_sum fun q (_ : q ∈ Finset.univ) =>
      Real.exp_le_exp.mpr (neg_le_neg (h q))
  exact absurd hlt (not_lt_of_ge hle)

/-- THE FUNCTIONAL IS BOUNDED: `0 ≤ F → L(F) ≤ 1`. -/
theorem r349_laplace_le_one {M : ℕ} [NeZero M] (F : r346_classes M → ℝ)
    (h : ∀ q, (0 : ℝ) ≤ F q) :
    r349_laplace F ≤ 1 :=
  (r349_laplace_mono (fun _ => (0 : ℝ)) F h).trans (le_of_eq r349_laplace_zero)

/-- THE FUNCTIONAL IS STRICTLY POSITIVE: `0 < L(F)`. -/
theorem r349_laplace_pos {M : ℕ} [NeZero M] (F : r346_classes M → ℝ) :
    0 < r349_laplace F := by
  have hNE : (Finset.univ : Finset (r346_classes M)).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_univ]; exact r349_cardQ_nat)
  have hsum : 0 < ∑ q : r346_classes M, Real.exp (-(F q)) :=
    Finset.sum_pos (fun q (_ : q ∈ Finset.univ) => Real.exp_pos _) hNE
  rw [← r349_laplace_uniform F] at hsum
  exact pos_of_mul_pos_right hsum (le_of_lt (r349_cardQ_pos (M := M)))

/-- THE SHIFT LAW: `L(F + c) = e^{-c} • L(F)`. -/
theorem r349_laplace_shift {M : ℕ} [NeZero M]
    (F : r346_classes M → ℝ) (c : ℝ) :
    r349_laplace (fun q => F q + c)
      = Real.exp (-c) * r349_laplace F := by
  have hpw : ∀ q : r346_classes M,
      Real.exp (-(F q + c))
        = Real.exp (-(F q)) * Real.exp (-c) :=
    fun q => by rw [neg_add, Real.exp_add]
  have hsum : ∑ q : r346_classes M, Real.exp (-(F q + c))
      = (Fintype.card (r346_classes M) : ℝ)
          * (Real.exp (-c) * r349_laplace F) := by
    refine Eq.trans (Finset.sum_congr rfl fun q (_ : q ∈ Finset.univ) => hpw q) ?_
    rw [← Finset.sum_mul, ← r349_laplace_uniform F]
    ring
  refine mul_left_cancel₀ (ne_of_gt (r349_cardQ_pos (M := M))) ?_
  exact (r349_laplace_uniform (fun q => F q + c)).trans hsum

/-! ### 1. The Boltzmann capstone: the program's first exponential partition function -/

/-- THE BOLTZMANN PARTITION FUNCTION (§1's instrument): `Z(t) := ∑_g e^{-t·S(g)}`. -/
def r349_boltzmann {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ) : ℝ :=
  ∑ g : ((Fin 4 → ZMod M) → ZMod M),
    Real.exp (-(t * r343_faceEnergy φ (r343_gauge A g)))

/-- THE CAPSTONE (§1's seal): `Z(t) = card G • L(t • state-energy)`. -/
theorem r349_boltzmann_laplace {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ) :
    r349_boltzmann φ A t
      = (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ)
          * r349_laplace (fun q =>
              t * r343_faceEnergy φ (r346_state A q)) :=
  (Finset.sum_congr rfl fun _g (_ : _g ∈ Finset.univ) => rfl).trans
    (r349_laplace_ensembles
      (fun q => t * r343_faceEnergy φ (r346_state A q))).symm

/-- THE ZERO-TEMPERATURE LAW (§1's first seal): `Z(0) = card G`. -/
theorem r349_boltzmann_zero {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) :
    r349_boltzmann φ A 0
      = (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ) := by
  have hpw : ∀ g : (Fin 4 → ZMod M) → ZMod M,
      Real.exp (-((0 : ℝ) * r343_faceEnergy φ (r343_gauge A g)))
        = (1 : ℝ) := by
    intro g
    rw [zero_mul]
    exact r349_exp_zero_one
  exact Eq.trans (Finset.sum_congr rfl fun g (_ : g ∈ Finset.univ) => hpw g)
    r349_sum_one

end GaugeLaplace
end
