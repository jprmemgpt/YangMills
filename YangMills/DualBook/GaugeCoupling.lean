/-
  R368 — THE TWO-LEVEL PROJECTIVE COUPLING
  (THE THIRTY-SEVENTH INFINITE-VOLUME STONE).

  1. FIBER DISJOINTNESS (§1): `r368_fiber_disjoint`.
  2. TWO-LEVEL SUM (§2): `r368_fiber_partition`.
  3. TWO-LEVEL CENTERED IDENTITY (§3): `r368_two_level_centered`.
  4. WITHIN FLOOR (§4): `r368_within_le_total`.
  5. COUPLED VARIANCE (§5): `r368_coupled_variance`.
  6. COUPLED WITNESS (§6): `r368_coupled_witness`.

  Baseline: 34b5014 (R367 GaugeFiber green, 182/182, 0 warnings,
  5/5 notary clean). Target: 183/183.
-/

import YangMills.DualBook.GaugeFiber

noncomputable section
open scoped Classical
namespace GaugeCoupling
open NonabelianWilson TimeReflection WilsonChannel OSAssembly MixedPlane VolumeUniform
open CylinderConsistency CylinderZMod CylinderFraction CylinderPushforward CylinderState
open CylinderFamily CylinderWeight CylinderFlow CylinderSemigroup PlaquetteFlow PlaquetteAction
open PlaquetteStabilizer ConnectivityCut GaugeQuotient GaugeMeasure GaugeProb GaugeLaplace
open GaugeGibbs GaugeFree GaugeUniform GaugeWhole GaugeConditional GaugeKernel GaugeFluctuation
open GaugeVariance GaugeChebyshev GaugeTightness GaugeCardinality GaugeNear GaugeCertainty
open GaugeWitness GaugePair GaugeFamily GaugeFiber

/-! ### 0. Gauge-width positivity in ℝ (private support) -/

private theorem r368_M_pos {M : ℕ} [NeZero M] :
    (0 : ℝ) < (M : ℝ) :=
  Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))

/-! ### 1. Fiber disjointness card -/

theorem r368_fiber_disjoint {M : ℕ} [NeZero M]
    {q q' : r346_classes M} (hne : q ≠ q') :
    Disjoint (r354_fiber q) (r354_fiber q') :=
  Finset.disjoint_right.mpr fun g hg2 hg1 =>
    hne (((r354_fiber_mem q g).mp hg1).symm.trans ((r354_fiber_mem q' g).mp hg2))

/-! ### 2. Two-level sum -/

theorem r368_fiber_partition {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) :
    ∑ q : r346_classes M, ∑ g ∈ r354_fiber q, H g
      = ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g := by
  have hdisj : ((Finset.univ : Finset (r346_classes M)) : Set (r346_classes M)).PairwiseDisjoint
      (r354_fiber (M := M)) :=
    fun q _ q' _ hne => r368_fiber_disjoint hne
  have hcover :
      (Finset.univ.biUnion (r354_fiber (M := M)) :
        Finset ((Fin 4 → ZMod M) → ZMod M))
      = (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)) :=
    Finset.Subset.antisymm
      (fun g _ => Finset.mem_univ g)
      (fun g _ => Finset.mem_biUnion.mpr
        ⟨Quotient.mk (r346_setoid M) g, Finset.mem_univ _,
          (r354_fiber_mem (Quotient.mk (r346_setoid M) g) g).mpr rfl⟩)
  have h1 : ∑ g : ((Fin 4 → ZMod M) → ZMod M), H g
      = ∑ g ∈ (Finset.univ.biUnion (r354_fiber (M := M)) :
          Finset ((Fin 4 → ZMod M) → ZMod M)), H g := by
    rw [hcover]
  have h2 : ∑ g ∈ (Finset.univ.biUnion (r354_fiber (M := M)) :
          Finset ((Fin 4 → ZMod M) → ZMod M)), H g
      = ∑ q ∈ (Finset.univ : Finset (r346_classes M)),
          ∑ g ∈ r354_fiber q, H g :=
    Finset.sum_biUnion hdisj
  exact (h1.trans h2).symm

/-! ### 3. Two-level centered identity -/

theorem r368_two_level_centered {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (c : ℝ) :
    ∑ g : ((Fin 4 → ZMod M) → ZMod M), (H g - c) ^ 2
      = ∑ q : r346_classes M, ∑ g ∈ r354_fiber q,
            (H g - r354_conditional H q) ^ 2
        + (M : ℝ) * ∑ q : r346_classes M,
            (r354_conditional H q - c) ^ 2 := by
  have hM : (0 : ℝ) < (M : ℝ) := r368_M_pos (M := M)
  have hSH : ∀ q : r346_classes M,
      (M : ℝ) * r354_conditional H q
      = ∑ g ∈ r354_fiber q, H g := by
    intro q
    simp only [r354_conditional]
    rw [one_div, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hM), one_mul]
  have hcross : ∀ q : r346_classes M,
      ∑ g ∈ r354_fiber q, (H g - r354_conditional H q) = 0 := by
    intro q
    rw [Finset.sum_sub_distrib, ← hSH q, Finset.sum_const,
      nsmul_eq_mul, r354_fiber_card]
    ring
  have hfib : ∀ q : r346_classes M,
      ∑ g ∈ r354_fiber q, (H g - c) ^ 2
      = ∑ g ∈ r354_fiber q,
          (H g - r354_conditional H q) ^ 2
        + (M : ℝ) * (r354_conditional H q - c) ^ 2 := by
    intro q
    have hpt : ∀ g ∈ r354_fiber q,
        (H g - c) ^ 2
        = (H g - r354_conditional H q) ^ 2
          + (2 * (r354_conditional H q - c)
              * (H g - r354_conditional H q)
            + (r354_conditional H q - c) ^ 2) :=
      fun g _ => by ring
    have h1 : ∑ g ∈ r354_fiber q, (H g - c) ^ 2
        = ∑ g ∈ r354_fiber q,
            ((H g - r354_conditional H q) ^ 2
              + (2 * (r354_conditional H q - c)
                  * (H g - r354_conditional H q)
                + (r354_conditional H q - c) ^ 2)) :=
      Finset.sum_congr rfl (fun g hg => hpt g hg)
    rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, hcross q, mul_zero,
      Finset.sum_const, nsmul_eq_mul, r354_fiber_card]
    ring
  have hpart := r368_fiber_partition (fun g => (H g - c) ^ 2)
  have h2 : ∑ q : r346_classes M, ∑ g ∈ r354_fiber q, (H g - c) ^ 2
      = ∑ q : r346_classes M,
          (∑ g ∈ r354_fiber q, (H g - r354_conditional H q) ^ 2
            + (M : ℝ) * (r354_conditional H q - c) ^ 2) :=
    Finset.sum_congr rfl (fun q _ => hfib q)
  rw [← hpart, h2, Finset.sum_add_distrib, ← Finset.mul_sum]

/-! ### 4. Within floor -/

theorem r368_within_le_total {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (c : ℝ) :
    ∑ q : r346_classes M, ∑ g ∈ r354_fiber q,
          (H g - r354_conditional H q) ^ 2
      ≤ ∑ g : ((Fin 4 → ZMod M) → ZMod M), (H g - c) ^ 2 := by
  have hM : (0 : ℝ) < (M : ℝ) := r368_M_pos (M := M)
  have hbt : (0 : ℝ) ≤ (M : ℝ)
      * ∑ q : r346_classes M, (r354_conditional H q - c) ^ 2 :=
    mul_nonneg (le_of_lt hM)
      (Finset.sum_nonneg (fun q _ => sq_nonneg _))
  rw [r368_two_level_centered H c]
  linarith

/-! ### 5. Coupled variance -/

theorem r368_coupled_variance {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (c ε : ℝ)
    (hT : ∑ g : ((Fin 4 → ZMod M) → ZMod M), (H g - c) ^ 2
      < (M : ℝ) * ε ^ 2)
    (q : r346_classes M) :
    r354_conditional (fun g => (H g) ^ 2) q
      - (r354_conditional H q) ^ 2 < ε ^ 2 := by
  have hM : (0 : ℝ) < (M : ℝ) := r368_M_pos (M := M)
  have hsing : ∑ g ∈ r354_fiber q,
          (H g - r354_conditional H q) ^ 2
      ≤ ∑ q' : r346_classes M, ∑ g ∈ r354_fiber q',
            (H g - r354_conditional H q') ^ 2 :=
    Finset.single_le_sum
      (f := fun q' => ∑ g ∈ r354_fiber q', (H g - r354_conditional H q') ^ 2)
      (fun q' _ => Finset.sum_nonneg (fun g _ => sq_nonneg _))
      (Finset.mem_univ q)
  have hwt : ∑ g ∈ r354_fiber q,
      (H g - r354_conditional H q) ^ 2 < (M : ℝ) * ε ^ 2 := by
    have h2 := r368_within_le_total H c
    linarith
  have hc := r367_fiber_centered H q
  have hfin : (M : ℝ) * (r354_conditional (fun g => (H g) ^ 2) q
        - (r354_conditional H q) ^ 2) < (M : ℝ) * ε ^ 2 := by
    rw [← hc]
    exact hwt
  exact lt_of_mul_lt_mul_left hfin (le_of_lt hM)

/-! ### 6. Coupled witness -/

theorem r368_coupled_witness {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (c ε : ℝ)
    (hε : 0 < ε)
    (hT : ∑ g : ((Fin 4 → ZMod M) → ZMod M), (H g - c) ^ 2
      < (M : ℝ) * ε ^ 2)
    (q : r346_classes M) :
    ∃ g : ((Fin 4 → ZMod M) → ZMod M),
      g ∈ r354_fiber q ∧ |H g - r354_conditional H q| < ε :=
  r367_fiber_witness H q ε hε (r368_coupled_variance H c ε hT q)

end GaugeCoupling
end
