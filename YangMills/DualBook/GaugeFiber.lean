/-
  R367 — THE FIBER-COUNTING BOOK
  (THE THIRTY-SIXTH INFINITE-VOLUME STONE).

  1. FIBER TAIL (§1): `r367_fiber_tail`.
  2. MEMBERSHIP CARD (§2): `r367_fiber_tail_mem`.
  3. FIBER-CENTERED IDENTITY (§3): `r367_fiber_centered`.
  4. FIBER TAIL BOUND (§4): `r367_fiber_tail_card`.
  5. FIBER CHEBYSHEV (§5): `r367_fiber_chebyshev`.
  6. FIBER WITNESS (§6): `r367_fiber_witness`.

  Baseline: 286e273 (R366 GaugeFamily green, 181/181, 0 warnings,
  5/5 notary clean). Target: 182/182.
-/

import YangMills.DualBook.GaugeFamily

noncomputable section
open scoped Classical
namespace GaugeFiber
open NonabelianWilson TimeReflection WilsonChannel OSAssembly MixedPlane VolumeUniform
open CylinderConsistency CylinderZMod CylinderFraction CylinderPushforward CylinderState
open CylinderFamily CylinderWeight CylinderFlow CylinderSemigroup PlaquetteFlow PlaquetteAction
open PlaquetteStabilizer ConnectivityCut GaugeQuotient GaugeMeasure GaugeProb GaugeLaplace
open GaugeGibbs GaugeFree GaugeUniform GaugeWhole GaugeConditional GaugeKernel GaugeFluctuation
open GaugeVariance GaugeChebyshev GaugeTightness GaugeCardinality GaugeNear GaugeCertainty
open GaugeWitness GaugePair GaugeFamily

/-! ### 0. Gauge-width positivity in ℝ (private support) -/

private theorem r367_M_pos {M : ℕ} [NeZero M] :
    (0 : ℝ) < (M : ℝ) :=
  Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))

/-! ### 1. Fiber tail -/

def r367_fiber_tail {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (q : r346_classes M) (ε : ℝ) :
    Finset ((Fin 4 → ZMod M) → ZMod M) :=
  (r354_fiber q).filter (fun g => ε ≤ |H g - r354_conditional H q|)

/-! ### 2. Membership card -/

theorem r367_fiber_tail_mem {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (q : r346_classes M) (ε : ℝ)
    (g : ((Fin 4 → ZMod M) → ZMod M)) :
    g ∈ r367_fiber_tail H q ε ↔
      g ∈ r354_fiber q ∧ ε ≤ |H g - r354_conditional H q| := by
  simp only [r367_fiber_tail, Finset.mem_filter]

/-! ### 3. Fiber-centered identity -/

theorem r367_fiber_centered {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (q : r346_classes M) :
    ∑ g ∈ r354_fiber q, (H g - r354_conditional H q) ^ 2
      = (M : ℝ) * (r354_conditional (fun g => (H g) ^ 2) q
          - (r354_conditional H q) ^ 2) := by
  have hM : (0 : ℝ) < (M : ℝ) := r367_M_pos (M := M)
  have hSH : (M : ℝ) * r354_conditional H q
      = ∑ g ∈ r354_fiber q, H g := by
    simp only [r354_conditional]
    rw [one_div, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hM), one_mul]
  have hSH2 : (M : ℝ) * r354_conditional (fun g => (H g) ^ 2) q
      = ∑ g ∈ r354_fiber q, (H g) ^ 2 := by
    simp only [r354_conditional]
    rw [one_div, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hM), one_mul]
  have hpt : ∀ g ∈ r354_fiber q,
      (H g - r354_conditional H q) ^ 2
      = (H g) ^ 2 + (-2 * r354_conditional H q * H g
          + (r354_conditional H q) ^ 2) :=
    fun g _ => by ring
  have hsplit : ∑ g ∈ r354_fiber q, (H g - r354_conditional H q) ^ 2
      = ∑ g ∈ r354_fiber q, (H g) ^ 2
        + (-2 * r354_conditional H q * ∑ g ∈ r354_fiber q, H g
          + (M : ℝ) * (r354_conditional H q) ^ 2) := by
    have h1 : ∑ g ∈ r354_fiber q, (H g - r354_conditional H q) ^ 2
        = ∑ g ∈ r354_fiber q, ((H g) ^ 2
            + (-2 * r354_conditional H q * H g
              + (r354_conditional H q) ^ 2)) :=
      Finset.sum_congr rfl (fun g hg => hpt g hg)
    rw [h1, Finset.sum_add_distrib]
    have h2 : ∑ g ∈ r354_fiber q, (-2 * r354_conditional H q * H g
          + (r354_conditional H q) ^ 2)
        = -2 * r354_conditional H q * ∑ g ∈ r354_fiber q, H g
          + (M : ℝ) * (r354_conditional H q) ^ 2 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        nsmul_eq_mul, r354_fiber_card]
    rw [h2]
  calc ∑ g ∈ r354_fiber q, (H g - r354_conditional H q) ^ 2
      = ∑ g ∈ r354_fiber q, (H g) ^ 2
        + (-2 * r354_conditional H q * ∑ g ∈ r354_fiber q, H g
          + (M : ℝ) * (r354_conditional H q) ^ 2) := hsplit
    _ = (M : ℝ) * r354_conditional (fun g => (H g) ^ 2) q
        + (-2 * r354_conditional H q * ((M : ℝ) * r354_conditional H q)
          + (M : ℝ) * (r354_conditional H q) ^ 2) := by
          rw [← hSH2, ← hSH]
    _ = (M : ℝ) * (r354_conditional (fun g => (H g) ^ 2) q
        - (r354_conditional H q) ^ 2) := by ring

/-! ### 4. Fiber tail bound -/

theorem r367_fiber_tail_card {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (q : r346_classes M) (ε : ℝ)
    (hε : 0 ≤ ε) :
    ε ^ 2 * ((r367_fiber_tail H q ε).card : ℝ)
      ≤ ∑ g ∈ r354_fiber q, (H g - r354_conditional H q) ^ 2 := by
  have hsub : r367_fiber_tail H q ε ⊆ r354_fiber q := by
    intro g hg
    exact ((r367_fiber_tail_mem H q ε g).mp hg).1
  have hpt : ∀ g ∈ r367_fiber_tail H q ε,
      ε ^ 2 * (1 : ℝ) ≤ (H g - r354_conditional H q) ^ 2 := by
    intro g hg
    have hmem := (r367_fiber_tail_mem H q ε g).mp hg
    rw [mul_one]
    exact r359_tail_sq hε hmem.2
  have hcard : ε ^ 2 * ((r367_fiber_tail H q ε).card : ℝ)
      = ∑ g ∈ r367_fiber_tail H q ε, ε ^ 2 * (1 : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, mul_comm]
  calc ε ^ 2 * ((r367_fiber_tail H q ε).card : ℝ)
      = ∑ g ∈ r367_fiber_tail H q ε, ε ^ 2 * (1 : ℝ) := hcard
    _ ≤ ∑ g ∈ r367_fiber_tail H q ε,
          (H g - r354_conditional H q) ^ 2 :=
        Finset.sum_le_sum (fun g hg => hpt g hg)
    _ ≤ ∑ g ∈ r354_fiber q,
          (H g - r354_conditional H q) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun g _ _ => sq_nonneg _)

/-! ### 5. Fiber Chebyshev -/

theorem r367_fiber_chebyshev {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (q : r346_classes M) (ε : ℝ)
    (hε : 0 ≤ ε) :
    ε ^ 2 * ((r367_fiber_tail H q ε).card : ℝ)
      ≤ (M : ℝ) * (r354_conditional (fun g => (H g) ^ 2) q
          - (r354_conditional H q) ^ 2) := by
  have h := r367_fiber_tail_card H q ε hε
  rw [← r367_fiber_centered H q]
  exact h

/-! ### 6. Fiber witness -/

theorem r367_fiber_witness {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (q : r346_classes M) (ε : ℝ)
    (hε : 0 < ε)
    (hV : r354_conditional (fun g => (H g) ^ 2) q
        - (r354_conditional H q) ^ 2 < ε ^ 2) :
    ∃ g : ((Fin 4 → ZMod M) → ZMod M),
      g ∈ r354_fiber q ∧ |H g - r354_conditional H q| < ε := by
  have hM : (0 : ℝ) < (M : ℝ) := r367_M_pos (M := M)
  have hε2 : (0 : ℝ) < ε ^ 2 := pow_pos hε 2
  have hcheb := r367_fiber_chebyshev H q ε (le_of_lt hε)
  have hlt : ε ^ 2 * ((r367_fiber_tail H q ε).card : ℝ)
      < ε ^ 2 * ((r354_fiber q).card : ℝ) := by
    have hfc : ((r354_fiber q).card : ℝ) = (M : ℝ) := by
      rw [r354_fiber_card]
    have hmv : (M : ℝ) * (r354_conditional (fun g => (H g) ^ 2) q
        - (r354_conditional H q) ^ 2) < (M : ℝ) * ε ^ 2 :=
      mul_lt_mul_of_pos_left hV hM
    rw [hfc]
    linarith
  have hcard : (r367_fiber_tail H q ε).card < (r354_fiber q).card := by
    have hcast : ((r367_fiber_tail H q ε).card : ℝ)
        < ((r354_fiber q).card : ℝ) :=
      lt_of_mul_lt_mul_left hlt (le_of_lt hε2)
    exact_mod_cast hcast
  have hkey : ∃ g : ((Fin 4 → ZMod M) → ZMod M),
      g ∈ r354_fiber q ∧ g ∉ r367_fiber_tail H q ε := by
    by_contra hcon
    have hsub : r354_fiber q ⊆ r367_fiber_tail H q ε :=
      fun g hg => by_contra fun hout => hcon ⟨g, hg, hout⟩
    exact absurd (hcard.trans_le (Finset.card_le_card hsub))
      (lt_irrefl _)
  obtain ⟨g, hg⟩ := hkey
  refine ⟨g, hg.1, ?_⟩
  have hnot : ¬ (ε ≤ |H g - r354_conditional H q|) := by
    intro hle
    exact hg.2 ((r367_fiber_tail_mem H q ε g).mpr ⟨hg.1, hle⟩)
  exact lt_of_not_ge hnot

end GaugeFiber
end
