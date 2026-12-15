/-
  R360 — THE TIGHTNESS SEED
  (THE TWENTY-NINTH INFINITE-VOLUME STONE).

  1. TAIL FILTER & MEMBERSHIP (§0): `r360_tail`, `r360_tail_mem`.
  2. SPLIT ON THE CONSTRUCTED SET (§1): `r360_tail_chebyshev_split`.
  3. NEAR SET CHARACTERIZED (§2): `r360_near_lt`.
  4. WEAK LAW (§3): `r360_weak_law`.

  Baseline: ddde7bd (R359 GaugeChebyshev green, 174/174, 0 warnings,
  7/7 notary clean). Target: 175/175.
-/

import YangMills.DualBook.GaugeChebyshev

noncomputable section
open scoped Classical
namespace GaugeTightness
open NonabelianWilson TimeReflection WilsonChannel OSAssembly MixedPlane VolumeUniform
open CylinderConsistency CylinderZMod CylinderFraction CylinderPushforward CylinderState
open CylinderFamily CylinderWeight CylinderFlow CylinderSemigroup PlaquetteFlow PlaquetteAction
open PlaquetteStabilizer ConnectivityCut GaugeQuotient GaugeMeasure GaugeProb GaugeLaplace
open GaugeGibbs GaugeFree GaugeUniform GaugeWhole GaugeConditional GaugeKernel GaugeFluctuation
open GaugeVariance GaugeChebyshev

/-! ### 0. Tail filter: the set the border owed -/

/-- THE TAIL FILTER (§0's construction): `{g : ε ≤ |H g - E H|}`. -/
def r360_tail {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ)
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (ε : ℝ) :
    Finset ((Fin 4 → ZMod M) → ZMod M) :=
  Finset.univ.filter (fun g => ε ≤ |H g - r359_wexp φ A t H|)

/-- THE MEMBERSHIP BRIDGE (§0's law):
`g ∈ r360_tail φ A t H ε ↔ ε ≤ |H g - r359_wexp φ A t H|`. -/
theorem r360_tail_mem {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ)
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (ε : ℝ)
    (g : (Fin 4 → ZMod M) → ZMod M) :
    g ∈ r360_tail φ A t H ε ↔ ε ≤ |H g - r359_wexp φ A t H| := by
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ g, h⟩

/-! ### 1. Split on the constructed set -/

/-- THE SPLIT ON THE TAIL FILTER (§1):
`ε^2 * ∑_{g ∈ r360_tail} w_t(g) ≤ E_t[Var_fiber(H)] + Var_class(γ_· H)`. -/
theorem r360_tail_chebyshev_split {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ)
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (ε : ℝ) (hε : 0 ≤ ε) :
    ε ^ 2 * ∑ g ∈ r360_tail φ A t H ε, r353_gibbs_whole φ A t g
      ≤ r350_gexp φ A t (fun q => r354_conditional (fun g => (H g) ^ 2) q
            - (r354_conditional H q) ^ 2)
        + (r350_gexp φ A t (fun q => (r354_conditional H q) ^ 2)
            - (r350_gexp φ A t (fun q => r354_conditional H q)) ^ 2) :=
  r359_chebyshev_split φ A t H ε hε (r360_tail φ A t H ε)
    (fun g hg => (r360_tail_mem φ A t H ε g).mp hg)

/-! ### 2. Near set: strict interior -/

/-- THE NEAR SET CHARACTERIZED (§2): `g ∉ r360_tail → |H g - E H| < ε`. -/
theorem r360_near_lt {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ)
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (ε : ℝ)
    (g : (Fin 4 → ZMod M) → ZMod M)
    (hg : g ∉ r360_tail φ A t H ε) :
    |H g - r359_wexp φ A t H| < ε :=
  lt_of_not_ge (fun hc => hg ((r360_tail_mem φ A t H ε g).mpr hc))

/-! ### 3. Weak law: first concentration statement -/

/-- THE WEAK LAW (§3's capstone):
`ε^2 - (E_t[Var_fiber(H)] + Var_class(γ_· H)) ≤ ε^2 * ∑_{g ∈ (r360_tail)ᶜ} w_t(g)`. -/
theorem r360_weak_law {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ)
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (ε : ℝ) (hε : 0 ≤ ε) :
    ε ^ 2 - (r350_gexp φ A t (fun q => r354_conditional (fun g => (H g) ^ 2) q
            - (r354_conditional H q) ^ 2)
        + (r350_gexp φ A t (fun q => (r354_conditional H q) ^ 2)
            - (r350_gexp φ A t (fun q => r354_conditional H q)) ^ 2))
      ≤ ε ^ 2 * ∑ g ∈ (r360_tail φ A t H ε)ᶜ,
          r353_gibbs_whole φ A t g := by
  have hsplit := r360_tail_chebyshev_split φ A t H ε hε
  have hmass : ∑ g : (Fin 4 → ZMod M) → ZMod M,
      r353_gibbs_whole φ A t g = 1 := r353_gibbs_whole_mass φ A t
  have h2 : ε ^ 2
      = ε ^ 2 * ∑ g ∈ r360_tail φ A t H ε, r353_gibbs_whole φ A t g
      + ε ^ 2 * ∑ g ∈ (r360_tail φ A t H ε)ᶜ,
          r353_gibbs_whole φ A t g := by
    rw [Finset.mul_sum, Finset.mul_sum,
      Finset.sum_add_sum_compl (r360_tail φ A t H ε)
        (fun g => ε ^ 2 * r353_gibbs_whole φ A t g),
      ← Finset.mul_sum, hmass, mul_one]
  linarith [h2, hsplit]

end GaugeTightness
end
