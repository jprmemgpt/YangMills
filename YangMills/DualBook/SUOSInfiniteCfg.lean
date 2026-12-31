/-
  IV1 — THE INFINITE-LATTICE CONFIGURATION SPACE
  R441 stone 1 of 5, drafted Wed 2026-12-30 against the locked signature pull
  and the IV0 pre-flight (all green at Mathlib 31ce06ea).

  DESIGN LAW (R441): this module adds NO mathematical content beyond the two
  ℤ-lifts (IEdge, IOSCfg) and the cylinder pair. Every structure fact is an
  INSTANCE LOOKUP — name the instance, never re-prove it. No PolishSpace
  anywhere; no metrizability built by hand (P2's Urysohn chain synthesizes
  it); tightness is never proved (P1's whole-space Prokhorov instance does
  the work in IV2).
-/

import YangMills.DualBook.SUWilsonMeasure
import Mathlib.Topology.Metrizable.Urysohn

namespace YangMills.DualBook

/-! ## The ℤ-lifts of the barrel's finite-volume shapes -/

/-- The infinite-lattice edge index: a site in ℤ⁴ and one of four directions.
The ℤ-lift of the barrel's `Edge L`; the wrap map of IV2b reads finite-volume
configurations into this index shape. -/
abbrev IEdge : Type := (Fin 4 → ℤ) × Fin 4

/-- The infinite-lattice configuration space Ω: each edge of ℤ⁴ carries an
SU(N) element. The ℤ-lift of the barrel's `SUCfg L N`. -/
abbrev IOSCfg (N : ℕ) : Type := IEdge → SUN N

/-! ## IV1.0 — the edge index is countable -/

/-- IV1.0: the infinite edge set is countable — a box of ℤ⁴ and four
directions. The `[Countable ι]` side of the P3/P4 product instances rides
this. -/
theorem iv1_edge_countable : Countable IEdge :=
  inferInstance

/-! ## IV1.1–IV1.5 — the configuration space's structure, all by instance -/

/-- IV1.1: Ω is compact — Tychonoff (`Pi.compactSpace`), riding the
compactness of `SUN N`. -/
instance iv1_omega_compact {N : ℕ} : CompactSpace (IOSCfg N) :=
  inferInstance

/-- IV1.2: Ω is Hausdorff — the pi instance over the Hausdorff `SUN N`. -/
instance iv1_omega_t2 {N : ℕ} : T2Space (IOSCfg N) :=
  inferInstance

/-- IV1.3: Ω is second-countable — P3: `[Countable ι] [SecondCountableTopology X]`
synthesizes on the countable product; the per-factor ground is
`sun_secondCountable` (SUWilsonMeasure.lean:76). -/
instance iv1_omega_secondCountable {N : ℕ} : SecondCountableTopology (IOSCfg N) :=
  inferInstance

/-- IV1.4: Ω is a Borel space — P4: on the countable product the product
σ-algebra IS the Borel σ-algebra, so cylinder sets generate the measurable
structure. -/
instance iv1_omega_borel {N : ℕ} : BorelSpace (IOSCfg N) :=
  inferInstance

/-- IV1.5: Ω is metrizable — the P2 Urysohn chain (compact + T2 +
second-countable → metrizable). -/
instance iv1_omega_metrizable {N : ℕ} : TopologicalSpace.MetrizableSpace (IOSCfg N) :=
  inferInstance

/-! ## IV1.6–IV1.7 — cylinder observables, in the barrel's own tongue -/

/-- An observable on Ω is a cylinder on the finite edge set `s` when it is
determined by the configuration's values on `s` — the exact shape of the
barrel's `SupportedOnPos`, lifted from `isPosEdge M` to an arbitrary finite
edge set. -/
def IsCylinderOn (N : ℕ) (s : Finset IEdge) (F : IOSCfg N → ℝ) : Prop :=
  ∀ U V : IOSCfg N, (∀ e ∈ s, U e = V e) → F U = F V

/-- IV1.6: a continuous factor on finitely many edges assembles to a
continuous function on Ω — the product topology's cylinder continuity. -/
theorem iv1_cylinder_cont {N : ℕ} {s : Finset IEdge}
    (G : ({e : IEdge // e ∈ s} → SUN N) → ℝ) (hG : Continuous G) :
    Continuous (fun U : IOSCfg N => G fun e => U e.val) :=
  hG.comp (continuous_pi fun e => continuous_apply e.val)

/-- IV1.7: a continuous factor on finitely many edges assembles to a
measurable function on Ω — P4's Borel coincidence does the measurable work. -/
theorem iv1_cylinder_meas {N : ℕ} {s : Finset IEdge}
    (G : ({e : IEdge // e ∈ s} → SUN N) → ℝ) (hG : Continuous G) :
    Measurable (fun U : IOSCfg N => G fun e => U e.val) :=
  (iv1_cylinder_cont G hG).measurable

end YangMills.DualBook
