/-
  R343 — THE PLAQUETTE ACTION
  (THE TWELFTH INFINITE-VOLUME STONE).

  1. GEOMETRY (§0): `r343_shift`, `r343_shift_comm`.
  2. GAUGE LAW (§1): `r343_gauge`, `r343_plaquette`,
     `r343_plaquette_gauge`, `r343_plaquette_antisym`,
     `r343_plaquette_add`, `r343_plaquette_pure`.
  3. INVARIANT ACTION (§2): `r343_plaquettes`, `r343_plaquettes_gauge`,
     `r343_faceEnergy`, `r343_faceEnergy_gauge`.
  4. GAUGE TOLL (§3): `r343_gauge_toll`.

  Baseline: 41b7b18 (R342 PlaquetteFlow green, 157/157, 0 warnings,
  13/13 notary clean). Target: 158/158.
-/

import YangMills.DualBook.PlaquetteFlow

noncomputable section
open scoped Classical
namespace PlaquetteAction
open NonabelianWilson TimeReflection WilsonChannel OSAssembly MixedPlane VolumeUniform
open CylinderConsistency CylinderZMod CylinderFraction CylinderPushforward CylinderState
open CylinderFamily CylinderWeight CylinderFlow CylinderSemigroup PlaquetteFlow

/-! ### 0. The geometry: the unit shift, and the square closes -/

/-- THE UNIT SHIFT: the point one step in the direction μ. -/
def r343_shift {M : ℕ} [NeZero M] (x : Fin 4 → ZMod M) (μ : Fin 4) :
    Fin 4 → ZMod M :=
  fun i => if i = μ then x i + 1 else x i

/-- THE SQUARE CLOSES: shifting in μ then ν is shifting in ν then μ. -/
theorem r343_shift_comm {M : ℕ} [NeZero M] (x : Fin 4 → ZMod M) (μ ν : Fin 4) :
    r343_shift (r343_shift x μ) ν = r343_shift (r343_shift x ν) μ := by
  funext i
  simp only [r343_shift]
  split_ifs <;> rfl

/-! ### 1. The gauge law (the plaquette is the first invariant) -/

/-- THE GAUGE TRANSFORM: connection `A` shifted by the coboundary of `g`. -/
def r343_gauge {M : ℕ} [NeZero M]
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (g : (Fin 4 → ZMod M) → ZMod M) :
    (Fin 4 → ZMod M) → Fin 4 → ZMod M :=
  fun x μ => A x μ + g x - g (r343_shift x μ)

/-- THE PLAQUETTE: the alternating sum around the elementary square at
`x` in the (`μ`, `ν`) plane. -/
def r343_plaquette {M : ℕ} [NeZero M]
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (x : Fin 4 → ZMod M) (μ ν : Fin 4) :
    ZMod M :=
  A x μ + A (r343_shift x μ) ν - (A x ν + A (r343_shift x ν) μ)

/-- THE GAUGE LAW (THE NAMED CARD): the plaquette is invariant under
every gauge transform. -/
theorem r343_plaquette_gauge {M : ℕ} [NeZero M]
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (g : (Fin 4 → ZMod M) → ZMod M)
    (x : Fin 4 → ZMod M) (μ ν : Fin 4) :
    r343_plaquette (r343_gauge A g) x μ ν = r343_plaquette A x μ ν := by
  simp only [r343_gauge, r343_plaquette]
  rw [r343_shift_comm x μ ν]
  abel

/-- ORIENTATION REVERSES THE SIGN. -/
theorem r343_plaquette_antisym {M : ℕ} [NeZero M]
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (x : Fin 4 → ZMod M) (μ ν : Fin 4) :
    r343_plaquette A x ν μ = -r343_plaquette A x μ ν := by
  simp only [r343_plaquette]
  abel

/-- THE CURVATURE IS LINEAR IN THE CONNECTION. -/
theorem r343_plaquette_add {M : ℕ} [NeZero M]
    (A B : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (x : Fin 4 → ZMod M) (μ ν : Fin 4) :
    r343_plaquette (A + B) x μ ν
      = r343_plaquette A x μ ν + r343_plaquette B x μ ν := by
  simp only [r343_plaquette, Pi.add_apply]
  abel

/-- PURE GAUGES ARE FLAT. -/
theorem r343_plaquette_pure {M : ℕ} [NeZero M]
    (g : (Fin 4 → ZMod M) → ZMod M) (x : Fin 4 → ZMod M) (μ ν : Fin 4) :
    r343_plaquette (r343_gauge 0 g) x μ ν = 0 := by
  rw [r343_plaquette_gauge]
  simp [r343_plaquette]

/-! ### 2. The invariant action (the true plaquette energy) -/

/-- THE CURVATURE FIELD. -/
def r343_plaquettes {M : ℕ} [NeZero M]
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) :
    (Fin 4 → ZMod M) → Fin 4 → Fin 4 → ZMod M :=
  fun x μ ν => r343_plaquette A x μ ν

/-- THE CURVATURE FIELD IS INVARIANT AS A FIELD. -/
theorem r343_plaquettes_gauge {M : ℕ} [NeZero M]
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (g : (Fin 4 → ZMod M) → ZMod M) :
    r343_plaquettes (r343_gauge A g) = r343_plaquettes A :=
  funext fun x => funext fun μ => funext fun ν =>
    r343_plaquette_gauge A g x μ ν

/-- THE TRUE PLAQUETTE ACTION: any single-site potential φ on the
plaquette values, summed over the oriented faces. -/
def r343_faceEnergy {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) : ℝ :=
  ∑ x : Fin 4 → ZMod M, ∑ p : Fin 4 × Fin 4, φ (r343_plaquette A x p.1 p.2)

/-- THE ACTION IS GAUGE-INVARIANT. -/
theorem r343_faceEnergy_gauge {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (g : (Fin 4 → ZMod M) → ZMod M) :
    r343_faceEnergy φ (r343_gauge A g) = r343_faceEnergy φ A := by
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun p _ => ?_
  exact congrArg φ (r343_plaquette_gauge A g x p.1 p.2)

/-! ### 3. The gauge toll (the orbit bills at the group's size) -/

/-- THE GAUGE TOLL: summing the invariant action over the whole gauge
group bills at the group's cardinality. -/
theorem r343_gauge_toll {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) :
    ∑ g : (Fin 4 → ZMod M) → ZMod M, r343_faceEnergy φ (r343_gauge A g)
      = (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℕ) • r343_faceEnergy φ A := by
  have h : ∀ g : (Fin 4 → ZMod M) → ZMod M,
      r343_faceEnergy φ (r343_gauge A g) = r343_faceEnergy φ A :=
    fun g => r343_faceEnergy_gauge φ A g
  calc ∑ g : (Fin 4 → ZMod M) → ZMod M, r343_faceEnergy φ (r343_gauge A g)
      = ∑ _g : (Fin 4 → ZMod M) → ZMod M, r343_faceEnergy φ A :=
        Finset.sum_congr rfl fun g _ => h g
    _ = (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℕ) • r343_faceEnergy φ A := by
        rw [Finset.sum_const, Finset.card_univ]

end PlaquetteAction
end
