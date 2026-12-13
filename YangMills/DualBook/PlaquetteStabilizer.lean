/-
  R344 — THE STABILIZER CUT AND THE TRUE ORBIT
  (THE THIRTEENTH INFINITE-VOLUME STONE).

  1. ACTION LAW (§0): `r344_gauge_trans`, `r344_gauge_id`, `r344_gauge_neg`.
  2. AFFINE KERNEL (§1): `r344_coboundary`, `r344_affine`,
     `r344_coboundary_add`, `r344_coboundary_sub`, `r344_stab_kernel`,
     `r344_const_coboundary`, `r344_const_stabilizes`.
  3. ORBIT-STABILIZER (§2): `r344_kernel`, `r344_orbit`,
     `r344_kernel_floor`, `r344_mem_orbit_self`, `r344_fiber_eq_image`,
     `r344_card_fiber`, `r344_group_partition`, `r344_orbit_stabilizer`.
  4. TRUE TOLL (§3): `r344_orbit_toll`, `r344_toll_slack`.

  Baseline: 8f7c535 (R343 PlaquetteAction green, 158/158, 0 warnings,
  13/13 notary clean). Target: 159/159.
-/

import YangMills.DualBook.PlaquetteAction

noncomputable section
open scoped Classical
namespace PlaquetteStabilizer
open NonabelianWilson TimeReflection WilsonChannel OSAssembly MixedPlane VolumeUniform
open CylinderConsistency CylinderZMod CylinderFraction CylinderPushforward CylinderState
open CylinderFamily CylinderWeight CylinderFlow CylinderSemigroup PlaquetteFlow PlaquetteAction

/-! ### 0. The action law: the scalar fields act as a genuine additive group -/

/-- TRANSFORMS COMPOSE: gauging by `g` then by `h` is gauging by `g + h` once. -/
theorem r344_gauge_trans {M : ℕ} [NeZero M]
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (g h : (Fin 4 → ZMod M) → ZMod M) :
    r343_gauge (r343_gauge A g) h = r343_gauge A (g + h) := by
  funext x μ
  simp only [r343_gauge, Pi.add_apply]
  abel

/-- THE ZERO FIELD IS THE IDENTITY. -/
theorem r344_gauge_id {M : ℕ} [NeZero M]
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) :
    r343_gauge A 0 = A := by
  funext x μ
  simp only [r343_gauge, Pi.zero_apply]
  abel

/-- EVERY TRANSFORM UNDOES. -/
theorem r344_gauge_neg {M : ℕ} [NeZero M]
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (g : (Fin 4 → ZMod M) → ZMod M) :
    r343_gauge (r343_gauge A g) (-g) = A := by
  rw [r344_gauge_trans]
  have hz : g + (-g) = 0 := by funext x; simp
  rw [hz, r344_gauge_id]

/-! ### 1. The affine kernel: the stabilizer is the coboundary's kernel -/

/-- THE COBOUNDARY: the gauge transform of the zero connection. -/
def r344_coboundary {M : ℕ} [NeZero M]
    (g : (Fin 4 → ZMod M) → ZMod M) :
    (Fin 4 → ZMod M) → Fin 4 → ZMod M :=
  r343_gauge 0 g

/-- THE AFFINE LAW: gauging `A` by `g` is adding the coboundary of `g` to `A`. -/
theorem r344_affine {M : ℕ} [NeZero M]
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (g : (Fin 4 → ZMod M) → ZMod M) :
    r343_gauge A g = A + r344_coboundary g := by
  funext x μ
  simp only [r343_gauge, r344_coboundary, Pi.add_apply, Pi.zero_apply]
  abel

/-- THE COBOUNDARY MAP ADDS: δ(g + h) = δg + δh. -/
theorem r344_coboundary_add {M : ℕ} [NeZero M]
    (g h : (Fin 4 → ZMod M) → ZMod M) :
    r344_coboundary (g + h) = r344_coboundary g + r344_coboundary h := by
  funext x μ
  simp only [r344_coboundary, r343_gauge, Pi.add_apply, Pi.zero_apply]
  abel

/-- THE COBOUNDARY MAP SUBTRACTS: δ(g - h) = δg - δh. -/
theorem r344_coboundary_sub {M : ℕ} [NeZero M]
    (g h : (Fin 4 → ZMod M) → ZMod M) :
    r344_coboundary (g - h) = r344_coboundary g - r344_coboundary h := by
  funext x μ
  simp only [r344_coboundary, r343_gauge, Pi.sub_apply, Pi.zero_apply]
  abel

/-- THE KERNEL LAW (§1's NAMED CARD): the stabilizer of `A` is the kernel
of the coboundary map. -/
theorem r344_stab_kernel {M : ℕ} [NeZero M]
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (g : (Fin 4 → ZMod M) → ZMod M) :
    r343_gauge A g = A ↔ r344_coboundary g = 0 := by
  rw [r344_affine]
  constructor
  · intro h
    exact add_left_cancel (h.trans (add_zero A).symm)
  · intro h
    rw [h, add_zero]

/-- CONSTANT GAUGES ARE PURE. -/
theorem r344_const_coboundary {M : ℕ} [NeZero M] (c : ZMod M) :
    r344_coboundary (fun _ => c) = 0 := by
  funext x μ
  simp only [r344_coboundary, r343_gauge, Pi.zero_apply]
  abel

/-- THE GLOBAL STABILIZER: every constant scalar field fixes every connection. -/
theorem r344_const_stabilizes {M : ℕ} [NeZero M]
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (c : ZMod M) :
    r343_gauge A (fun _ => c) = A := by
  rw [r344_stab_kernel, r344_const_coboundary]

/-! ### 2. The orbit and the named card: orbit-stabilizer -/

/-- THE KERNEL (as a Finset): the gauges whose coboundary is zero. -/
def r344_kernel {M : ℕ} [NeZero M] :
    Finset ((Fin 4 → ZMod M) → ZMod M) :=
  Finset.univ.filter (fun g => r344_coboundary g = 0)

/-- THE ORBIT: the distinct states a connection can reach. -/
def r344_orbit {M : ℕ} [NeZero M]
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) :
    Finset ((Fin 4 → ZMod M) → Fin 4 → ZMod M) :=
  Finset.univ.image (fun g => r343_gauge A g)

/-- THE KERNEL'S FLOOR: at least M gauges fix every connection. -/
theorem r344_kernel_floor {M : ℕ} [NeZero M] : M ≤ (r344_kernel (M := M)).card := by
  have hsub : (Finset.univ.image
      (fun c => (fun _ => c : (Fin 4 → ZMod M) → ZMod M))) ⊆ r344_kernel (M := M) := by
    rw [Finset.image_subset_iff]
    intro c _
    simp only [r344_kernel, Finset.mem_filter, Finset.mem_univ, true_and]
    exact r344_const_coboundary c
  have hinj : Function.Injective
      (fun c => (fun _ => c : (Fin 4 → ZMod M) → ZMod M)) := by
    intro c₁ c₂ h
    exact congrArg (fun f => f (fun _ => (0 : ZMod M))) h
  calc M = (Finset.univ.image
        (fun c => (fun _ => c : (Fin 4 → ZMod M) → ZMod M))).card := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, ZMod.card]
    _ ≤ (r344_kernel (M := M)).card := Finset.card_le_card hsub

/-- A IS IN ITS OWN ORBIT. -/
theorem r344_mem_orbit_self {M : ℕ} [NeZero M]
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) : A ∈ r344_orbit A := by
  simp only [r344_orbit, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨0, r344_gauge_id A⟩

/-- THE FIBER IS A COSET (§2's engine). -/
theorem r344_fiber_eq_image {M : ℕ} [NeZero M]
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M)
    (B : (Fin 4 → ZMod M) → Fin 4 → ZMod M)
    (g₀ : (Fin 4 → ZMod M) → ZMod M) (h₀ : r343_gauge A g₀ = B) :
    Finset.univ.filter (fun g => r343_gauge A g = B)
      = (r344_kernel (M := M)).image (fun s => g₀ + s) := by
  ext g
  simp only [r344_kernel, Finset.mem_filter, Finset.mem_univ, true_and,
             Finset.mem_image]
  constructor
  · intro hval
    refine ⟨g - g₀, ?_, ?_⟩
    · have h1 := hval.trans h₀.symm
      rw [r344_affine A g, r344_affine A g₀] at h1
      have h2 := add_left_cancel h1
      rw [r344_coboundary_sub, h2, sub_self]
    · funext x
      simp only [Pi.add_apply, Pi.sub_apply]
      abel
  · intro ⟨s, hs, hs₂⟩
    have hgs : g₀ + s = g := hs₂
    rw [← hgs, r344_affine, r344_coboundary_add, hs, add_zero, ← h₀, r344_affine]

/-- EVERY FIBER HAS THE KERNEL'S SIZE. -/
theorem r344_card_fiber {M : ℕ} [NeZero M]
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M)
    (B : (Fin 4 → ZMod M) → Fin 4 → ZMod M)
    (g₀ : (Fin 4 → ZMod M) → ZMod M) (h₀ : r343_gauge A g₀ = B) :
    (Finset.univ.filter (fun g => r343_gauge A g = B)).card
      = (r344_kernel (M := M)).card := by
  rw [r344_fiber_eq_image A B g₀ h₀, Finset.card_image_of_injOn]
  intro s _ s' _ heq
  exact add_left_cancel heq

/-- THE FIBERS PARTITION THE GROUP. -/
theorem r344_group_partition {M : ℕ} [NeZero M]
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) :
    (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M))
      = (r344_orbit A).biUnion
          (fun B => Finset.univ.filter (fun g => r343_gauge A g = B)) := by
  ext g
  simp only [Finset.mem_biUnion, r344_orbit, Finset.mem_image,
             Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun _ => ⟨r343_gauge A g, ⟨g, rfl⟩, rfl⟩, fun _ => trivial⟩

/-- ORBIT-STABILIZER (THE NAMED CARD). -/
theorem r344_orbit_stabilizer {M : ℕ} [NeZero M]
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) :
    (r344_orbit A).card * (r344_kernel (M := M)).card
      = Fintype.card ((Fin 4 → ZMod M) → ZMod M) := by
  have hdisj : ((r344_orbit A : Set ((Fin 4 → ZMod M) → Fin 4 → ZMod M)).PairwiseDisjoint
      (fun B => Finset.univ.filter (fun g => r343_gauge A g = B))) := by
    intro B₁ _ B₂ _ hne
    refine Finset.disjoint_left.mpr fun g hg₁ hg₂ => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg₁ hg₂
    exact hne (hg₁.symm.trans hg₂)
  have hfib : ∀ B ∈ r344_orbit A,
      (Finset.univ.filter (fun g => r343_gauge A g = B)).card
        = (r344_kernel (M := M)).card := by
    intro B hB
    simp only [r344_orbit, Finset.mem_image, Finset.mem_univ, true_and] at hB
    obtain ⟨g₀, hg₀⟩ := hB
    exact r344_card_fiber A B g₀ hg₀
  symm
  rw [← Finset.card_univ (α := (Fin 4 → ZMod M) → ZMod M),
      r344_group_partition A, Finset.card_biUnion hdisj]
  calc ∑ B ∈ r344_orbit A,
          (Finset.univ.filter (fun g => r343_gauge A g = B)).card
      = ∑ _B ∈ r344_orbit A, (r344_kernel (M := M)).card := Finset.sum_congr rfl hfib
    _ = (r344_orbit A).card * (r344_kernel (M := M)).card := by
        rw [Finset.sum_const, smul_eq_mul]

/-! ### 3. The true toll: the orbit bills at the orbit count -/

/-- THE ORBIT TOLL: summing the invariant action over the orbit bills at the orbit count. -/
theorem r344_orbit_toll {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) :
    ∑ B ∈ r344_orbit A, r343_faceEnergy φ B
      = (r344_orbit A).card • r343_faceEnergy φ A := by
  have hE : ∀ B ∈ r344_orbit A,
      r343_faceEnergy φ B = r343_faceEnergy φ A := by
    intro B hB
    simp only [r344_orbit, Finset.mem_image, Finset.mem_univ, true_and] at hB
    obtain ⟨g, hg⟩ := hB
    rw [← hg]
    exact r343_faceEnergy_gauge φ A g
  rw [Finset.sum_congr rfl hE, Finset.sum_const]

/-- THE HONEST SLACK CUT: the whole-group toll of R343 counts each distinct
state exactly kernel-many times. -/
theorem r344_toll_slack {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) :
    ∑ g : (Fin 4 → ZMod M) → ZMod M, r343_faceEnergy φ (r343_gauge A g)
      = (r344_kernel (M := M)).card • ∑ B ∈ r344_orbit A, r343_faceEnergy φ B := by
  rw [r343_gauge_toll φ A, r344_orbit_toll φ A, ← r344_orbit_stabilizer A,
      nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_mul]
  ring

end PlaquetteStabilizer
end
