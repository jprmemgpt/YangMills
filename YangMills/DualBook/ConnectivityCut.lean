/-
  R345 — THE CONNECTIVITY CUT
  (THE FOURTEENTH INFINITE-VOLUME STONE).

  1. ELEMENTARY LAW & WALK (§0–§1): `r345_step`, `r345_walk`,
     `r345_walk_zero`, `r345_walk_succ`, `r345_walk_inv`.
  2. RING SURJECTIVITY (§2): `r345_line_surj`.
  3. CONNECTEDNESS CUT (§3): `r345_update_inv`, `r345_connected`.
  4. EXACT KERNEL (§4): `r345_kernel_sub_constants`, `r345_stab_is_const`,
     `r345_kernel_eq`, `r345_kernel_card`.
  5. REDUCED COUNT (§5): `r345_orbit_reduced`, `r345_toll_reduced`.

  Baseline: d428d18 (R344 PlaquetteStabilizer green, 159/159, 0 warnings,
  20/20 notary clean). Target: 160/160.
-/

import YangMills.DualBook.PlaquetteStabilizer

noncomputable section
open scoped Classical
namespace ConnectivityCut
open NonabelianWilson TimeReflection WilsonChannel OSAssembly MixedPlane VolumeUniform
open CylinderConsistency CylinderZMod CylinderFraction CylinderPushforward CylinderState
open CylinderFamily CylinderWeight CylinderFlow CylinderSemigroup PlaquetteFlow PlaquetteAction
open PlaquetteStabilizer

/-! ### 0. The elementary law: a kernel field agrees across every step -/

/-- THE ELEMENTARY LAW: a field in the coboundary's kernel agrees with
itself across every unit shift. -/
theorem r345_step {M : ℕ} [NeZero M] {g : (Fin 4 → ZMod M) → ZMod M}
    (hg : r344_coboundary g = 0) (x : Fin 4 → ZMod M) (μ : Fin 4) :
    g x = g (r343_shift x μ) := by
  have h := congrFun hg x
  have h1 := congrFun h μ
  simp only [r344_coboundary, r343_gauge, Pi.zero_apply, zero_add] at h1
  exact eq_of_sub_eq_zero h1

/-! ### 1. The walk: unit shifts carry the value unchanged -/

/-- THE WALK: `n` unit shifts of `x` in direction `μ`. -/
def r345_walk {M : ℕ} [NeZero M] (x : Fin 4 → ZMod M) (μ : Fin 4) (n : ℕ) :
    Fin 4 → ZMod M :=
  fun k => if k = μ then x μ + (n : ZMod M) else x k

/-- ZERO STEPS STAND STILL. -/
theorem r345_walk_zero {M : ℕ} [NeZero M] (x : Fin 4 → ZMod M) (μ : Fin 4) :
    r345_walk x μ 0 = x := by
  funext k
  by_cases h : k = μ
  · simp [r345_walk, h]
  · simp [r345_walk, h]

/-- THE WALK IS UNIT STEPS. -/
theorem r345_walk_succ {M : ℕ} [NeZero M] (x : Fin 4 → ZMod M) (μ : Fin 4)
    (n : ℕ) :
    r345_walk x μ (n + 1) = r343_shift (r345_walk x μ n) μ := by
  funext k
  by_cases h : k = μ
  · simp [r345_walk, r343_shift, h, Nat.cast_succ, add_assoc]
  · simp [r345_walk, r343_shift, h]

/-- THE WALK CARRIES THE VALUE. -/
theorem r345_walk_inv {M : ℕ} [NeZero M] {g : (Fin 4 → ZMod M) → ZMod M}
    (hstep : ∀ x : Fin 4 → ZMod M, ∀ μ : Fin 4, g x = g (r343_shift x μ))
    (x : Fin 4 → ZMod M) (μ : Fin 4) (n : ℕ) :
    g x = g (r345_walk x μ n) := by
  induction n with
  | zero => rw [r345_walk_zero]
  | succ m ih =>
      rw [r345_walk_succ]
      exact ih.trans (hstep (r345_walk x μ m) μ)

/-! ### 2. The line closes: the walk's road covers the whole ring -/

/-- THE ROAD COVERS THE RING (§2's engine). -/
theorem r345_line_surj {M : ℕ} [NeZero M] (a : ZMod M) :
    Function.Surjective
      (fun n : Fin M => a + ((n.val : ℕ) : ZMod M)) := by
  intro b
  refine ⟨⟨(b - a).val, ZMod.val_lt (b - a)⟩, ?_⟩
  simp only [ZMod.natCast_zmod_val, add_sub_cancel]

/-! ### 3. The cut: connectedness -/

/-- ONE COORDINATE AT A TIME. -/
theorem r345_update_inv {M : ℕ} [NeZero M] {g : (Fin 4 → ZMod M) → ZMod M}
    (hstep : ∀ x : Fin 4 → ZMod M, ∀ μ : Fin 4, g x = g (r343_shift x μ))
    (x : Fin 4 → ZMod M) (i : Fin 4) (z : ZMod M) :
    g x = g (Function.update x i z) := by
  obtain ⟨n, hn⟩ := r345_line_surj (x i) z
  have hwalk : g x = g (r345_walk x i n.val) :=
    r345_walk_inv hstep x i n.val
  have heq : r345_walk x i n.val = Function.update x i z := by
    funext k
    by_cases h : k = i
    · subst h
      simp [r345_walk, hn]
    · simp [r345_walk, h]
  rw [hwalk, heq]

/-- THE CUT (§3's NAMED CARD): any two addresses of the four-torus are joined
by four single-coordinate updates. -/
theorem r345_connected {M : ℕ} [NeZero M] {g : (Fin 4 → ZMod M) → ZMod M}
    (hstep : ∀ x : Fin 4 → ZMod M, ∀ μ : Fin 4, g x = g (r343_shift x μ))
    (x y : Fin 4 → ZMod M) : g x = g y := by
  have h0 : g x = g (Function.update x 0 (y 0)) :=
    r345_update_inv hstep x 0 (y 0)
  have h1 : g (Function.update x 0 (y 0)) =
      g (Function.update (Function.update x 0 (y 0)) 1 (y 1)) :=
    r345_update_inv hstep _ 1 (y 1)
  have h2 : g (Function.update (Function.update x 0 (y 0)) 1 (y 1)) =
      g (Function.update (Function.update (Function.update x 0 (y 0)) 1 (y 1)) 2 (y 2)) :=
    r345_update_inv hstep _ 2 (y 2)
  have h3 : g (Function.update (Function.update (Function.update x 0 (y 0)) 1 (y 1)) 2 (y 2)) =
      g (Function.update (Function.update (Function.update (Function.update x 0 (y 0)) 1 (y 1)) 2 (y 2)) 3 (y 3)) :=
    r345_update_inv hstep _ 3 (y 3)
  have hy : (Function.update (Function.update (Function.update
        (Function.update x 0 (y 0)) 1 (y 1)) 2 (y 2)) 3 (y 3)) = y := by
    funext k
    fin_cases k <;> simp [Function.update]
  calc g x = g (Function.update x 0 (y 0)) := h0
    _ = g (Function.update (Function.update x 0 (y 0)) 1 (y 1)) := h1
    _ = g (Function.update (Function.update (Function.update x 0 (y 0)) 1 (y 1)) 2 (y 2)) := h2
    _ = g (Function.update (Function.update (Function.update (Function.update x 0 (y 0)) 1 (y 1)) 2 (y 2)) 3 (y 3)) := h3
    _ = g y := by rw [hy]

/-! ### 4. The kernel equality: the stabilizer is EXACTLY the constants -/

/-- THE CUT AT THE KERNEL: a field in the coboundary's kernel is constant. -/
theorem r345_kernel_sub_constants {M : ℕ} [NeZero M]
    {g : (Fin 4 → ZMod M) → ZMod M} (hg : r344_coboundary g = 0) :
    g = fun _ => g 0 := by
  funext x
  exact (r345_connected (r345_step hg) 0 x).symm

/-- THE STABILIZER IS THE CONSTANTS. -/
theorem r345_stab_is_const {M : ℕ} [NeZero M]
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (g : (Fin 4 → ZMod M) → ZMod M)
    (hg : r343_gauge A g = A) : g = fun _ => g 0 :=
  r345_kernel_sub_constants ((r344_stab_kernel A g).mp hg)

/-- THE KERNEL EQUALITY: as a Finset, the kernel is the image of the constants. -/
theorem r345_kernel_eq {M : ℕ} [NeZero M] :
    r344_kernel (M := M) = Finset.univ.image
      (fun c => (fun _ => c : (Fin 4 → ZMod M) → ZMod M)) := by
  ext g
  simp only [r344_kernel, Finset.mem_filter, Finset.mem_univ, true_and,
             Finset.mem_image]
  constructor
  · intro hg
    exact ⟨g 0, (r345_kernel_sub_constants hg).symm⟩
  · intro ⟨c, hcm⟩
    rw [← hcm]
    exact r344_const_coboundary c

/-- THE KERNEL'S EXACT SIZE: M. -/
theorem r345_kernel_card {M : ℕ} [NeZero M] : (r344_kernel (M := M)).card = M := by
  have hinj : Function.Injective
      (fun c => (fun _ => c : (Fin 4 → ZMod M) → ZMod M)) := by
    intro c₁ c₂ h
    exact congrArg (fun f => f (fun _ => (0 : ZMod M))) h
  rw [r345_kernel_eq, Finset.card_image_of_injective _ hinj,
      Finset.card_univ, ZMod.card]

/-! ### 5. The reduced count: the gauge class bills |G|/M -/

/-- EVERY GAUGE CLASS BILLS `card G / M`. -/
theorem r345_orbit_reduced {M : ℕ} [NeZero M]
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) :
    (r344_orbit A).card * M = Fintype.card ((Fin 4 → ZMod M) → ZMod M) := by
  have h := r344_orbit_stabilizer A
  rw [r345_kernel_card] at h
  exact h

/-- THE REDUCED TOLL: the whole-group sum is exactly `M` copies of the orbit sum. -/
theorem r345_toll_reduced {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) :
    ∑ g : (Fin 4 → ZMod M) → ZMod M, r343_faceEnergy φ (r343_gauge A g)
      = M • ∑ B ∈ r344_orbit A, r343_faceEnergy φ B := by
  rw [r344_toll_slack φ A, r345_kernel_card]

end ConnectivityCut
end
