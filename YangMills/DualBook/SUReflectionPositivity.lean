import YangMills.DualBook.SUWilsonMeasure

/-! # Step 2b: 4D SU(N) Wilson Expectation & Time-Reflection Θ -/

namespace YangMills.DualBook

open MeasureTheory Matrix
open scoped Pointwise Matrix

/-- Normalized 4D `SU(N)` Wilson expectation `⟨F⟩_{L,N,β}`. -/
noncomputable def suExpect {L N : ℕ} [NeZero L] (β : ℝ) (F : SUCfg L N → ℝ) : ℝ :=
  (suPartition L N β)⁻¹ * ∫ U, F U * suBoltzmann (L := L) (N := N) β U ∂(suHaarProd L N)

theorem suExpect_one {L N : ℕ} [NeZero L] (β : ℝ) :
    suExpect (L := L) (N := N) β (fun _ => 1) = 1 := by
  unfold suExpect suPartition
  simp only [one_mul]
  exact inv_mul_cancel₀ (ne_of_gt (suPartition_pos L N β))

theorem suExpect_nonneg {L N : ℕ} [NeZero L] (β : ℝ) {F : SUCfg L N → ℝ}
    (hF : ∀ U, 0 ≤ F U) :
    0 ≤ suExpect (L := L) (N := N) β F := by
  unfold suExpect
  refine mul_nonneg (inv_nonneg.mpr (le_of_lt (suPartition_pos L N β))) ?_
  exact integral_nonneg (fun U => mul_nonneg (hF U) (le_of_lt (suBoltzmann_pos β U)))

/-- Reflect the time coordinate `x 0 ↦ -(x 0) - 1` on `(ZMod L)^4` (across the `t = 0 / t = -1` plane). -/
def reflectSite {L : ℕ} (x : Fin 4 → ZMod L) : Fin 4 → ZMod L :=
  Function.update x 0 (-(x 0) - 1)

theorem reflectSite_involutive {L : ℕ} (x : Fin 4 → ZMod L) :
    reflectSite (reflectSite x) = x := by
  ext μ
  by_cases h : μ = 0
  · subst h
    simp [reflectSite]
  · simp [reflectSite, h]

/-- Reflect an edge `(x, μ)`: spatial links reflect by site; time links (`μ = 0`) also reverse orientation. -/
def reflectEdge {L : ℕ} (e : Edge L) : Edge L :=
  if e.2 = 0 then
    (Function.update e.1 0 (-(e.1 0) - 2), 0)
  else
    (reflectSite e.1, e.2)

theorem reflectEdge_involutive {L : ℕ} (e : Edge L) :
    reflectEdge (reflectEdge e) = e := by
  rcases e with ⟨x, μ⟩
  by_cases h : μ = 0
  · subst h
    simp only [reflectEdge, ↓reduceIte, Prod.mk.injEq, and_true]
    ext ν
    by_cases hν : ν = 0
    · subst hν; simp
    · simp [hν]
  · simp only [reflectEdge, h, ↓reduceIte, Prod.mk.injEq, and_true]
    exact reflectSite_involutive x

/-- Time-reflection `Θ` on `SU(N)` link configurations: reverses time-directed links (`U ↦ U⁻¹`). -/
def suReflect {L N : ℕ} (U : SUCfg L N) : SUCfg L N :=
  fun e => if e.2 = 0 then (U (reflectEdge e))⁻¹ else U (reflectEdge e)

theorem reflectEdge_snd {L : ℕ} (e : Edge L) : (reflectEdge e).2 = e.2 := by
  unfold reflectEdge
  split_ifs with h <;> simp [h]

theorem suReflect_involutive {L N : ℕ} (U : SUCfg L N) :
    suReflect (suReflect U) = U := by
  funext e
  simp only [suReflect, reflectEdge_snd, reflectEdge_involutive]
  split_ifs <;> simp

/-- Inversion `U ↦ U⁻¹` preserves normalized Haar measure on compact `SU(N)`. -/
theorem sunHaar_inv_measurePreserving (N : ℕ) :
    MeasurePreserving (fun U : SUN N => U⁻¹) (sunHaar N) (sunHaar N) := by
  have : (sunHaar N).IsHaarMeasure := Measure.isHaarMeasure_haarMeasure (sunUnivPC N)
  have : (sunHaar N).IsMulRightInvariant := by
    constructor
    intro g
    let ν : Measure (SUN N) := Measure.map (· * g) (sunHaar N)
    have hcont : Continuous (fun x : SUN N => x * g) := continuous_mul_const g
    have hleft : ν.IsMulLeftInvariant := by
      constructor
      intro h
      change Measure.map (h * ·) (Measure.map (· * g) (sunHaar N)) = Measure.map (· * g) (sunHaar N)
      rw [Measure.map_map (continuous_const_mul h).measurable hcont.measurable]
      have hcomp : ((fun x : SUN N => h * x) ∘ (fun x => x * g)) =
          ((fun x => x * g) ∘ (fun x => h * x)) := by
        funext x; exact (mul_assoc h x g).symm
      rw [hcomp, ← Measure.map_map hcont.measurable (continuous_const_mul h).measurable,
        map_mul_left_eq_self]
    have hprob : IsProbabilityMeasure ν := by
      constructor
      rw [Measure.map_apply hcont.measurable MeasurableSet.univ]
      simp
    have hopen : ν.IsOpenPosMeasure := by
      constructor
      intro U hU hne
      rw [Measure.map_apply hcont.measurable hU.measurableSet]
      refine (hU.preimage hcont).measure_ne_zero (sunHaar N) ?_
      rcases hne with ⟨y, hy⟩
      exact ⟨y * g⁻¹, by simpa [mul_assoc] using hy⟩
    have hhaar : ν.IsHaarMeasure := { toIsMulLeftInvariant := hleft }
    have huniq := Measure.haarMeasure_unique ν (sunUnivPC N)
    have huniv : ν (sunUnivPC N : Set (SUN N)) = 1 := by
      change ν Set.univ = 1
      exact measure_univ
    rw [huniv, one_smul] at huniq
    exact huniq
  have hinv : (sunHaar N).inv = sunHaar N := by
    have huniq := Measure.haarMeasure_unique (sunHaar N).inv (sunUnivPC N)
    have huniv : (sunHaar N).inv (sunUnivPC N : Set (SUN N)) = 1 := by
      have hset : (sunUnivPC N : Set (SUN N))⁻¹ = Set.univ := by simp [sunUnivPC]
      rw [Measure.inv_apply, hset, measure_univ]
    rw [huniv, one_smul] at huniq
    exact huniq
  have : (sunHaar N).IsInvInvariant := ⟨hinv⟩
  exact Measure.measurePreserving_inv (sunHaar N)

/-- Edge reflection as an equivalence `Edge L ≃ Edge L`. -/
def reflectEdgeEquiv (L : ℕ) : Edge L ≃ Edge L where
  toFun := reflectEdge
  invFun := reflectEdge
  left_inv := reflectEdge_involutive
  right_inv := reflectEdge_involutive

/-- Time-reflection `Θ` preserves the 4D `SU(N)` product Haar measure `suHaarProd L N`. -/
theorem suReflect_measurePreserving (L N : ℕ) [NeZero L] :
    MeasurePreserving (suReflect (L := L) (N := N)) (suHaarProd L N) (suHaarProd L N) := by
  let perm : SUCfg L N → SUCfg L N := fun U e => U (reflectEdge e)
  let flip : SUCfg L N → SUCfg L N := fun U e => if e.2 = 0 then (U e)⁻¹ else U e
  have hcomp : suReflect (L := L) (N := N) = flip ∘ perm := by
    funext U e
    rfl
  rw [hcomp]
  have hperm : MeasurePreserving perm (suHaarProd L N) (suHaarProd L N) := by
    unfold suHaarProd
    convert MeasureTheory.measurePreserving_piCongrLeft
      (fun _ : Edge L => sunHaar N) (reflectEdgeEquiv L) using 1
    funext U e
    have h := Equiv.piCongrLeft_apply_apply (fun _ : Edge L => SUN N) (reflectEdgeEquiv L) U (reflectEdge e)
    simpa [perm, MeasurableEquiv.piCongrLeft, reflectEdgeEquiv, reflectEdge_involutive] using h.symm
  have hflip : MeasurePreserving flip (suHaarProd L N) (suHaarProd L N) := by
    unfold suHaarProd
    have hcoord : ∀ e : Edge L,
        MeasurePreserving (fun u : SUN N => if e.2 = 0 then u⁻¹ else u) (sunHaar N) (sunHaar N) := by
      intro e
      by_cases h : e.2 = 0
      · simpa [h] using sunHaar_inv_measurePreserving N
      · simp only [h, ↓reduceIte]
        exact MeasurePreserving.id (sunHaar N)
    simpa [flip] using
      (MeasureTheory.measurePreserving_pi (fun _ : Edge L => sunHaar N)
        (fun _ : Edge L => sunHaar N) hcoord)
  exact hflip.comp hperm

/-- Time-reflection `Θ` as a `MeasurableEquiv` on `SUCfg L N`. -/
noncomputable def suReflectMeasurableEquiv (L N : ℕ) [NeZero L] :
    SUCfg L N ≃ᵐ SUCfg L N where
  toFun := suReflect
  invFun := suReflect
  left_inv := suReflect_involutive
  right_inv := suReflect_involutive
  measurable_toFun := (suReflect_measurePreserving L N).measurable
  measurable_invFun := (suReflect_measurePreserving L N).measurable

/-- Change of variables under time-reflection `Θ` for `suHaarProd L N`. -/
theorem suHaarProd_integral_reflect {L N : ℕ} [NeZero L] (f : SUCfg L N → ℝ) :
    ∫ U, f (suReflect U) ∂(suHaarProd L N) = ∫ U, f U ∂(suHaarProd L N) :=
  (suReflect_measurePreserving L N).integral_comp'
    (f := suReflectMeasurableEquiv L N) (g := f)




/-- Helper: for any `u ∈ SU(N)`, `(u⁻¹ : Matrix)` is the conjugate transpose `uᴴ`. -/
private theorem sun_inv_val_eq_conjTranspose {N : ℕ} (u : SUN N) :
    ((u⁻¹ : SUN N).1.1) = (u.1.1)ᴴ := by
  have hu : u.1.1 ∈ Matrix.unitaryGroup (Fin N) ℂ := u.1.2
  have hmul : (u.1.1)ᴴ * u.1.1 = 1 := (Matrix.mem_unitaryGroup_iff'.mp hu)
  have hinv : ((u⁻¹ : SUN N).1.1) * u.1.1 = 1 := by simp
  have hmul' : u.1.1 * (u.1.1)ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hu
  calc ((u⁻¹ : SUN N).1.1)
      = ((u⁻¹ : SUN N).1.1) * 1 := (Matrix.mul_one _).symm
    _ = ((u⁻¹ : SUN N).1.1) * (u.1.1 * (u.1.1)ᴴ) := by rw [hmul']
    _ = (((u⁻¹ : SUN N).1.1) * u.1.1) * (u.1.1)ᴴ := (Matrix.mul_assoc _ _ _).symm
    _ = 1 * (u.1.1)ᴴ := by rw [hinv]
    _ = (u.1.1)ᴴ := Matrix.one_mul _

/-- Helper: `Re Tr (Aᴴ) = Re Tr A`. -/
private theorem trace_conjTranspose_re {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    Aᴴ.trace.re = A.trace.re := by
  rw [Matrix.trace_conjTranspose]
  simp

/-- Reflection of a spatial plaquette (`μ ≠ 0`, `ν ≠ 0`) shifts the base site by `reflectSite`. -/
theorem suPlaq_reflect_spatial {L N : ℕ} [NeZero L] (U : SUCfg L N)
    (x : Fin 4 → ZMod L) {μ ν : Fin 4} (hμ : μ ≠ 0) (hν : ν ≠ 0) :
    NonabelianWilson.plaq (suToLinks (suReflect U)).1 (suToLinks (suReflect U)).2 x μ ν =
      NonabelianWilson.plaq (suToLinks U).1 (suToLinks U).2 (reflectSite x) μ ν := by
  have hshift : ∀ (α : Fin 4), α ≠ 0 →
      reflectSite (NonabelianWilson.shift x α) = NonabelianWilson.shift (reflectSite x) α := by
    intro α hα
    ext β
    by_cases hβ : β = 0
    · subst hβ
      simp [reflectSite, NonabelianWilson.shift, hα.symm]
    · simp [reflectSite, NonabelianWilson.shift, hβ, hα]
  simp only [NonabelianWilson.plaq, suToLinks, suReflect, reflectEdge, hμ, hν, ↓reduceIte,
    hshift μ hμ, hshift ν hν]

/-- Reflection of a timelike plaquette (`μ = 0`, `ν ≠ 0`) preserves `Re Tr`. -/
theorem suPlaq_reflect_timelike_re {L N : ℕ} [NeZero L] (U : SUCfg L N)
    (x : Fin 4 → ZMod L) {ν : Fin 4} (hν : ν ≠ 0) :
    (NonabelianWilson.plaq (suToLinks (suReflect U)).1 (suToLinks (suReflect U)).2 x 0 ν).trace.re =
      (NonabelianWilson.plaq (suToLinks U).1 (suToLinks U).2
        (Function.update x 0 (-(x 0) - 2)) 0 ν).trace.re := by
  let x' : Fin 4 → ZMod L := Function.update x 0 (-(x 0) - 2)
  have hx0 : reflectSite (NonabelianWilson.shift x 0) = x' := by
    ext β
    by_cases hβ : β = 0
    · subst hβ; simp [reflectSite, NonabelianWilson.shift, x']; ring
    · simp [reflectSite, NonabelianWilson.shift, x', hβ]
  have hx1 : reflectSite x = NonabelianWilson.shift x' 0 := by
    ext β
    by_cases hβ : β = 0
    · subst hβ; simp [reflectSite, NonabelianWilson.shift, x']; ring
    · simp [reflectSite, NonabelianWilson.shift, x', hβ]
  have hx2 : Function.update (NonabelianWilson.shift x ν) 0
      (-(NonabelianWilson.shift x ν 0) - 2) = NonabelianWilson.shift x' ν := by
    ext β
    by_cases hβ : β = 0
    · subst hβ; simp [NonabelianWilson.shift, x', hν.symm]
    · simp [NonabelianWilson.shift, x', hβ, hν]
  let A : SUN N := U (x', 0)
  let B : SUN N := U (NonabelianWilson.shift x' 0, ν)
  let C : SUN N := U (NonabelianWilson.shift x' ν, 0)
  let D : SUN N := U (x', ν)
  have hL : NonabelianWilson.plaq (suToLinks (suReflect U)).1 (suToLinks (suReflect U)).2 x 0 ν =
      (A⁻¹).1.1 * D.1.1 * C.1.1 * (B⁻¹).1.1 := by
    simp only [NonabelianWilson.plaq, suToLinks, suReflect, reflectEdge, hν, ↓reduceIte,
      inv_inv, hx0, hx1, hx2, A, B, C, D, x']
  have hR : NonabelianWilson.plaq (suToLinks U).1 (suToLinks U).2 x' 0 ν =
      A.1.1 * B.1.1 * (C⁻¹).1.1 * (D⁻¹).1.1 := by
    simp only [NonabelianWilson.plaq, suToLinks, A, B, C, D]
  rw [hL, hR]
  have hinv_eq : ((A.1.1 * B.1.1 * (C⁻¹).1.1 * (D⁻¹).1.1)ᴴ) =
      D.1.1 * C.1.1 * (B⁻¹).1.1 * (A⁻¹).1.1 := by
    simp only [Matrix.conjTranspose_mul, ← sun_inv_val_eq_conjTranspose, inv_inv, Matrix.mul_assoc]
  rw [← trace_conjTranspose_re (A.1.1 * B.1.1 * (C⁻¹).1.1 * (D⁻¹).1.1), hinv_eq]
  rw [Matrix.mul_assoc (A⁻¹).1.1, Matrix.mul_assoc (A⁻¹).1.1,
    Matrix.trace_mul_comm (A⁻¹).1.1]

/-- The 4D `SU(N)` Wilson action is invariant under time-reflection `Θ`. -/
theorem suAction_reflect {L N : ℕ} [NeZero L] (β : ℝ) (U : SUCfg L N) :
    suAction β (suReflect U) = suAction β U := by
  simp only [suAction, NonabelianWilson.action]
  refine congrArg (β * ·) ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  rcases p with ⟨μ, ν⟩
  have hlt : μ < ν := (Finset.mem_filter.mp hp).2
  have hν : ν ≠ 0 := by
    intro h0
    rw [h0] at hlt
    exact Fin.not_lt_zero μ hlt
  by_cases hμ : μ = 0
  · subst hμ
    let e : (Fin 4 → ZMod L) ≃ (Fin 4 → ZMod L) :=
      { toFun := fun x => Function.update x 0 (-(x 0) - 2)
        invFun := fun x => Function.update x 0 (-(x 0) - 2)
        left_inv := fun x => by ext β; by_cases h : β = 0 <;> simp [h]
        right_inv := fun x => by ext β; by_cases h : β = 0 <;> simp [h] }
    refine Fintype.sum_equiv e _ _ fun x => ?_
    simp only [e, Equiv.coe_fn_mk, suPlaq_reflect_timelike_re U x hν]
  · let e : (Fin 4 → ZMod L) ≃ (Fin 4 → ZMod L) :=
      { toFun := reflectSite
        invFun := reflectSite
        left_inv := reflectSite_involutive
        right_inv := reflectSite_involutive }
    refine Fintype.sum_equiv e _ _ fun x => ?_
    simp only [e, Equiv.coe_fn_mk, suPlaq_reflect_spatial U x hμ hν]

/-- The 4D `SU(N)` Wilson Boltzmann weight is invariant under time-reflection `Θ`. -/
theorem suBoltzmann_reflect {L N : ℕ} [NeZero L] (β : ℝ) (U : SUCfg L N) :
    suBoltzmann β (suReflect U) = suBoltzmann β U := by
  simp only [suBoltzmann, suAction_reflect]

/-- The 4D `SU(N)` Wilson expectation is invariant under time-reflection `Θ`. -/
theorem suExpect_reflect {L N : ℕ} [NeZero L] (β : ℝ) (F : SUCfg L N → ℝ) :
    suExpect β (fun U => F (suReflect U)) = suExpect β F := by
  unfold suExpect
  congr 1
  calc ∫ U, F (suReflect U) * suBoltzmann β U ∂(suHaarProd L N)
      = ∫ U, F (suReflect U) * suBoltzmann β (suReflect U) ∂(suHaarProd L N) := by
          simp only [suBoltzmann_reflect]
    _ = ∫ U, F U * suBoltzmann β U ∂(suHaarProd L N) :=
          suHaarProd_integral_reflect (fun U => F U * suBoltzmann β U)


/-- Single plaquette contribution `N - Re Tr(U_p)` to the 4D `SU(N)` Wilson action. -/
noncomputable def suPlaqTerm {L N : ℕ} [NeZero L] (U : SUCfg L N)
    (x : Fin 4 → ZMod L) (p : Fin 4 × Fin 4) : ℝ :=
  (Fintype.card (Fin N) : ℝ) -
    (NonabelianWilson.plaq (suToLinks U).1 (suToLinks U).2 x p.1 p.2).trace.re

/-- Positive-half plaquette predicate on an even lattice `L = 2 * M`. -/
def isPosPlaq (M : ℕ) (x : Fin 4 → ZMod (2 * M)) (p : Fin 4 × Fin 4) : Prop :=
  if p.1 = 0 then (x 0).val + 1 < M else (x 0).val < M

/-- Negative-half plaquette predicate on an even lattice `L = 2 * M`. -/
def isNegPlaq (M : ℕ) (x : Fin 4 → ZMod (2 * M)) (p : Fin 4 × Fin 4) : Prop :=
  if p.1 = 0 then M ≤ (x 0).val ∧ (x 0).val + 1 < 2 * M else M ≤ (x 0).val

/-- Reflection-plane crossing plaquette predicate on an even lattice `L = 2 * M`. -/
def isCrossPlaq (M : ℕ) (x : Fin 4 → ZMod (2 * M)) (p : Fin 4 × Fin 4) : Prop :=
  p.1 = 0 ∧ ((x 0).val + 1 = M ∨ (x 0).val + 1 = 2 * M)

instance (M : ℕ) (x : Fin 4 → ZMod (2 * M)) (p : Fin 4 × Fin 4) :
    Decidable (isPosPlaq M x p) := by unfold isPosPlaq; infer_instance

instance (M : ℕ) (x : Fin 4 → ZMod (2 * M)) (p : Fin 4 × Fin 4) :
    Decidable (isNegPlaq M x p) := by unfold isNegPlaq; infer_instance

instance (M : ℕ) (x : Fin 4 → ZMod (2 * M)) (p : Fin 4 × Fin 4) :
    Decidable (isCrossPlaq M x p) := by unfold isCrossPlaq; infer_instance

/-- Positive-half Wilson action `S_+(U)` on `L = 2 * M`. -/
noncomputable def suActionPlus {M N : ℕ} [NeZero (2 * M)] (β : ℝ)
    (U : SUCfg (2 * M) N) : ℝ :=
  β * ∑ p ∈ NonabelianWilson.planes,
    ∑ x : (Fin 4 → ZMod (2 * M)), if isPosPlaq M x p then suPlaqTerm U x p else 0

/-- Crossing-plane Wilson action `S_cross(U)` on `L = 2 * M`. -/
noncomputable def suActionCross {M N : ℕ} [NeZero (2 * M)] (β : ℝ)
    (U : SUCfg (2 * M) N) : ℝ :=
  β * ∑ p ∈ NonabelianWilson.planes,
    ∑ x : (Fin 4 → ZMod (2 * M)), if isCrossPlaq M x p then suPlaqTerm U x p else 0

private theorem zmod_neg_sub_one_val {M : ℕ} [NeZero (2 * M)] (t : ZMod (2 * M)) :
    (-t - 1).val = 2 * M - 1 - t.val := by
  have hL : 0 < 2 * M := Nat.pos_of_ne_zero (NeZero.ne (2 * M))
  have ht : t.val < 2 * M := t.val_lt
  have hcast : ((2 * M - 1 - t.val : ℕ) : ZMod (2 * M)) = -t - 1 := by
    have h1 : (2 * M - 1 - t.val) + t.val + 1 = 2 * M := by omega
    have h2 : (((2 * M - 1 - t.val) + t.val + 1 : ℕ) : ZMod (2 * M)) = 0 := by
      rw [h1, ZMod.natCast_self]
    push_cast at h2
    rw [ZMod.natCast_zmod_val] at h2
    linear_combination h2
  rw [← hcast, ZMod.val_natCast_of_lt (by omega)]

private theorem zmod_neg_sub_two_val {M : ℕ} [NeZero (2 * M)] (t : ZMod (2 * M))
    (ht : t.val + 1 < 2 * M) :
    (-t - 2).val = 2 * M - 2 - t.val := by
  have hcast : ((2 * M - 2 - t.val : ℕ) : ZMod (2 * M)) = -t - 2 := by
    have h1 : (2 * M - 2 - t.val) + t.val + 2 = 2 * M := by omega
    have h2 : (((2 * M - 2 - t.val) + t.val + 2 : ℕ) : ZMod (2 * M)) = 0 := by
      rw [h1, ZMod.natCast_self]
    push_cast at h2
    rw [ZMod.natCast_zmod_val] at h2
    linear_combination h2
  rw [← hcast, ZMod.val_natCast_of_lt (by omega)]

/-- Even-lattice Wilson action decomposition: `S_W(U) = S_+(U) + S_+(Θ U) + S_cross(U)`. -/
theorem suAction_split {M N : ℕ} [NeZero (2 * M)] (β : ℝ) (U : SUCfg (2 * M) N) :
    suAction β U = suActionPlus β U + suActionPlus β (suReflect U) + suActionCross β U := by
  have hneg : suActionPlus β (suReflect U) =
      β * ∑ p ∈ NonabelianWilson.planes,
        ∑ x : (Fin 4 → ZMod (2 * M)), if isNegPlaq M x p then suPlaqTerm U x p else 0 := by
    unfold suActionPlus
    refine congrArg (β * ·) (Finset.sum_congr rfl fun p hp => ?_)
    rcases p with ⟨μ, ν⟩
    have hlt : μ < ν := (Finset.mem_filter.mp hp).2
    have hν : ν ≠ 0 := by
      intro h0; rw [h0] at hlt; exact Fin.not_lt_zero μ hlt
    by_cases hμ : μ = 0
    · subst hμ
      let e : (Fin 4 → ZMod (2 * M)) ≃ (Fin 4 → ZMod (2 * M)) :=
        { toFun := fun x => Function.update x 0 (-(x 0) - 2)
          invFun := fun x => Function.update x 0 (-(x 0) - 2)
          left_inv := fun x => by ext β; by_cases h : β = 0 <;> simp [h]
          right_inv := fun x => by ext β; by_cases h : β = 0 <;> simp [h] }
      refine Fintype.sum_equiv e _ _ fun x => ?_
      simp only [e, Equiv.coe_fn_mk, isPosPlaq, isNegPlaq, ↓reduceIte, Function.update_self]
      have hiff : (x 0).val + 1 < M ↔ M ≤ (-(x 0) - 2).val ∧ (-(x 0) - 2).val + 1 < 2 * M := by
        have hxlt := (x 0).val_lt
        by_cases h1 : (x 0).val + 1 < 2 * M
        · rw [zmod_neg_sub_two_val (x 0) h1]; omega
        · have hx_eq : (x 0).val = 2 * M - 1 := by omega
          have hval : (-(x 0) - 2).val = 2 * M - 1 := by
            have hcast : ((2 * M - 1 : ℕ) : ZMod (2 * M)) = x 0 := by
              rw [← hx_eq, ZMod.natCast_zmod_val]
            have hneg2 : -(x 0) - 2 = x 0 := by
              have hsub : (2 * M - 1 : ℕ) + 1 = 2 * M := by omega
              have h3 : (((2 * M - 1) + 1 : ℕ) : ZMod (2 * M)) = 0 := by
                rw [hsub, ZMod.natCast_self]
              push_cast at h3
              have hneg1 : ((2 * M - 1 : ℕ) : ZMod (2 * M)) = -1 := by linear_combination h3
              rw [← hcast, hneg1]; ring
            rw [hneg2, hx_eq]
          rw [hval]; omega
      simp only [hiff]
      split_ifs
      · simp only [suPlaqTerm, suPlaq_reflect_timelike_re U x hν]
      · rfl
    · let e : (Fin 4 → ZMod (2 * M)) ≃ (Fin 4 → ZMod (2 * M)) :=
        { toFun := reflectSite
          invFun := reflectSite
          left_inv := reflectSite_involutive
          right_inv := reflectSite_involutive }
      refine Fintype.sum_equiv e _ _ fun x => ?_
      simp only [e, Equiv.coe_fn_mk, isPosPlaq, isNegPlaq, hμ, ↓reduceIte, reflectSite,
        Function.update_self]
      have hiff : (x 0).val < M ↔ M ≤ (-(x 0) - 1).val := by
        rw [zmod_neg_sub_one_val]; have := (x 0).val_lt; omega
      simp only [hiff]
      split_ifs
      · simp only [suPlaqTerm, suPlaq_reflect_spatial U x hμ hν, reflectSite]
      · rfl
  rw [hneg]
  unfold suAction NonabelianWilson.action suActionPlus suActionCross
  rw [← mul_add, ← mul_add]
  refine congrArg (β * ·) ?_
  rw [Finset.sum_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hxlt := (x 0).val_lt
  by_cases hμ : p.1 = 0
  · simp only [isPosPlaq, isNegPlaq, isCrossPlaq, hμ, ↓reduceIte, true_and, suPlaqTerm]
    split_ifs <;> first | (exfalso; omega) | ring
  · simp only [isPosPlaq, isNegPlaq, isCrossPlaq, hμ, ↓reduceIte, false_and, suPlaqTerm]
    split_ifs <;> first | (exfalso; omega) | ring


/-- Positive-half edge predicate on an even lattice `L = 2 * M`. -/
def isPosEdge (M : ℕ) (e : Edge (2 * M)) : Prop :=
  if e.2 = 0 then (e.1 0).val + 1 < M else (e.1 0).val < M

/-- Negative-half edge predicate on an even lattice `L = 2 * M`. -/
def isNegEdge (M : ℕ) (e : Edge (2 * M)) : Prop :=
  if e.2 = 0 then M ≤ (e.1 0).val ∧ (e.1 0).val + 1 < 2 * M else M ≤ (e.1 0).val

/-- Crossing-plane timelike edge predicate on an even lattice `L = 2 * M`. -/
def isCrossEdge (M : ℕ) (e : Edge (2 * M)) : Prop :=
  e.2 = 0 ∧ ((e.1 0).val + 1 = M ∨ (e.1 0).val + 1 = 2 * M)

instance (M : ℕ) (e : Edge (2 * M)) : Decidable (isPosEdge M e) := by
  unfold isPosEdge; infer_instance

instance (M : ℕ) (e : Edge (2 * M)) : Decidable (isNegEdge M e) := by
  unfold isNegEdge; infer_instance

instance (M : ℕ) (e : Edge (2 * M)) : Decidable (isCrossEdge M e) := by
  unfold isCrossEdge; infer_instance

/-- Time-reflection `reflectEdge` fixes every crossing timelike edge. -/
theorem reflectEdge_cross_fix {M : ℕ} [NeZero (2 * M)] {e : Edge (2 * M)}
    (he : isCrossEdge M e) : reflectEdge e = e := by
  rcases e with ⟨x, μ⟩
  rcases he with ⟨hμ, hval⟩
  subst hμ
  dsimp only at hval
  simp only [reflectEdge, ↓reduceIte, Prod.mk.injEq, and_true]
  ext β
  by_cases hβ : β = 0
  · subst hβ
    simp only [Function.update_self]
    rcases hval with hM | h2M
    · have h1 : ((M - 1 : ℕ) : ZMod (2 * M)) = x 0 := by
        have : (x 0).val = M - 1 := by omega
        rw [← this, ZMod.natCast_zmod_val]
      have h2 : (M - 1 : ℕ) + (M - 1) + 2 = 2 * M := by omega
      have h3 : (((M - 1) + (M - 1) + 2 : ℕ) : ZMod (2 * M)) = 0 := by
        rw [h2, ZMod.natCast_self]
      push_cast at h3
      rw [h1] at h3
      linear_combination -h3
    · have h1 : ((2 * M - 1 : ℕ) : ZMod (2 * M)) = x 0 := by
        have : (x 0).val = 2 * M - 1 := by omega
        rw [← this, ZMod.natCast_zmod_val]
      have h2 : (2 * M - 1 : ℕ) + 1 = 2 * M := by omega
      have h3 : (((2 * M - 1) + 1 : ℕ) : ZMod (2 * M)) = 0 := by
        rw [h2, ZMod.natCast_self]
      push_cast at h3
      rw [h1] at h3
      linear_combination -2 * h3
  · simp [hβ]

/-- Time-reflection `reflectEdge` maps positive-half edges bijectively to negative-half edges. -/
theorem reflectEdge_pos_iff_neg {M : ℕ} [NeZero (2 * M)] (e : Edge (2 * M)) :
    isPosEdge M (reflectEdge e) ↔ isNegEdge M e := by
  rcases e with ⟨x, μ⟩
  have hxlt := (x 0).val_lt
  by_cases hμ : μ = 0
  · subst hμ
    simp only [isPosEdge, isNegEdge, reflectEdge, ↓reduceIte, Function.update_self]
    by_cases h1 : (x 0).val + 1 < 2 * M
    · rw [zmod_neg_sub_two_val (x 0) h1]; omega
    · have hx_eq : (x 0).val = 2 * M - 1 := by omega
      have hfix : reflectEdge (x, (0 : Fin 4)) = (x, 0) :=
        reflectEdge_cross_fix ⟨rfl, Or.inr (by dsimp only; omega)⟩
      have h0 : (-(x 0) - 2) = x 0 := by
        have := congrArg (fun p : Edge (2 * M) => p.1 0) hfix
        simpa [reflectEdge] using this
      rw [h0, hx_eq]; omega
  · simp only [isPosEdge, isNegEdge, reflectEdge, reflectSite, hμ, ↓reduceIte,
      Function.update_self]
    rw [zmod_neg_sub_one_val (x 0)]
    omega


/-- An observable `G : SUCfg (2 * M) N → ℝ` is supported on the positive half-lattice `E_+`
if it depends only on link variables at edges satisfying `isPosEdge M`. -/
def SupportedOnPos (M : ℕ) {N : ℕ} (G : SUCfg (2 * M) N → ℝ) : Prop :=
  ∀ U V : SUCfg (2 * M) N, (∀ e, isPosEdge M e → U e = V e) → G U = G V

/-- Positive and negative half-edges are disjoint. -/
theorem isPosEdge_not_isNegEdge {M : ℕ} [NeZero (2 * M)] {e : Edge (2 * M)}
    (hpos : isPosEdge M e) : ¬ isNegEdge M e := by
  unfold isPosEdge isNegEdge at *
  split_ifs at * <;> omega

/-- Bare Haar reflection positivity: for any integrable `G` supported on `E_+`,
`∫ G(U) * G(Θ U) dμ = (∫ G(U) dμ) ^ 2 ≥ 0`. -/
theorem suHaarProd_integral_mul_reflect_eq_sq {M N : ℕ} [NeZero (2 * M)]
    {G : SUCfg (2 * M) N → ℝ} (hsupp : SupportedOnPos M G) :
    ∫ U, G U * G (suReflect U) ∂(suHaarProd (2 * M) N) =
      (∫ U, G U ∂(suHaarProd (2 * M) N)) ^ 2 := by
  let p : Edge (2 * M) → Prop := isPosEdge M
  let μp : Measure ({e : Edge (2 * M) // p e} → SUN N) :=
    Measure.pi (fun _ => sunHaar N)
  let μq : Measure ({e : Edge (2 * M) // ¬ p e} → SUN N) :=
    Measure.pi (fun _ => sunHaar N)
  let eSplit := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Edge (2 * M) => SUN N) p
  have hmp : MeasurePreserving eSplit (suHaarProd (2 * M) N) (μp.prod μq) := by
    unfold suHaarProd
    exact MeasureTheory.measurePreserving_piEquivPiSubtypeProd (fun _ : Edge (2 * M) => sunHaar N) p
  let G₁ : ({e : Edge (2 * M) // p e} → SUN N) → ℝ :=
    fun U₁ => G (eSplit.symm (U₁, fun _ => 1))
  let G₂ : ({e : Edge (2 * M) // ¬ p e} → SUN N) → ℝ :=
    fun U₂ => G (suReflect (eSplit.symm (fun _ => 1, U₂)))
  have hG₁ : ∀ U : SUCfg (2 * M) N, G U = G₁ (eSplit U).1 := by
    intro U
    apply hsupp
    intro e he
    simp [eSplit, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, p, he]
  have hG₂ : ∀ U : SUCfg (2 * M) N, G (suReflect U) = G₂ (eSplit U).2 := by
    intro U
    apply hsupp
    intro e he
    have hnotp : ¬ p (reflectEdge e) := by
      have hneg : isNegEdge M (reflectEdge e) := by
        rw [← reflectEdge_pos_iff_neg, reflectEdge_involutive]
        exact he
      intro hpos'
      exact isPosEdge_not_isNegEdge hpos' hneg
    have hval : U (reflectEdge e) = (eSplit.symm (fun _ => 1, (eSplit U).2)) (reflectEdge e) := by
      simp [eSplit, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hnotp]
    simp only [suReflect, hval]
  have hI : ∫ U, G U * G (suReflect U) ∂(suHaarProd (2 * M) N) =
      (∫ U₁, G₁ U₁ ∂μp) * (∫ U₂, G₂ U₂ ∂μq) := by
    simp_rw [hG₂, hG₁]
    rw [hmp.integral_comp' (f := eSplit) (g := fun z => G₁ z.1 * G₂ z.2)]
    exact MeasureTheory.integral_prod_mul G₁ G₂
  have hI₁ : ∫ U₁, G₁ U₁ ∂μp = ∫ U, G U ∂(suHaarProd (2 * M) N) := by
    simp_rw [hG₁]
    rw [hmp.integral_comp' (f := eSplit) (g := fun z => G₁ z.1)]
    have := MeasureTheory.integral_prod_mul (μ := μp) (ν := μq) G₁ (fun _ => (1 : ℝ))
    simpa [μq] using this.symm
  have hI₂ : ∫ U₂, G₂ U₂ ∂μq = ∫ U, G U ∂(suHaarProd (2 * M) N) := by
    rw [← suHaarProd_integral_reflect G]
    simp_rw [hG₂]
    rw [hmp.integral_comp' (f := eSplit) (g := fun z => G₂ z.2)]
    have := MeasureTheory.integral_prod_mul (μ := μp) (ν := μq) (fun _ => (1 : ℝ)) G₂
    simpa [μp] using this.symm
  rw [hI, hI₁, hI₂, sq]

/-- Bare Haar reflection positivity inequality: `0 ≤ ∫ G(U) * G(Θ U) dμ`. -/
theorem suHaarProd_integral_mul_reflect_nonneg {M N : ℕ} [NeZero (2 * M)]
    {G : SUCfg (2 * M) N → ℝ} (hsupp : SupportedOnPos M G) :
    0 ≤ ∫ U, G U * G (suReflect U) ∂(suHaarProd (2 * M) N) := by
  rw [suHaarProd_integral_mul_reflect_eq_sq hsupp]
  exact sq_nonneg _


/-- The positive-half Wilson action `suActionPlus β` depends only on edges in `E_+`. -/
theorem suActionPlus_supportedOnPos {M N : ℕ} [NeZero (2 * M)] (β : ℝ) :
    SupportedOnPos M (suActionPlus (M := M) (N := N) β) := by
  intro U V hUV
  unfold suActionPlus
  refine congrArg (β * ·) (Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun x _ => ?_)
  split_ifs with hpos
  · rcases p with ⟨μ, ν⟩
    have hlt : μ < ν := (Finset.mem_filter.mp hp).2
    have hν : ν ≠ 0 := by
      intro h0; rw [h0] at hlt; exact Fin.not_lt_zero μ hlt
    have hshift_time_ne : ∀ (y : Fin 4 → ZMod (2 * M)) (α : Fin 4), α ≠ 0 →
        NonabelianWilson.shift y α 0 = y 0 := by
      intro y α hα; simp [NonabelianWilson.shift, hα.symm]
    have h1 : U (x, μ) = V (x, μ) := hUV (x, μ) hpos
    have h4 : U (x, ν) = V (x, ν) := by
      apply hUV (x, ν)
      simp only [isPosEdge, hν, ↓reduceIte]
      by_cases hμ : μ = 0
      · simp only [isPosPlaq, hμ, ↓reduceIte] at hpos; omega
      · simp only [isPosPlaq, hμ, ↓reduceIte] at hpos; exact hpos
    have h2 : U (NonabelianWilson.shift x μ, ν) = V (NonabelianWilson.shift x μ, ν) := by
      apply hUV (NonabelianWilson.shift x μ, ν)
      simp only [isPosEdge, hν, ↓reduceIte]
      by_cases hμ : μ = 0
      · subst hμ
        simp only [isPosPlaq, ↓reduceIte] at hpos
        have hxlt := (x 0).val_lt
        have hval : (NonabelianWilson.shift x 0 0).val = (x 0).val + 1 := by
          simp only [NonabelianWilson.shift, ↓reduceIte]
          have hcast : (((x 0).val + 1 : ℕ) : ZMod (2 * M)) = x 0 + 1 := by
            push_cast; rw [ZMod.natCast_zmod_val]
          rw [← hcast, ZMod.val_natCast_of_lt (by omega)]
        rw [hval]; exact hpos
      · simp only [isPosPlaq, hμ, ↓reduceIte] at hpos
        rw [hshift_time_ne x μ hμ]; exact hpos
    have h3 : U (NonabelianWilson.shift x ν, μ) = V (NonabelianWilson.shift x ν, μ) := by
      apply hUV (NonabelianWilson.shift x ν, μ)
      simp only [isPosEdge, hshift_time_ne x ν hν]
      exact hpos
    simp only [suPlaqTerm, NonabelianWilson.plaq, suToLinks, h1, h2, h3, h4]
  · rfl


private theorem integrable_finset_sum_aux {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset β) (f : β → α → ℝ) (hf : ∀ b ∈ s, Integrable (f b) μ) :
    Integrable (fun a => ∑ b ∈ s, f b a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s hb ih =>
    simp only [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b s)).add
      (ih (fun c hc => hf c (Finset.mem_insert_of_mem hc)))

private theorem integral_finset_sum_aux {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset β) (f : β → α → ℝ) (hf : ∀ b ∈ s, Integrable (f b) μ) :
    ∫ a, ∑ b ∈ s, f b a ∂μ = ∑ b ∈ s, ∫ a, f b a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s hb ih =>
    simp only [Finset.sum_insert hb]
    rw [MeasureTheory.integral_add (hf b (Finset.mem_insert_self b s))
      (integrable_finset_sum_aux s f (fun c hc => hf c (Finset.mem_insert_of_mem hc)))]
    rw [ih (fun c hc => hf c (Finset.mem_insert_of_mem hc))]

private theorem continuous_finset_sum_aux {α β : Type*} [TopologicalSpace α]
    (s : Finset β) (f : β → α → ℝ) (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous (fun a => ∑ b ∈ s, f b a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert b s hb ih =>
    simp only [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b s)).add
      (ih (fun c hc => hf c (Finset.mem_insert_of_mem hc)))

private theorem continuous_finset_prod_aux {α β : Type*} [TopologicalSpace α]
    (s : Finset β) (f : β → α → ℝ) (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous (fun a => ∏ b ∈ s, f b a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert b s hb ih =>
    simp only [Finset.prod_insert hb]
    exact (hf b (Finset.mem_insert_self b s)).mul
      (ih (fun c hc => hf c (Finset.mem_insert_of_mem hc)))

/-- Power-kernel positivity: for any finite sum `K(x, y) = ∑ α, c α * φ α x * φ α y` with
`c α ≥ 0`, `∫ x, ∫ y, h x * h y * (K x y)^n dμ dμ ≥ 0`. -/
theorem integral_prod_mul_pow_kernel_nonneg {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (h : X → ℝ) (c : ι → ℝ) (hc : ∀ α, 0 ≤ c α) (φ : ι → X → ℝ) (n : ℕ)
    (h_int : ∀ (f : Fin n → ι), Integrable (fun x => h x * ∏ k, φ (f k) x) μ) :
    0 ≤ ∫ z : X × X, h z.1 * h z.2 * (∑ α : ι, c α * φ α z.1 * φ α z.2) ^ n ∂(μ.prod μ) := by
  have hpow : ∀ x y : X,
      h x * h y * (∑ α : ι, c α * φ α x * φ α y) ^ n =
        ∑ f : Fin n → ι, (∏ k : Fin n, c (f k)) *
          ((h x * ∏ k : Fin n, φ (f k) x) * (h y * ∏ k : Fin n, φ (f k) y)) := by
    intro x y
    rw [Fintype.sum_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [Finset.prod_mul_distrib]
    ring
  simp_rw [hpow]
  rw [integral_finset_sum_aux]
  · refine Finset.sum_nonneg fun f _ => ?_
    rw [MeasureTheory.integral_const_mul]
    refine mul_nonneg (Finset.prod_nonneg fun k _ => hc (f k)) ?_
    rw [MeasureTheory.integral_prod_mul (f := fun x => h x * ∏ k, φ (f k) x) (g := fun x => h x * ∏ k, φ (f k) x)]
    exact mul_self_nonneg _
  · intro f _
    refine Integrable.const_mul ?_ _
    exact (h_int f).mul_prod (h_int f)

/-- Exponential-kernel positivity (Osterwalder–Seiler): on a compact second-countable space `X`
with a Borel probability measure `μ`, any continuous `h : X → ℝ` and continuous positive-definite
kernel `K(x, y) = ∑ α, c α * φ α x * φ α y` (`c α ≥ 0`) satisfy
`∫ z : X × X, h z.1 * h z.2 * exp(K z.1 z.2) d(μ × μ) ≥ 0`. -/
theorem integral_prod_mul_exp_kernel_nonneg {X ι : Type*} [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [Fintype ι]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (h : X → ℝ) (hh : Continuous h)
    (c : ι → ℝ) (hc : ∀ α, 0 ≤ c α)
    (φ : ι → X → ℝ) (hφ : ∀ α, Continuous (φ α)) :
    0 ≤ ∫ z : X × X, h z.1 * h z.2 *
      Real.exp (∑ α : ι, c α * φ α z.1 * φ α z.2) ∂(μ.prod μ) := by
  let K : X × X → ℝ := fun z => ∑ α : ι, c α * φ α z.1 * φ α z.2
  have hK_cont : Continuous K := by
    refine continuous_finset_sum_aux _ _ fun α _ => ?_
    exact (continuous_const.mul ((hφ α).comp continuous_fst)).mul ((hφ α).comp continuous_snd)
  let F : ℕ → X × X → ℝ := fun N z =>
    ∑ n ∈ Finset.range N, h z.1 * h z.2 * (K z) ^ n / (Nat.factorial n : ℝ)
  have hF_nonneg : ∀ N : ℕ, 0 ≤ ∫ z : X × X, F N z ∂(μ.prod μ) := by
    intro N
    have hint_term : ∀ n ∈ Finset.range N,
        Integrable (fun z : X × X => h z.1 * h z.2 * (K z) ^ n / (Nat.factorial n : ℝ))
          (μ.prod μ) := by
      intro n _
      have hc' : Continuous (fun z : X × X => h z.1 * h z.2 * (K z) ^ n / (Nat.factorial n : ℝ)) :=
        (((hh.comp continuous_fst).mul (hh.comp continuous_snd)).mul (hK_cont.pow n)).div_const _
      exact hc'.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_finset_sum_aux _ _ hint_term]
    refine Finset.sum_nonneg fun n _ => ?_
    rw [MeasureTheory.integral_div]
    refine div_nonneg ?_ (Nat.cast_nonneg _)
    refine integral_prod_mul_pow_kernel_nonneg μ h c hc φ n (fun f => ?_)
    have hc' : Continuous (fun x => h x * ∏ k, φ (f k) x) :=
      hh.mul (continuous_finset_prod_aux _ _ fun k _ => hφ (f k))
    exact hc'.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨M_h, hM_h⟩ := isCompact_univ.exists_bound_of_continuousOn hh.continuousOn
  obtain ⟨M_K, hM_K⟩ := isCompact_univ.exists_bound_of_continuousOn hK_cont.continuousOn
  have hbound : ∀ (N : ℕ) (z : X × X),
      ‖F N z‖ ≤ (max M_h 0) ^ 2 * Real.exp (max M_K 0) := by
    intro N z
    calc ‖F N z‖
        ≤ ∑ n ∈ Finset.range N, ‖h z.1 * h z.2 * (K z) ^ n / (Nat.factorial n : ℝ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.range N, (max M_h 0) ^ 2 * (max M_K 0) ^ n / (Nat.factorial n : ℝ) := by
          refine Finset.sum_le_sum fun n _ => ?_
          rw [norm_div, norm_mul, norm_mul, norm_pow, Real.norm_of_nonneg (Nat.cast_nonneg _)]
          refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
          have h1 : ‖h z.1‖ ≤ max M_h 0 := le_trans (hM_h z.1 (Set.mem_univ _)) (le_max_left _ _)
          have h2 : ‖h z.2‖ ≤ max M_h 0 := le_trans (hM_h z.2 (Set.mem_univ _)) (le_max_left _ _)
          have h3 : ‖K z‖ ≤ max M_K 0 := le_trans (hM_K z (Set.mem_univ _)) (le_max_left _ _)
          rw [sq]
          exact mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (le_max_right _ _))
            (pow_le_pow_left₀ (norm_nonneg _) h3 n) (pow_nonneg (norm_nonneg _) n)
            (mul_nonneg (le_max_right _ _) (le_max_right _ _))
      _ = (max M_h 0) ^ 2 * ∑ n ∈ Finset.range N, (max M_K 0) ^ n / (Nat.factorial n : ℝ) := by
          simp_rw [mul_div_assoc]; rw [← Finset.mul_sum]
      _ ≤ (max M_h 0) ^ 2 * Real.exp (max M_K 0) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          exact Real.sum_le_exp_of_nonneg (le_max_right _ _) N
  have htend : Filter.Tendsto (fun N => ∫ z : X × X, F N z ∂(μ.prod μ)) Filter.atTop
      (nhds (∫ z : X × X, h z.1 * h z.2 * Real.exp (K z) ∂(μ.prod μ))) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun _ => (max M_h 0) ^ 2 * Real.exp (max M_K 0)) ?_ (integrable_const _) ?_ ?_
    · intro N
      have hc' : Continuous (F N) :=
        continuous_finset_sum_aux _ _ fun n _ =>
          (((hh.comp continuous_fst).mul (hh.comp continuous_snd)).mul (hK_cont.pow n)).div_const _
      exact hc'.aestronglyMeasurable
    · intro N
      exact Filter.Eventually.of_forall (hbound N)
    · refine Filter.Eventually.of_forall fun z => ?_
      have hexp : HasSum (fun n : ℕ => (K z) ^ n / (Nat.factorial n : ℝ)) (Real.exp (K z)) := by
        rw [Real.exp_eq_exp_ℝ]
        exact NormedSpace.expSeries_div_hasSum_exp (K z)
      have hmul := hexp.tendsto_sum_nat.const_mul (h z.1 * h z.2)
      refine hmul.congr fun N => ?_
      simp only [F, Finset.mul_sum, mul_div_assoc]
  exact ge_of_tendsto' htend hF_nonneg


/-- Bilinear real-part trace identity: `Re Tr (A * Bᴴ)` is a sum of real/imaginary entry products. -/
theorem trace_mul_conjTranspose_re {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    (A * Bᴴ).trace.re =
      ∑ i : Fin N, ∑ j : Fin N, ((A i j).re * (B i j).re + (A i j).im * (B i j).im) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Haar convolution on `SU(N)`: integrating `f(u * v⁻¹)` over `μ × μ` equals `∫ f dμ`. -/
theorem sunHaar_integral_mul_inv {N : ℕ} (f : SUN N → ℝ) (hf : Continuous f) :
    ∫ z : SUN N × SUN N, f (z.1 * z.2⁻¹) ∂((sunHaar N).prod (sunHaar N)) =
      ∫ g : SUN N, f g ∂(sunHaar N) := by
  have hint : Integrable (fun z : SUN N × SUN N => f (z.1 * z.2⁻¹))
      ((sunHaar N).prod (sunHaar N)) :=
    (hf.comp (continuous_fst.mul (continuous_snd.inv))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [MeasureTheory.integral_prod_symm _ hint]
  have : (sunHaar N).IsMulLeftInvariant := by unfold sunHaar; infer_instance
  have hinner : ∀ v : SUN N,
      ∫ u : SUN N, f (u * v⁻¹) ∂(sunHaar N) = ∫ g : SUN N, f g ∂(sunHaar N) := by
    intro v
    calc ∫ u : SUN N, f (u * v⁻¹) ∂(sunHaar N)
        = ∫ u : SUN N, f (u⁻¹ * v⁻¹) ∂(sunHaar N) :=
            ((sunHaar_inv_measurePreserving N).integral_comp'
              (f := MeasurableEquiv.inv (SUN N)) (g := fun u => f (u * v⁻¹))).symm
      _ = ∫ u : SUN N, f ((v * u)⁻¹) ∂(sunHaar N) := by simp_rw [_root_.mul_inv_rev]
      _ = ∫ u : SUN N, f u⁻¹ ∂(sunHaar N) :=
            MeasureTheory.integral_mul_left_eq_self (fun u => f u⁻¹) v
      _ = ∫ g : SUN N, f g ∂(sunHaar N) :=
            (sunHaar_inv_measurePreserving N).integral_comp'
              (f := MeasurableEquiv.inv (SUN N)) (g := f)
  simp_rw [hinner]
  simp [MeasureTheory.integral_const]

/-- Symmetric Haar convolution on `SU(N)`: integrating `f(v * u⁻¹)` over `μ × μ` equals `∫ f dμ`. -/
theorem sunHaar_integral_swap_mul_inv {N : ℕ} (f : SUN N → ℝ) (hf : Continuous f) :
    ∫ z : SUN N × SUN N, f (z.2 * z.1⁻¹) ∂((sunHaar N).prod (sunHaar N)) =
      ∫ g : SUN N, f g ∂(sunHaar N) := by
  have hint : Integrable (fun z : SUN N × SUN N => f (z.2 * z.1⁻¹))
      ((sunHaar N).prod (sunHaar N)) :=
    (hf.comp (continuous_snd.mul (continuous_fst.inv))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [MeasureTheory.integral_prod _ hint]
  have : (sunHaar N).IsMulLeftInvariant := by unfold sunHaar; infer_instance
  have hinner : ∀ u : SUN N,
      ∫ v : SUN N, f (v * u⁻¹) ∂(sunHaar N) = ∫ g : SUN N, f g ∂(sunHaar N) := by
    intro u
    calc ∫ v : SUN N, f (v * u⁻¹) ∂(sunHaar N)
        = ∫ v : SUN N, f (v⁻¹ * u⁻¹) ∂(sunHaar N) :=
            ((sunHaar_inv_measurePreserving N).integral_comp'
              (f := MeasurableEquiv.inv (SUN N)) (g := fun v => f (v * u⁻¹))).symm
      _ = ∫ v : SUN N, f ((u * v)⁻¹) ∂(sunHaar N) := by simp_rw [_root_.mul_inv_rev]
      _ = ∫ v : SUN N, f v⁻¹ ∂(sunHaar N) :=
            MeasureTheory.integral_mul_left_eq_self (fun v => f v⁻¹) u
      _ = ∫ g : SUN N, f g ∂(sunHaar N) :=
            (sunHaar_inv_measurePreserving N).integral_comp'
              (f := MeasurableEquiv.inv (SUN N)) (g := f)
  simp_rw [hinner]
  simp [MeasureTheory.integral_const]


/-- Product-Haar convolution on `κ → SU(N)`: for any sign choice `s : κ → Bool`,
integrating `f (fun k => if s k then u k * (v k)⁻¹ else v k * (u k)⁻¹)` over `μ × μ`
equals `∫ g, f g ∂μ`. -/
theorem sunHaarPi_integral_conv {κ : Type*} [Fintype κ] {N : ℕ}
    (s : κ → Bool) (f : (κ → SUN N) → ℝ) (hf : Continuous f) :
    ∫ z : (κ → SUN N) × (κ → SUN N),
        f (fun k => if s k then z.1 k * (z.2 k)⁻¹ else z.2 k * (z.1 k)⁻¹)
      ∂((Measure.pi (fun _ : κ => sunHaar N)).prod (Measure.pi (fun _ : κ => sunHaar N))) =
    ∫ g : κ → SUN N, f g ∂(Measure.pi (fun _ : κ => sunHaar N)) := by
  let μ : Measure (κ → SUN N) := Measure.pi (fun _ : κ => sunHaar N)
  have hcont : Continuous (fun z : (κ → SUN N) × (κ → SUN N) =>
      f (fun k => if s k then z.1 k * (z.2 k)⁻¹ else z.2 k * (z.1 k)⁻¹)) := by
    refine hf.comp (continuous_pi fun k => ?_)
    cases s k
    · exact ((continuous_apply k).comp continuous_snd).mul
        (((continuous_apply k).comp continuous_fst).inv)
    · exact ((continuous_apply k).comp continuous_fst).mul
        (((continuous_apply k).comp continuous_snd).inv)
  have : BorelSpace (κ → SUN N) := Pi.borelSpace
  have hint : Integrable (fun z : (κ → SUN N) × (κ → SUN N) =>
      f (fun k => if s k then z.1 k * (z.2 k)⁻¹ else z.2 k * (z.1 k)⁻¹)) (μ.prod μ) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [MeasureTheory.integral_prod_symm _ hint]
  have hinner : ∀ v : κ → SUN N,
      ∫ u : κ → SUN N, f (fun k => if s k then u k * (v k)⁻¹ else v k * (u k)⁻¹) ∂μ =
      ∫ g : κ → SUN N, f g ∂μ := by
    intro v
    have : (sunHaar N).IsMulLeftInvariant := by unfold sunHaar; infer_instance
    let φ : ∀ k : κ, SUN N → SUN N := fun k u =>
      if s k then u * (v k)⁻¹ else v k * u⁻¹
    have hmp_k : ∀ k : κ, MeasurePreserving (φ k) (sunHaar N) (sunHaar N) := by
      intro k
      unfold φ
      cases s k
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact (MeasureTheory.measurePreserving_mul_left (sunHaar N) (v k)).comp
          (sunHaar_inv_measurePreserving N)
      · simp only [↓reduceIte]
        have hcomp : (fun u : SUN N => u * (v k)⁻¹) =
            (fun u : SUN N => u⁻¹) ∘ (fun u : SUN N => v k * u) ∘ (fun u : SUN N => u⁻¹) := by
          funext u; simp [_root_.mul_inv_rev]
        rw [hcomp]
        exact (sunHaar_inv_measurePreserving N).comp
          ((MeasureTheory.measurePreserving_mul_left (sunHaar N) (v k)).comp
            (sunHaar_inv_measurePreserving N))
    have hmp : MeasurePreserving (fun u : κ → SUN N => fun k => φ k (u k)) μ μ :=
      MeasureTheory.measurePreserving_pi (fun _ => sunHaar N) (fun _ => sunHaar N) hmp_k
    let hme : MeasurableEquiv (κ → SUN N) (κ → SUN N) :=
      { toFun := fun u k => φ k (u k)
        invFun := fun g k => if s k then g k * v k else (g k)⁻¹ * v k
        left_inv := fun u => by
          funext k; unfold φ; cases hsk : s k <;> simp [hsk, _root_.mul_inv_rev, mul_assoc]
        right_inv := fun g => by
          funext k; unfold φ; cases hsk : s k <;> simp [hsk, _root_.mul_inv_rev, mul_assoc]
        measurable_toFun := by
          refine Continuous.measurable (continuous_pi fun k => ?_)
          change Continuous (fun u : κ → SUN N => φ k (u k))
          by_cases hsk : s k = true
          · simp only [φ, hsk]
            exact (continuous_apply k).mul continuous_const
          · simp only [φ, hsk]
            exact continuous_const.mul ((continuous_apply k).inv)
        measurable_invFun := by
          refine Continuous.measurable (continuous_pi fun k => ?_)
          change Continuous (fun g : κ → SUN N => if s k = true then g k * v k else (g k)⁻¹ * v k)
          by_cases hsk : s k = true
          · simp only [hsk]
            exact (continuous_apply k).mul continuous_const
          · simp only [hsk]
            exact ((continuous_apply k).inv).mul continuous_const }
    have hmp' : MeasurePreserving hme μ μ := hmp
    exact hmp'.integral_comp' (f := hme) (g := f)
  simp_rw [hinner]
  simp [MeasureTheory.integral_const, μ]


/-- Half-lattice + crossing-link configuration space `X = (E_+ → SU(N)) × (E_cross → SU(N))`. -/
abbrev HalfCfg (M N : ℕ) :=
  ({e : Edge (2 * M) // isPosEdge M e} → SUN N) ×
  ({e : Edge (2 * M) // isCrossEdge M e} → SUN N)

/-- Product Haar probability measure on `HalfCfg M N`. -/
noncomputable def halfHaar (M N : ℕ) [NeZero (2 * M)] : Measure (HalfCfg M N) :=
  (Measure.pi (fun _ : {e : Edge (2 * M) // isPosEdge M e} => sunHaar N)).prod
  (Measure.pi (fun _ : {e : Edge (2 * M) // isCrossEdge M e} => sunHaar N))

instance (M N : ℕ) [NeZero (2 * M)] : IsProbabilityMeasure (halfHaar M N) := by
  unfold halfHaar; infer_instance

/-- Sign selector on crossing timelike links: `true` at `t = M - 1`, `false` at `t = 2M - 1`. -/
def crossSign (M : ℕ) (e : {e : Edge (2 * M) // isCrossEdge M e}) : Bool :=
  decide ((e.1.1 0).val + 1 = M)

/-- Glue two half-lattice configurations `(U_+, u)` and `(V_+, v)` into a full configuration
on `L = 2 * M` such that:
* on `E_+`: `U e = U_+ e`,
* on `E_-`: `U e = (V_+ (Θ e))⁻¹` (timelike) or `V_+ (Θ e)` (spatial), so `(Θ U)|_{E_+} = V_+`,
* on `E_cross`: `U e = u e * (v e)⁻¹` (at `t = M - 1`) or `v e * (u e)⁻¹` (at `t = 2M - 1`). -/
def glueCfg {M N : ℕ} [NeZero (2 * M)] (z₁ z₂ : HalfCfg M N) : SUCfg (2 * M) N :=
  fun e =>
    if hpos : isPosEdge M e then
      z₁.1 ⟨e, hpos⟩
    else if hcross : isCrossEdge M e then
      if crossSign M ⟨e, hcross⟩ then
        z₁.2 ⟨e, hcross⟩ * (z₂.2 ⟨e, hcross⟩)⁻¹
      else
        z₂.2 ⟨e, hcross⟩ * (z₁.2 ⟨e, hcross⟩)⁻¹
    else
      have hneg : isNegEdge M e := by
        rcases e with ⟨x, μ⟩
        have hxlt := (x 0).val_lt
        simp only [isPosEdge, isCrossEdge, isNegEdge] at hpos hcross ⊢
        by_cases hμ : μ = 0
        · simp only [hμ, ↓reduceIte, true_and] at hpos hcross ⊢; omega
        · simp only [hμ, ↓reduceIte, false_and] at hpos hcross ⊢; omega
      have hpos' : isPosEdge M (reflectEdge e) := (reflectEdge_pos_iff_neg e).mpr hneg
      if e.2 = 0 then (z₂.1 ⟨reflectEdge e, hpos'⟩)⁻¹ else z₂.1 ⟨reflectEdge e, hpos'⟩

theorem continuous_glueCfg {M N : ℕ} [NeZero (2 * M)] :
    Continuous (fun z : HalfCfg M N × HalfCfg M N => glueCfg z.1 z.2) := by
  refine continuous_pi fun e => ?_
  unfold glueCfg
  split_ifs
  · exact (continuous_apply _).comp (continuous_fst.comp continuous_fst)
  · exact ((continuous_apply _).comp (continuous_snd.comp continuous_fst)).mul
      (((continuous_apply _).comp (continuous_snd.comp continuous_snd)).inv)
  · exact ((continuous_apply _).comp (continuous_snd.comp continuous_snd)).mul
      (((continuous_apply _).comp (continuous_snd.comp continuous_fst)).inv)
  · exact ((continuous_apply _).comp (continuous_fst.comp continuous_snd)).inv
  · exact (continuous_apply _).comp (continuous_fst.comp continuous_snd)

/-- On positive-half edges, `glueCfg z₁ z₂` agrees with `z₁.1`. -/
theorem glueCfg_pos {M N : ℕ} [NeZero (2 * M)] (z₁ z₂ : HalfCfg M N)
    {e : Edge (2 * M)} (he : isPosEdge M e) :
    glueCfg z₁ z₂ e = z₁.1 ⟨e, he⟩ := by
  simp [glueCfg, he]

/-- On positive-half edges, `suReflect (glueCfg z₁ z₂)` agrees with `z₂.1`. -/
theorem suReflect_glueCfg_pos {M N : ℕ} [NeZero (2 * M)] (z₁ z₂ : HalfCfg M N)
    {e : Edge (2 * M)} (he : isPosEdge M e) :
    suReflect (glueCfg z₁ z₂) e = z₂.1 ⟨e, he⟩ := by
  have hneg : isNegEdge M (reflectEdge e) := by
    rw [← reflectEdge_pos_iff_neg, reflectEdge_involutive]; exact he
  have hnotpos : ¬ isPosEdge M (reflectEdge e) := fun h => isPosEdge_not_isNegEdge h hneg
  have hnotcross : ¬ isCrossEdge M (reflectEdge e) := by
    intro hc
    have hfix := reflectEdge_cross_fix hc
    rw [reflectEdge_involutive] at hfix
    exact hnotpos (hfix ▸ he)
  have hdir : (reflectEdge e).2 = e.2 := by
    rcases e with ⟨x, μ⟩; by_cases hμ : μ = 0 <;> simp [reflectEdge, hμ]
  simp only [suReflect, glueCfg, hnotpos, hnotcross, ↓reduceDIte, hdir, reflectEdge_involutive]
  by_cases hμ : e.2 = 0 <;> simp [hμ]

private def suIdxEquiv (M : ℕ) [NeZero (2 * M)] :
    ({e : Edge (2 * M) // isPosEdge M e} ⊕ ({e : Edge (2 * M) // isPosEdge M e} ⊕ {e : Edge (2 * M) // isCrossEdge M e})) ≃ Edge (2 * M) :=
  { toFun := fun s =>
      match s with
      | Sum.inl e => e.1
      | Sum.inr (Sum.inl e) => reflectEdge e.1
      | Sum.inr (Sum.inr e) => e.1
    invFun := fun e =>
      if hpos : isPosEdge M e then Sum.inl ⟨e, hpos⟩
      else if hcross : isCrossEdge M e then Sum.inr (Sum.inr ⟨e, hcross⟩)
      else
        have hneg : isNegEdge M e := by
          rcases e with ⟨x, μ⟩
          have hxlt := (x 0).val_lt
          simp only [isPosEdge, isCrossEdge, isNegEdge] at hpos hcross ⊢
          by_cases hμ : μ = 0
          · simp only [hμ, ↓reduceIte, true_and] at hpos hcross ⊢; omega
          · simp only [hμ, ↓reduceIte, false_and] at hpos hcross ⊢; omega
        Sum.inr (Sum.inl ⟨reflectEdge e, (reflectEdge_pos_iff_neg e).mpr hneg⟩)
    left_inv := fun s => by
      rcases s with e | (e | e)
      · simp [e.2]
      · have hneg : isNegEdge M (reflectEdge e.1) := by
          rw [← reflectEdge_pos_iff_neg, reflectEdge_involutive]; exact e.2
        have hnotpos : ¬ isPosEdge M (reflectEdge e.1) := fun h => isPosEdge_not_isNegEdge h hneg
        have hnotcross : ¬ isCrossEdge M (reflectEdge e.1) := by
          intro hc
          have hfix := reflectEdge_cross_fix hc
          rw [reflectEdge_involutive] at hfix
          exact hnotpos (hfix ▸ e.2)
        simp [hnotpos, hnotcross, reflectEdge_involutive]
      · have hnotpos : ¬ isPosEdge M e.1 := by
          rcases e with ⟨⟨x, μ⟩, ⟨hμ, hval⟩⟩
          dsimp only at hμ hval; subst hμ; simp only [isPosEdge, ↓reduceIte]; omega
        simp [hnotpos, e.2]
    right_inv := fun e => by
      by_cases hpos : isPosEdge M e
      · simp [hpos]
      · by_cases hcross : isCrossEdge M e
        · simp [hpos, hcross]
        · simp [hpos, hcross, reflectEdge_involutive] }

private noncomputable def suTripleEquiv (M N : ℕ) [NeZero (2 * M)] :
    SUCfg (2 * M) N ≃ᵐ
      ({e : Edge (2 * M) // isPosEdge M e} → SUN N) ×
      (({e : Edge (2 * M) // isPosEdge M e} → SUN N) ×
       ({e : Edge (2 * M) // isCrossEdge M e} → SUN N)) := by
  let Epos := {e : Edge (2 * M) // isPosEdge M e}
  let Ecross := {e : Edge (2 * M) // isCrossEdge M e}
  let idxEquiv := suIdxEquiv M
  let eSum : SUCfg (2 * M) N ≃ᵐ (Epos → SUN N) × ((Epos → SUN N) × (Ecross → SUN N)) :=
    (MeasurableEquiv.piCongrLeft (fun _ => SUN N) idxEquiv).symm.trans
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Epos ⊕ (Epos ⊕ Ecross) => SUN N)).trans
        ((MeasurableEquiv.refl _).prodCongr
          (MeasurableEquiv.sumPiEquivProdPi (fun _ : Epos ⊕ Ecross => SUN N))))
  let invMid : ((Epos → SUN N) × ((Epos → SUN N) × (Ecross → SUN N))) ≃ᵐ
      ((Epos → SUN N) × ((Epos → SUN N) × (Ecross → SUN N))) :=
    (MeasurableEquiv.refl _).prodCongr
      ((MeasurableEquiv.piCongrRight fun e : Epos =>
          if e.1.2 = 0 then MeasurableEquiv.inv (SUN N) else MeasurableEquiv.refl (SUN N)).prodCongr
        (MeasurableEquiv.refl _))
  exact eSum.trans invMid

set_option maxHeartbeats 800000 in
-- 9dbf3a2 whnf cure
private theorem measurePreserving_suTripleEquiv (M N : ℕ) [NeZero (2 * M)] :
    MeasureTheory.MeasurePreserving (suTripleEquiv M N) (suHaarProd (2 * M) N)
      ((Measure.pi fun _ : {e : Edge (2 * M) // isPosEdge M e} => sunHaar N).prod
        ((Measure.pi fun _ : {e : Edge (2 * M) // isPosEdge M e} => sunHaar N).prod
          (Measure.pi fun _ : {e : Edge (2 * M) // isCrossEdge M e} => sunHaar N))) := by
  unfold suHaarProd
  let Epos := {e : Edge (2 * M) // isPosEdge M e}
  let Ecross := {e : Edge (2 * M) // isCrossEdge M e}
  let μpos : Measure (Epos → SUN N) := Measure.pi (fun _ => sunHaar N)
  let μcross : Measure (Ecross → SUN N) := Measure.pi (fun _ => sunHaar N)
  have hmp_inv :
      MeasureTheory.MeasurePreserving
        ((MeasurableEquiv.refl (Epos → SUN N)).prodCongr
          (((MeasurableEquiv.piCongrRight fun e : Epos =>
              if e.1.2 = 0 then MeasurableEquiv.inv (SUN N) else MeasurableEquiv.refl (SUN N)).prodCongr
            (MeasurableEquiv.refl (Ecross → SUN N)))))
        (μpos.prod (μpos.prod μcross)) (μpos.prod (μpos.prod μcross)) := by
    refine MeasureTheory.MeasurePreserving.prod (MeasureTheory.MeasurePreserving.id μpos)
      (MeasureTheory.MeasurePreserving.prod ?_ (MeasureTheory.MeasurePreserving.id μcross))
    refine MeasureTheory.measurePreserving_pi (fun _ => sunHaar N) (fun _ => sunHaar N) fun e => ?_
    by_cases hμ : e.1.2 = 0
    · simp only [hμ, ↓reduceIte]; exact sunHaar_inv_measurePreserving N
    · simp only [hμ, ↓reduceIte]; exact MeasureTheory.MeasurePreserving.id _
  let idxEquiv := suIdxEquiv M
  have hmp_sum :
      MeasureTheory.MeasurePreserving
        (((MeasurableEquiv.piCongrLeft (fun _ => SUN N) idxEquiv).symm.trans
          ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Epos ⊕ (Epos ⊕ Ecross) => SUN N)).trans
            ((MeasurableEquiv.refl _).prodCongr
              (MeasurableEquiv.sumPiEquivProdPi (fun _ : Epos ⊕ Ecross => SUN N))))))
        (Measure.pi fun _ : Edge (2 * M) => sunHaar N) (μpos.prod (μpos.prod μcross)) := by
    have h1 := (MeasureTheory.measurePreserving_piCongrLeft (fun _ : Edge (2 * M) => sunHaar N) idxEquiv).symm
    have h2 := MeasureTheory.measurePreserving_sumPiEquivProdPi (fun _ : Epos ⊕ (Epos ⊕ Ecross) => sunHaar N)
    have h3 := MeasureTheory.MeasurePreserving.prod (MeasureTheory.MeasurePreserving.id μpos)
      (MeasureTheory.measurePreserving_sumPiEquivProdPi (fun _ : Epos ⊕ Ecross => sunHaar N))
    exact h3.comp (h2.comp h1)
  have hmp_comp := hmp_inv.comp hmp_sum
  refine ⟨(suTripleEquiv M N).measurable, ?_⟩
  calc
    Measure.map (⇑(suTripleEquiv M N)) (Measure.pi fun _ : Edge (2 * M) => sunHaar N)
        = Measure.map
            (((MeasurableEquiv.refl (Epos → SUN N)).prodCongr
                (((MeasurableEquiv.piCongrRight fun e : Epos =>
                    if e.1.2 = 0 then MeasurableEquiv.inv (SUN N) else MeasurableEquiv.refl (SUN N)).prodCongr
                  (MeasurableEquiv.refl (Ecross → SUN N))))) ∘
              ⇑((MeasurableEquiv.piCongrLeft (fun _ => SUN N) idxEquiv).symm.trans
                ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Epos ⊕ (Epos ⊕ Ecross) => SUN N)).trans
                  ((MeasurableEquiv.refl _).prodCongr
                    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Epos ⊕ Ecross => SUN N))))))
            (Measure.pi fun _ : Edge (2 * M) => sunHaar N) := by
          refine Measure.map_congr (Filter.Eventually.of_forall fun U => ?_)
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · ext e i j; rfl
          · ext e i j; rfl
          · ext e i j; rfl
    _ = (μpos.prod (μpos.prod μcross)) := hmp_comp.map_eq

private def suOfTriple (M N : ℕ) [NeZero (2 * M)]
    (t : ({e : Edge (2 * M) // isPosEdge M e} → SUN N) ×
         (({e : Edge (2 * M) // isPosEdge M e} → SUN N) ×
          ({e : Edge (2 * M) // isCrossEdge M e} → SUN N))) :
    SUCfg (2 * M) N :=
  fun e =>
    if hpos : isPosEdge M e then t.1 ⟨e, hpos⟩
    else if hcross : isCrossEdge M e then t.2.2 ⟨e, hcross⟩
    else
      have hneg : isNegEdge M e := by
        rcases e with ⟨x, μ⟩
        have hxlt := (x 0).val_lt
        simp only [isPosEdge, isCrossEdge, isNegEdge] at hpos hcross ⊢
        by_cases hμ : μ = 0
        · simp only [hμ, ↓reduceIte, true_and] at hpos hcross ⊢; omega
        · simp only [hμ, ↓reduceIte, false_and] at hpos hcross ⊢; omega
      have hpos' : isPosEdge M (reflectEdge e) := (reflectEdge_pos_iff_neg e).mpr hneg
      if e.2 = 0 then (t.2.1 ⟨reflectEdge e, hpos'⟩)⁻¹ else t.2.1 ⟨reflectEdge e, hpos'⟩

private theorem suTripleEquiv_apply (M N : ℕ) [NeZero (2 * M)] (U : SUCfg (2 * M) N) :
    suTripleEquiv M N U =
      (fun e => U e.1,
       (fun e => if e.1.2 = 0 then (U (reflectEdge e.1))⁻¹ else U (reflectEdge e.1),
        fun e => U e.1)) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext e; rfl
  · funext e
    by_cases hμ : e.1.2 = 0
    · change (if e.1.2 = 0 then MeasurableEquiv.inv (SUN N)
        else MeasurableEquiv.refl (SUN N)) (U (reflectEdge e.1)) = _
      simp only [hμ, ↓reduceIte, MeasurableEquiv.inv_apply]
    · change (if e.1.2 = 0 then MeasurableEquiv.inv (SUN N)
        else MeasurableEquiv.refl (SUN N)) (U (reflectEdge e.1)) = _
      simp only [hμ, ↓reduceIte, MeasurableEquiv.refl_apply]
  · funext e; rfl

private theorem suTripleEquiv_symm_eq (M N : ℕ) [NeZero (2 * M)]
    (t : ({e : Edge (2 * M) // isPosEdge M e} → SUN N) ×
         (({e : Edge (2 * M) // isPosEdge M e} → SUN N) ×
          ({e : Edge (2 * M) // isCrossEdge M e} → SUN N))) :
    (suTripleEquiv M N).symm t = suOfTriple M N t := by
  rw [MeasurableEquiv.symm_apply_eq, suTripleEquiv_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext e
    simp only [suOfTriple, e.2, ↓reduceDIte]
  · funext e
    have hneg : isNegEdge M (reflectEdge e.1) := by
      rw [← reflectEdge_pos_iff_neg, reflectEdge_involutive]; exact e.2
    have hnotpos : ¬ isPosEdge M (reflectEdge e.1) :=
      fun h'' => isPosEdge_not_isNegEdge h'' hneg
    have hnotcross : ¬ isCrossEdge M (reflectEdge e.1) := by
      intro hc
      have hfix := reflectEdge_cross_fix hc
      rw [reflectEdge_involutive] at hfix
      exact hnotpos (hfix ▸ e.2)
    have hdir : (reflectEdge e.1).2 = e.1.2 := by
      rcases e with ⟨⟨x, μ⟩, _⟩; by_cases hμ : μ = 0 <;> simp [reflectEdge, hμ]
    have hsub : ∀ h, (⟨reflectEdge (reflectEdge e.1), h⟩ :
        {e : Edge (2 * M) // isPosEdge M e}) = e :=
      fun _ => Subtype.ext (reflectEdge_involutive e.1)
    by_cases hμ : e.1.2 = 0
    · simp only [suOfTriple, hnotpos, hnotcross, ↓reduceDIte, hdir, hμ, ↓reduceIte, hsub, inv_inv]
    · simp only [suOfTriple, hnotpos, hnotcross, ↓reduceDIte, hdir, hμ, ↓reduceIte, hsub]
  · funext e
    have hnotpos : ¬ isPosEdge M e.1 := by
      rcases e with ⟨⟨x, μ⟩, ⟨hμ, hval⟩⟩
      dsimp only at hμ hval; subst hμ; simp only [isPosEdge, ↓reduceIte]; omega
    simp only [suOfTriple, hnotpos, e.2, ↓reduceDIte]

set_option maxHeartbeats 800000 in
-- 9dbf3a2 whnf cure
private theorem suHaarProd_integral_step1 {M N : ℕ} [NeZero (2 * M)]
    (Φ : SUCfg (2 * M) N → ℝ) :
    ∫ U, Φ U ∂(suHaarProd (2 * M) N) =
      ∫ t : ({e : Edge (2 * M) // isPosEdge M e} → SUN N) ×
            (({e : Edge (2 * M) // isPosEdge M e} → SUN N) ×
             ({e : Edge (2 * M) // isCrossEdge M e} → SUN N)),
        Φ (suOfTriple M N t)
        ∂((Measure.pi fun _ : {e : Edge (2 * M) // isPosEdge M e} => sunHaar N).prod
          ((Measure.pi fun _ : {e : Edge (2 * M) // isPosEdge M e} => sunHaar N).prod
           (Measure.pi fun _ : {e : Edge (2 * M) // isCrossEdge M e} => sunHaar N))) := by
  have hmp := (measurePreserving_suTripleEquiv M N).symm
  have := hmp.integral_comp' (f := (suTripleEquiv M N).symm) (g := Φ)
  simp_rw [suTripleEquiv_symm_eq M N] at this
  exact this.symm

set_option maxHeartbeats 800000 in
-- 9dbf3a2 whnf cure
private theorem suHaarProd_integral_step2 {M N : ℕ} [NeZero (2 * M)]
    (Φ : SUCfg (2 * M) N → ℝ) (hΦ : Continuous Φ) :
    ∫ t : ({e : Edge (2 * M) // isPosEdge M e} → SUN N) ×
          (({e : Edge (2 * M) // isPosEdge M e} → SUN N) ×
           ({e : Edge (2 * M) // isCrossEdge M e} → SUN N)),
      Φ (suOfTriple M N t)
      ∂((Measure.pi fun _ : {e : Edge (2 * M) // isPosEdge M e} => sunHaar N).prod
        ((Measure.pi fun _ : {e : Edge (2 * M) // isPosEdge M e} => sunHaar N).prod
         (Measure.pi fun _ : {e : Edge (2 * M) // isCrossEdge M e} => sunHaar N))) =
    ∫ U₁ : {e : Edge (2 * M) // isPosEdge M e} → SUN N,
      ∫ V₁ : {e : Edge (2 * M) // isPosEdge M e} → SUN N,
        ∫ uv : ({e : Edge (2 * M) // isCrossEdge M e} → SUN N) ×
               ({e : Edge (2 * M) // isCrossEdge M e} → SUN N),
          Φ (glueCfg (U₁, uv.1) (V₁, uv.2))
          ∂((Measure.pi fun _ : {e : Edge (2 * M) // isCrossEdge M e} => sunHaar N).prod
            (Measure.pi fun _ : {e : Edge (2 * M) // isCrossEdge M e} => sunHaar N))
          ∂(Measure.pi fun _ : {e : Edge (2 * M) // isPosEdge M e} => sunHaar N)
          ∂(Measure.pi fun _ : {e : Edge (2 * M) // isPosEdge M e} => sunHaar N) := by
  let Epos := {e : Edge (2 * M) // isPosEdge M e}
  let Ecross := {e : Edge (2 * M) // isCrossEdge M e}
  let μpos : Measure (Epos → SUN N) := Measure.pi (fun _ => sunHaar N)
  let μcross : Measure (Ecross → SUN N) := Measure.pi (fun _ => sunHaar N)
  have hcont_of : Continuous (fun t => Φ (suOfTriple M N t)) := by
    refine hΦ.comp (continuous_pi fun e => ?_)
    unfold suOfTriple
    split_ifs
    · exact (continuous_apply _).comp continuous_fst
    · exact (continuous_apply _).comp (continuous_snd.comp continuous_snd)
    · exact ((continuous_apply _).comp (continuous_fst.comp continuous_snd)).inv
    · exact (continuous_apply _).comp (continuous_fst.comp continuous_snd)
  have : BorelSpace (Epos → SUN N) := Pi.borelSpace
  have : BorelSpace (Ecross → SUN N) := Pi.borelSpace
  have hint1 : Integrable (fun t => Φ (suOfTriple M N t)) (μpos.prod (μpos.prod μcross)) :=
    hcont_of.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [MeasureTheory.integral_prod _ hint1]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun U₁ => ?_)
  have hint2 : Integrable (fun p : (Epos → SUN N) × (Ecross → SUN N) => Φ (suOfTriple M N (U₁, p)))
      (μpos.prod μcross) :=
    (hcont_of.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  dsimp only [Epos, Ecross] at hint2 ⊢
  rw [MeasureTheory.integral_prod _ hint2]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun V₁ => ?_)
  dsimp only
  have hcont_g : Continuous (fun g : Ecross → SUN N => Φ (suOfTriple M N (U₁, (V₁, g)))) :=
    hcont_of.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  dsimp only [μcross]
  rw [← sunHaarPi_integral_conv (crossSign M) (fun g => Φ (suOfTriple M N (U₁, (V₁, g)))) hcont_g]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun uv => ?_)
  refine congrArg Φ (funext fun e => ?_)
  by_cases hpos : isPosEdge M e
  · simp [suOfTriple, glueCfg, hpos]
  · by_cases hcross : isCrossEdge M e
    · simp [suOfTriple, glueCfg, hpos, hcross]
    · simp [suOfTriple, glueCfg, hpos, hcross]

private theorem fubini_prod_swap
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [TopologicalSpace A] [TopologicalSpace B]
    [SecondCountableTopology A] [SecondCountableTopology B]
    [CompactSpace A] [CompactSpace B]
    [BorelSpace A] [BorelSpace B]
    (μ : Measure A) (ν : Measure B)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (F : (A × B) × (A × B) → ℝ) (hF : Continuous F) :
    ∫ a₁ : A, ∫ a₂ : A, ∫ bb : B × B, F ((a₁, bb.1), (a₂, bb.2)) ∂(ν.prod ν) ∂μ ∂μ =
      ∫ z : (A × B) × (A × B), F z ∂((μ.prod ν).prod (μ.prod ν)) := by
  have hint_all : Integrable F ((μ.prod ν).prod (μ.prod ν)) :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [MeasureTheory.integral_prod _ hint_all]
  have hint_z1 : Integrable (fun z₁ : A × B => ∫ z₂ : A × B, F (z₁, z₂) ∂(μ.prod ν)) (μ.prod ν) :=
    hint_all.integral_prod_left
  rw [MeasureTheory.integral_prod _ hint_z1]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun a₁ => ?_)
  dsimp only
  have hcont_swap : Continuous (fun p : B × (A × B) => F ((a₁, p.1), p.2)) :=
    hF.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
  have hint_swap : Integrable (fun p : B × (A × B) => F ((a₁, p.1), p.2)) (ν.prod (μ.prod ν)) :=
    hcont_swap.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← MeasureTheory.integral_prod _ hint_swap, MeasureTheory.integral_prod_symm _ hint_swap]
  have hint_mid : Integrable (fun q : A × B => ∫ b₁ : B, F ((a₁, b₁), q) ∂ν) (μ.prod ν) :=
    hint_swap.integral_prod_right
  rw [MeasureTheory.integral_prod _ hint_mid]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun a₂ => ?_)
  dsimp only
  have hint_bb : Integrable (fun bb : B × B => F ((a₁, bb.1), (a₂, bb.2))) (ν.prod ν) :=
    (hF.comp ((continuous_const.prodMk continuous_fst).prodMk
      (continuous_const.prodMk continuous_snd))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [MeasureTheory.integral_prod_symm _ hint_bb]

private theorem suHaarProd_integral_step3 {M N : ℕ} [NeZero (2 * M)]
    (Φ : SUCfg (2 * M) N → ℝ) (hΦ : Continuous Φ) :
    ∫ U₁ : {e : Edge (2 * M) // isPosEdge M e} → SUN N,
      ∫ V₁ : {e : Edge (2 * M) // isPosEdge M e} → SUN N,
        ∫ uv : ({e : Edge (2 * M) // isCrossEdge M e} → SUN N) ×
               ({e : Edge (2 * M) // isCrossEdge M e} → SUN N),
          Φ (glueCfg (U₁, uv.1) (V₁, uv.2))
          ∂((Measure.pi fun _ : {e : Edge (2 * M) // isCrossEdge M e} => sunHaar N).prod
            (Measure.pi fun _ : {e : Edge (2 * M) // isCrossEdge M e} => sunHaar N))
          ∂(Measure.pi fun _ : {e : Edge (2 * M) // isPosEdge M e} => sunHaar N)
          ∂(Measure.pi fun _ : {e : Edge (2 * M) // isPosEdge M e} => sunHaar N) =
    ∫ z : HalfCfg M N × HalfCfg M N, Φ (glueCfg z.1 z.2)
      ∂((halfHaar M N).prod (halfHaar M N)) := by
  have : BorelSpace ({e : Edge (2 * M) // isPosEdge M e} → SUN N) := Pi.borelSpace
  have : BorelSpace ({e : Edge (2 * M) // isCrossEdge M e} → SUN N) := Pi.borelSpace
  unfold halfHaar
  exact fubini_prod_swap
    (Measure.pi fun _ : {e : Edge (2 * M) // isPosEdge M e} => sunHaar N)
    (Measure.pi fun _ : {e : Edge (2 * M) // isCrossEdge M e} => sunHaar N)
    (fun z : HalfCfg M N × HalfCfg M N => Φ (glueCfg z.1 z.2))
    (hΦ.comp continuous_glueCfg)
/-- Product-Haar convolution identity: integrating any continuous `Φ : SUCfg (2 * M) N → ℝ`
over `suHaarProd (2 * M) N` equals integrating `Φ (glueCfg z.1 z.2)` over `halfHaar × halfHaar`. -/
theorem suHaarProd_integral_eq_halfHaar_prod {M N : ℕ} [NeZero (2 * M)]
    (Φ : SUCfg (2 * M) N → ℝ) (hΦ : Continuous Φ) :
    ∫ U, Φ U ∂(suHaarProd (2 * M) N) =
      ∫ z : HalfCfg M N × HalfCfg M N, Φ (glueCfg z.1 z.2)
        ∂((halfHaar M N).prod (halfHaar M N)) :=
  (suHaarProd_integral_step1 Φ).trans
    ((suHaarProd_integral_step2 Φ hΦ).trans (suHaarProd_integral_step3 Φ hΦ))

/-! ### Step B: Crossing-plaquette factorization and Osterwalder–Schrader reflection positivity -/

private theorem sun_mul_val {N : ℕ} (a b : SUN N) :
    (a * b).val.val = a.val.val * b.val.val := rfl

private theorem continuous_suReflect {L N : ℕ} :
    Continuous (suReflect (L := L) (N := N)) := by
  refine continuous_pi fun e => ?_
  unfold suReflect
  split_ifs
  · exact continuous_inv.comp (continuous_apply _)
  · exact continuous_apply _

private theorem continuous_suPlaqTerm {L N : ℕ} [NeZero L]
    (x : Fin 4 → ZMod L) (p : Fin 4 × Fin 4) :
    Continuous (fun U : SUCfg L N => suPlaqTerm U x p) := by
  unfold suPlaqTerm NonabelianWilson.plaq
  have hU : ∀ y μ, Continuous (fun U : SUCfg L N => (suToLinks U).1 y μ) := fun y μ =>
    (continuous_apply μ).comp ((continuous_apply y).comp (continuous_fst.comp suToLinks_continuous))
  have hUinv : ∀ y μ, Continuous (fun U : SUCfg L N => (suToLinks U).2 y μ) := fun y μ =>
    (continuous_apply μ).comp ((continuous_apply y).comp (continuous_snd.comp suToLinks_continuous))
  have hprod : Continuous (fun U : SUCfg L N =>
      (suToLinks U).1 x p.1 * (suToLinks U).1 (NonabelianWilson.shift x p.1) p.2 *
      (suToLinks U).2 (NonabelianWilson.shift x p.2) p.1 * (suToLinks U).2 x p.2) :=
    (((hU _ _).mul (hU _ _)).mul (hUinv _ _)).mul (hUinv _ _)
  refine continuous_const.sub ?_
  have htr : (fun U : SUCfg L N =>
      ((suToLinks U).1 x p.1 * (suToLinks U).1 (NonabelianWilson.shift x p.1) p.2 *
       (suToLinks U).2 (NonabelianWilson.shift x p.2) p.1 * (suToLinks U).2 x p.2).trace.re) =
      fun U : SUCfg L N => ∑ i : Fin N,
        (((suToLinks U).1 x p.1 * (suToLinks U).1 (NonabelianWilson.shift x p.1) p.2 *
          (suToLinks U).2 (NonabelianWilson.shift x p.2) p.1 * (suToLinks U).2 x p.2) i i).re := by
    ext U; simp [Matrix.trace, Matrix.diag, Complex.re_sum]
  rw [htr]
  refine continuous_finset_sum_aux Finset.univ
    (fun i (U : SUCfg L N) =>
      (((suToLinks U).1 x p.1 * (suToLinks U).1 (NonabelianWilson.shift x p.1) p.2 *
        (suToLinks U).2 (NonabelianWilson.shift x p.2) p.1 * (suToLinks U).2 x p.2) i i).re)
    fun i _ => Complex.continuous_re.comp
      ((continuous_apply i).comp ((continuous_apply i).comp hprod))

theorem continuous_suActionPlus {M N : ℕ} [NeZero (2 * M)] (β : ℝ) :
    Continuous (suActionPlus (M := M) (N := N) β) := by
  unfold suActionPlus
  refine continuous_const.mul
    (continuous_finset_sum_aux NonabelianWilson.planes
      (fun p (U : SUCfg (2 * M) N) =>
        ∑ x : Fin 4 → ZMod (2 * M), if isPosPlaq M x p then suPlaqTerm U x p else 0)
      fun p _ =>
        continuous_finset_sum_aux Finset.univ
          (fun x (U : SUCfg (2 * M) N) => if isPosPlaq M x p then suPlaqTerm U x p else 0)
          fun x _ => ?_)
  by_cases hpos : isPosPlaq M x p
  · simp only [hpos, ↓reduceIte]
    exact continuous_suPlaqTerm x p
  · simp only [hpos, ↓reduceIte]
    exact continuous_const

/-- Finite set of all reflection-plane crossing plaquettes `(p, x)` on `L = 2 * M`. -/
private def crossPlaqFinset (M : ℕ) [NeZero (2 * M)] :
    Finset ((Fin 4 × Fin 4) × (Fin 4 → ZMod (2 * M))) :=
  (NonabelianWilson.planes ×ˢ Finset.univ).filter (fun px => isCrossPlaq M px.2 px.1)

private abbrev CrossPlaqIdx (M : ℕ) [NeZero (2 * M)] := ↥(crossPlaqFinset M)

/-- Single-half `SU(N)` matrix factor `A_q(z)` for a crossing plaquette `q = ((0, ν), x)`. -/
private def crossPlaqMat {M N : ℕ} [NeZero (2 * M)]
    (q : CrossPlaqIdx M) (z : HalfCfg M N) : SUN N :=
  let ν := q.val.1.2
  let x := q.val.2
  have hmem := Finset.mem_filter.mp q.property
  have hplanes : q.val.1 ∈ NonabelianWilson.planes := (Finset.mem_product.mp hmem.1).1
  have hcross : isCrossPlaq M x q.val.1 := hmem.2
  have hMpos : 0 < M := by have := NeZero.pos (2 * M); omega
  have hν : ν ≠ 0 := by
    have hlt : q.val.1.1 < ν := (Finset.mem_filter.mp hplanes).2
    intro h0; rw [h0] at hlt; exact Fin.not_lt_zero _ hlt
  have he1 : isCrossEdge M (x, 0) := ⟨rfl, hcross.2⟩
  have he3 : isCrossEdge M (NonabelianWilson.shift x ν, 0) := by
    refine ⟨rfl, ?_⟩
    have h0 : NonabelianWilson.shift x ν 0 = x 0 := by
      simp [NonabelianWilson.shift, hν.symm]
    dsimp only; rw [h0]; exact hcross.2
  if hM : (x 0).val + 1 = M then
    have he4 : isPosEdge M (x, ν) := by
      simp only [isPosEdge, hν, ↓reduceIte]; omega
    (z.2 ⟨(x, 0), he1⟩)⁻¹ * z.1 ⟨(x, ν), he4⟩ * z.2 ⟨(NonabelianWilson.shift x ν, 0), he3⟩
  else
    have hx2M : (x 0).val + 1 = 2 * M := by
      rcases hcross.2 with h | h
      · exact absurd h hM
      · exact h
    have he2 : isPosEdge M (NonabelianWilson.shift x 0, ν) := by
      have : Fact (1 < 2 * M) := ⟨by omega⟩
      have hx0 : NonabelianWilson.shift x 0 0 = 0 := by
        apply ZMod.val_injective
        simp only [NonabelianWilson.shift, ↓reduceIte]
        rw [ZMod.val_add, ZMod.val_one (2 * M), hx2M, Nat.mod_self, ZMod.val_zero]
      simp only [isPosEdge, hν, ↓reduceIte, hx0, ZMod.val_zero]
      exact hMpos
    (z.2 ⟨(x, 0), he1⟩)⁻¹ * z.1 ⟨(NonabelianWilson.shift x 0, ν), he2⟩ *
      z.2 ⟨(NonabelianWilson.shift x ν, 0), he3⟩

private theorem continuous_crossPlaqMat {M N : ℕ} [NeZero (2 * M)] (q : CrossPlaqIdx M) :
    Continuous (crossPlaqMat (N := N) q) := by
  unfold crossPlaqMat
  dsimp only
  by_cases hM : (q.val.2 0).val + 1 = M
  · simp only [hM, ↓reduceDIte]
    refine Continuous.mul (Continuous.mul ?_ ?_) ?_
    · exact continuous_inv.comp ((continuous_apply _).comp continuous_snd)
    · exact (continuous_apply _).comp continuous_fst
    · exact (continuous_apply _).comp continuous_snd
  · simp only [hM, ↓reduceDIte]
    refine Continuous.mul (Continuous.mul ?_ ?_) ?_
    · exact continuous_inv.comp ((continuous_apply _).comp continuous_snd)
    · exact (continuous_apply _).comp continuous_fst
    · exact (continuous_apply _).comp continuous_snd

/-- Real/imaginary matrix entry feature `φ_α(z)` extracted from `crossPlaqMat`. -/
private def crossPlaqPhi {M N : ℕ} [NeZero (2 * M)]
    (α : CrossPlaqIdx M × (Fin N × Fin N × Bool)) (z : HalfCfg M N) : ℝ :=
  if α.2.2.2 then ((crossPlaqMat α.1 z).val.val α.2.1 α.2.2.1).re
  else ((crossPlaqMat α.1 z).val.val α.2.1 α.2.2.1).im

private theorem continuous_crossPlaqPhi {M N : ℕ} [NeZero (2 * M)]
    (α : CrossPlaqIdx M × (Fin N × Fin N × Bool)) :
    Continuous (crossPlaqPhi (N := N) α) := by
  have hmat : Continuous (fun z : HalfCfg M N => (crossPlaqMat α.1 z).val.val) :=
    continuous_subtypeVal.comp (continuous_subtypeVal.comp (continuous_crossPlaqMat α.1))
  have hentry : Continuous (fun z : HalfCfg M N => (crossPlaqMat α.1 z).val.val α.2.1 α.2.2.1) :=
    (continuous_apply α.2.2.1).comp ((continuous_apply α.2.1).comp hmat)
  rcases α with ⟨q, i, j, b⟩
  cases b
  · exact Complex.continuous_im.comp hentry
  · exact Complex.continuous_re.comp hentry

/-- Every crossing plaquette trace on `glueCfg z₁ z₂` factors as `Re Tr(A_q(z₁) * A_q(z₂)ᴴ)`. -/
private theorem crossPlaq_trace_glueCfg {M N : ℕ} [NeZero (2 * M)]
    (q : CrossPlaqIdx M) (z₁ z₂ : HalfCfg M N) :
    (NonabelianWilson.plaq (suToLinks (glueCfg z₁ z₂)).1 (suToLinks (glueCfg z₁ z₂)).2
        q.val.2 q.val.1.1 q.val.1.2).trace.re =
      ((crossPlaqMat q z₁).val.val * ((crossPlaqMat q z₂).val.val)ᴴ).trace.re := by
  rcases q with ⟨⟨⟨μ, ν⟩, x⟩, hq⟩
  have hmem := Finset.mem_filter.mp hq
  have hplanes : (μ, ν) ∈ NonabelianWilson.planes := (Finset.mem_product.mp hmem.1).1
  have hcross : isCrossPlaq M x (μ, ν) := hmem.2
  have hμ0 : μ = 0 := hcross.1
  subst hμ0
  have hMpos : 0 < M := by have := NeZero.pos (2 * M); omega
  have : Fact (1 < 2 * M) := ⟨by omega⟩
  have hν : ν ≠ 0 := by
    have hlt : (0 : Fin 4) < ν := (Finset.mem_filter.mp hplanes).2
    intro h0; rw [h0] at hlt; exact Fin.not_lt_zero _ hlt
  have hshiftν0 : NonabelianWilson.shift x ν 0 = x 0 := by
    simp [NonabelianWilson.shift, hν.symm]
  have he1 : isCrossEdge M (x, 0) := ⟨rfl, hcross.2⟩
  have he3 : isCrossEdge M (NonabelianWilson.shift x ν, 0) := by
    refine ⟨rfl, ?_⟩; dsimp only; rw [hshiftν0]; exact hcross.2
  have hnotpos1 : ¬ isPosEdge M (x, 0) := by
    simp only [isPosEdge, ↓reduceIte]; rcases hcross.2 with h | h <;> omega
  have hnotpos3 : ¬ isPosEdge M (NonabelianWilson.shift x ν, 0) := by
    simp only [isPosEdge, ↓reduceIte, hshiftν0]; rcases hcross.2 with h | h <;> omega
  by_cases hM : (x 0).val + 1 = M
  · -- Case 1: t = M - 1
    have he4 : isPosEdge M (x, ν) := by simp only [isPosEdge, hν, ↓reduceIte]; omega
    have hshift0_val : (NonabelianWilson.shift x 0 0).val = M := by
      simp only [NonabelianWilson.shift, ↓reduceIte]
      rw [ZMod.val_add, ZMod.val_one (2 * M), hM, Nat.mod_eq_of_lt (by omega)]
    have hnotpos2 : ¬ isPosEdge M (NonabelianWilson.shift x 0, ν) := by
      simp only [isPosEdge, hν, ↓reduceIte, hshift0_val]; omega
    have hnotcross2 : ¬ isCrossEdge M (NonabelianWilson.shift x 0, ν) := by
      simp only [isCrossEdge, hν, false_and, not_false_eq_true]
    have hx0_cast : x 0 + 1 = (M : ZMod (2 * M)) := by
      apply ZMod.val_injective
      rw [ZMod.val_add, ZMod.val_one (2 * M), hM, ZMod.val_natCast,
        Nat.mod_eq_of_lt (by omega : M < 2 * M)]
    have h2M : (M : ZMod (2 * M)) + (M : ZMod (2 * M)) = 0 := by
      rw [← Nat.cast_add, show M + M = 2 * M by omega, ZMod.natCast_self]
    have href2 : reflectEdge (NonabelianWilson.shift x 0, ν) = (x, ν) := by
      simp only [reflectEdge, hν, ↓reduceIte, Prod.mk.injEq, and_true]
      ext β
      by_cases hβ : β = 0
      · subst hβ
        simp only [reflectSite, NonabelianWilson.shift, Function.update_self, ↓reduceIte]
        linear_combination -2 * hx0_cast - h2M
      · simp [reflectSite, NonabelianWilson.shift, hβ]
    have hs1 : crossSign M ⟨(x, 0), he1⟩ = true := by simp [crossSign, hM]
    have hs3 : crossSign M ⟨(NonabelianWilson.shift x ν, 0), he3⟩ = true := by
      simp [crossSign, hshiftν0, hM]
    have hg1 : glueCfg z₁ z₂ (x, 0) = z₁.2 ⟨(x, 0), he1⟩ * (z₂.2 ⟨(x, 0), he1⟩)⁻¹ := by
      simp only [glueCfg, hnotpos1, he1, ↓reduceDIte, hs1, ↓reduceIte]
    have hg3 : glueCfg z₁ z₂ (NonabelianWilson.shift x ν, 0) =
        z₁.2 ⟨(NonabelianWilson.shift x ν, 0), he3⟩ *
        (z₂.2 ⟨(NonabelianWilson.shift x ν, 0), he3⟩)⁻¹ := by
      simp only [glueCfg, hnotpos3, he3, ↓reduceDIte, hs3, ↓reduceIte]
    have hg4 : glueCfg z₁ z₂ (x, ν) = z₁.1 ⟨(x, ν), he4⟩ := glueCfg_pos z₁ z₂ he4
    have hg2 : glueCfg z₁ z₂ (NonabelianWilson.shift x 0, ν) = z₂.1 ⟨(x, ν), he4⟩ := by
      simp only [glueCfg, hnotpos2, hnotcross2, ↓reduceDIte, hν, ↓reduceIte]
      exact congrArg z₂.1 (Subtype.ext href2)
    let u₁ := z₁.2 ⟨(x, 0), he1⟩
    let v₁ := z₂.2 ⟨(x, 0), he1⟩
    let u₃ := z₁.2 ⟨(NonabelianWilson.shift x ν, 0), he3⟩
    let v₃ := z₂.2 ⟨(NonabelianWilson.shift x ν, 0), he3⟩
    let U₀ := z₁.1 ⟨(x, ν), he4⟩
    let V₀ := z₂.1 ⟨(x, ν), he4⟩
    have hA1 : crossPlaqMat ⟨((0, ν), x), hq⟩ z₁ = u₁⁻¹ * U₀ * u₃ := by
      simp only [crossPlaqMat, hM, ↓reduceDIte, u₁, u₃, U₀]
    have hA2 : crossPlaqMat ⟨((0, ν), x), hq⟩ z₂ = v₁⁻¹ * V₀ * v₃ := by
      simp only [crossPlaqMat, hM, ↓reduceDIte, v₁, v₃, V₀]
    have hL : NonabelianWilson.plaq (suToLinks (glueCfg z₁ z₂)).1
        (suToLinks (glueCfg z₁ z₂)).2 x 0 ν =
        u₁.val.val *
          ((v₁⁻¹).val.val * V₀.val.val * v₃.val.val * (u₃⁻¹).val.val * (U₀⁻¹).val.val) := by
      simp only [NonabelianWilson.plaq, suToLinks, hg1, hg2, hg3, hg4,
        _root_.mul_inv_rev, inv_inv, sun_mul_val, Matrix.mul_assoc, u₁, v₁, u₃, v₃, U₀, V₀]
    have hconj1 : ((u₁⁻¹ * U₀ * u₃).val.val)ᴴ = (u₃⁻¹).val.val * (U₀⁻¹).val.val * u₁.val.val := by
      simp only [sun_mul_val, Matrix.conjTranspose_mul, ← sun_inv_val_eq_conjTranspose,
        inv_inv, Matrix.mul_assoc]
    have hR : ((v₁⁻¹ * V₀ * v₃).val.val * ((u₁⁻¹ * U₀ * u₃).val.val)ᴴ).trace.re =
        ((u₁⁻¹ * U₀ * u₃).val.val * ((v₁⁻¹ * V₀ * v₃).val.val)ᴴ).trace.re := by
      rw [← trace_conjTranspose_re ((v₁⁻¹ * V₀ * v₃).val.val * ((u₁⁻¹ * U₀ * u₃).val.val)ᴴ),
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [hA1, hA2, hL, Matrix.trace_mul_comm u₁.val.val, ← hR, hconj1]
    simp only [sun_mul_val, Matrix.mul_assoc]
  · -- Case 2: t = 2M - 1
    have hx2M : (x 0).val + 1 = 2 * M := by
      rcases hcross.2 with h | h
      · exact absurd h hM
      · exact h
    have hx0_zero : x 0 + 1 = 0 := by
      apply ZMod.val_injective
      rw [ZMod.val_add, ZMod.val_one (2 * M), hx2M, Nat.mod_self, ZMod.val_zero]
    have hshift0_zero : NonabelianWilson.shift x 0 0 = 0 := by
      simp only [NonabelianWilson.shift, ↓reduceIte, hx0_zero]
    have he2 : isPosEdge M (NonabelianWilson.shift x 0, ν) := by
      simp only [isPosEdge, hν, ↓reduceIte, hshift0_zero, ZMod.val_zero]; exact hMpos
    have hnotpos4 : ¬ isPosEdge M (x, ν) := by
      simp only [isPosEdge, hν, ↓reduceIte]; omega
    have hnotcross4 : ¬ isCrossEdge M (x, ν) := by
      simp only [isCrossEdge, hν, false_and, not_false_eq_true]
    have href4 : reflectEdge (x, ν) = (NonabelianWilson.shift x 0, ν) := by
      simp only [reflectEdge, hν, ↓reduceIte, Prod.mk.injEq, and_true]
      ext β
      by_cases hβ : β = 0
      · subst hβ
        simp only [reflectSite, NonabelianWilson.shift, Function.update_self, ↓reduceIte]
        linear_combination -2 * hx0_zero
      · simp [reflectSite, NonabelianWilson.shift, hβ]
    have hs1 : crossSign M ⟨(x, 0), he1⟩ = false := by simp [crossSign, hM]
    have hs3 : crossSign M ⟨(NonabelianWilson.shift x ν, 0), he3⟩ = false := by
      simp [crossSign, hshiftν0, hM]
    have hg1 : glueCfg z₁ z₂ (x, 0) = z₂.2 ⟨(x, 0), he1⟩ * (z₁.2 ⟨(x, 0), he1⟩)⁻¹ := by
      simp only [glueCfg, hnotpos1, he1, ↓reduceDIte, hs1, Bool.false_eq_true, ↓reduceIte]
    have hg3 : glueCfg z₁ z₂ (NonabelianWilson.shift x ν, 0) =
        z₂.2 ⟨(NonabelianWilson.shift x ν, 0), he3⟩ *
        (z₁.2 ⟨(NonabelianWilson.shift x ν, 0), he3⟩)⁻¹ := by
      simp only [glueCfg, hnotpos3, he3, ↓reduceDIte, hs3, Bool.false_eq_true, ↓reduceIte]
    have hg2 : glueCfg z₁ z₂ (NonabelianWilson.shift x 0, ν) =
        z₁.1 ⟨(NonabelianWilson.shift x 0, ν), he2⟩ := glueCfg_pos z₁ z₂ he2
    have hg4 : glueCfg z₁ z₂ (x, ν) = z₂.1 ⟨(NonabelianWilson.shift x 0, ν), he2⟩ := by
      simp only [glueCfg, hnotpos4, hnotcross4, ↓reduceDIte, hν, ↓reduceIte]
      exact congrArg z₂.1 (Subtype.ext href4)
    let u₁ := z₁.2 ⟨(x, 0), he1⟩
    let v₁ := z₂.2 ⟨(x, 0), he1⟩
    let u₃ := z₁.2 ⟨(NonabelianWilson.shift x ν, 0), he3⟩
    let v₃ := z₂.2 ⟨(NonabelianWilson.shift x ν, 0), he3⟩
    let U₀ := z₁.1 ⟨(NonabelianWilson.shift x 0, ν), he2⟩
    let V₀ := z₂.1 ⟨(NonabelianWilson.shift x 0, ν), he2⟩
    have hA1 : crossPlaqMat ⟨((0, ν), x), hq⟩ z₁ = u₁⁻¹ * U₀ * u₃ := by
      simp only [crossPlaqMat, hM, ↓reduceDIte, u₁, u₃, U₀]
    have hA2 : crossPlaqMat ⟨((0, ν), x), hq⟩ z₂ = v₁⁻¹ * V₀ * v₃ := by
      simp only [crossPlaqMat, hM, ↓reduceDIte, v₁, v₃, V₀]
    have hL : NonabelianWilson.plaq (suToLinks (glueCfg z₁ z₂)).1
        (suToLinks (glueCfg z₁ z₂)).2 x 0 ν =
        v₁.val.val *
          ((u₁⁻¹).val.val * U₀.val.val * u₃.val.val * (v₃⁻¹).val.val * (V₀⁻¹).val.val) := by
      simp only [NonabelianWilson.plaq, suToLinks, hg1, hg2, hg3, hg4,
        _root_.mul_inv_rev, inv_inv, sun_mul_val, Matrix.mul_assoc, u₁, v₁, u₃, v₃, U₀, V₀]
    have hconj2 : ((v₁⁻¹ * V₀ * v₃).val.val)ᴴ = (v₃⁻¹).val.val * (V₀⁻¹).val.val * v₁.val.val := by
      simp only [sun_mul_val, Matrix.conjTranspose_mul, ← sun_inv_val_eq_conjTranspose,
        inv_inv, Matrix.mul_assoc]
    rw [hA1, hA2, hL, Matrix.trace_mul_comm v₁.val.val, hconj2]
    simp only [sun_mul_val, Matrix.mul_assoc]

/-- The negated crossing action on `glueCfg z₁ z₂` decomposes as a constant plus a separable
positive-semidefinite kernel `∑ α, β * φ_α(z₁) * φ_α(z₂)`. -/
private theorem neg_suActionCross_glueCfg {M N : ℕ} [NeZero (2 * M)]
    (β : ℝ) (z₁ z₂ : HalfCfg M N) :
    -(suActionCross β (glueCfg z₁ z₂)) =
      -(β * ((crossPlaqFinset M).card : ℝ) * (Fintype.card (Fin N) : ℝ)) +
      ∑ α : CrossPlaqIdx M × (Fin N × Fin N × Bool),
        β * crossPlaqPhi α z₁ * crossPlaqPhi α z₂ := by
  unfold suActionCross
  have hsum :
      (∑ p ∈ NonabelianWilson.planes, ∑ x : Fin 4 → ZMod (2 * M),
        if isCrossPlaq M x p then suPlaqTerm (glueCfg z₁ z₂) x p else 0) =
      ∑ q : CrossPlaqIdx M, suPlaqTerm (glueCfg z₁ z₂) q.val.2 q.val.1 := by
    rw [← Finset.sum_product', ← Finset.sum_filter]
    exact (Finset.sum_coe_sort (crossPlaqFinset M)
      (fun px => suPlaqTerm (glueCfg z₁ z₂) px.2 px.1)).symm
  rw [hsum]
  have hsplit :
      -(β * ∑ q : CrossPlaqIdx M, suPlaqTerm (glueCfg z₁ z₂) q.val.2 q.val.1) =
      -(β * ((crossPlaqFinset M).card : ℝ) * (Fintype.card (Fin N) : ℝ)) +
      ∑ q : CrossPlaqIdx M,
        β * (NonabelianWilson.plaq (suToLinks (glueCfg z₁ z₂)).1
          (suToLinks (glueCfg z₁ z₂)).2 q.val.2 q.val.1.1 q.val.1.2).trace.re := by
    simp only [suPlaqTerm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, nsmul_eq_mul, mul_sub, Finset.mul_sum]
    ring
  rw [hsplit]
  congr 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [crossPlaq_trace_glueCfg q z₁ z₂, trace_mul_conjTranspose_re, Finset.mul_sum]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool]
  simp only [crossPlaqPhi, ↓reduceIte, Bool.false_eq_true]
  ring

private noncomputable def halfObsWeight {M N : ℕ} [NeZero (2 * M)]
    (β : ℝ) (F : SUCfg (2 * M) N → ℝ) (z : HalfCfg M N) : ℝ :=
  F (glueCfg z z) * Real.exp (-(suActionPlus β (glueCfg z z)))

private theorem continuous_halfObsWeight {M N : ℕ} [NeZero (2 * M)]
    (β : ℝ) {F : SUCfg (2 * M) N → ℝ} (hF_cont : Continuous F) :
    Continuous (halfObsWeight β F) := by
  unfold halfObsWeight
  have hdiag : Continuous (fun z : HalfCfg M N => glueCfg z z) := by
    refine continuous_pi fun e => ?_
    unfold glueCfg
    split_ifs
    · exact (continuous_apply _).comp continuous_fst
    · exact ((continuous_apply _).comp continuous_snd).mul
        (((continuous_apply _).comp continuous_snd).inv)
    · exact ((continuous_apply _).comp continuous_snd).mul
        (((continuous_apply _).comp continuous_snd).inv)
    · exact ((continuous_apply _).comp continuous_fst).inv
    · exact (continuous_apply _).comp continuous_fst
  exact (hF_cont.comp hdiag).mul
    (Real.continuous_exp.comp ((continuous_suActionPlus β).comp hdiag).neg)

private theorem suExpect_integrand_glueCfg {M N : ℕ} [NeZero (2 * M)]
    (β : ℝ) {F : SUCfg (2 * M) N → ℝ} (hF_pos : SupportedOnPos M F)
    (z : HalfCfg M N × HalfCfg M N) :
    F (glueCfg z.1 z.2) * F (suReflect (glueCfg z.1 z.2)) *
      suBoltzmann (L := 2 * M) (N := N) β (glueCfg z.1 z.2) =
    Real.exp (-(β * ((crossPlaqFinset M).card : ℝ) * (Fintype.card (Fin N) : ℝ))) *
      (halfObsWeight β F z.1 * halfObsWeight β F z.2 *
        Real.exp (∑ α : CrossPlaqIdx M × (Fin N × Fin N × Bool),
          β * crossPlaqPhi α z.1 * crossPlaqPhi α z.2)) := by
  rcases z with ⟨z₁, z₂⟩
  have hF1 : F (glueCfg z₁ z₂) = F (glueCfg z₁ z₁) :=
    hF_pos _ _ fun e he => by rw [glueCfg_pos z₁ z₂ he, glueCfg_pos z₁ z₁ he]
  have hF2 : F (suReflect (glueCfg z₁ z₂)) = F (glueCfg z₂ z₂) :=
    hF_pos _ _ fun e he => by rw [suReflect_glueCfg_pos z₁ z₂ he, glueCfg_pos z₂ z₂ he]
  have hS1 : suActionPlus β (glueCfg z₁ z₂) = suActionPlus β (glueCfg z₁ z₁) :=
    suActionPlus_supportedOnPos β _ _ fun e he => by
      rw [glueCfg_pos z₁ z₂ he, glueCfg_pos z₁ z₁ he]
  have hS2 : suActionPlus β (suReflect (glueCfg z₁ z₂)) = suActionPlus β (glueCfg z₂ z₂) :=
    suActionPlus_supportedOnPos β _ _ fun e he => by
      rw [suReflect_glueCfg_pos z₁ z₂ he, glueCfg_pos z₂ z₂ he]
  rw [hF1, hF2, suBoltzmann, suAction_split β (glueCfg z₁ z₂), hS1, hS2]
  rw [neg_add, neg_add, neg_suActionCross_glueCfg β z₁ z₂]
  rw [Real.exp_add, Real.exp_add, Real.exp_add]
  unfold halfObsWeight
  generalize F (glueCfg z₁ z₁) = f1
  generalize F (glueCfg z₂ z₂) = f2
  generalize Real.exp (-suActionPlus β (glueCfg z₁ z₁)) = e1
  generalize Real.exp (-suActionPlus β (glueCfg z₂ z₂)) = e2
  generalize Real.exp (-(β * ((crossPlaqFinset M).card : ℝ) * (Fintype.card (Fin N) : ℝ))) = ec
  generalize Real.exp (∑ α : CrossPlaqIdx M × (Fin N × Fin N × Bool),
    β * crossPlaqPhi α z₁ * crossPlaqPhi α z₂) = ek
  ring

set_option maxHeartbeats 800000 in
-- BorelSpace/CompactSpace/Fintype instance synthesis on HalfCfg M N × CrossPlaqIdx M
/-- **4D `SU(N)` Wilson Osterwalder–Schrader reflection positivity** (`β ≥ 0`):
for any continuous observable `F : SUCfg (2 * M) N → ℝ` supported on the positive time-half `E_+`,
`⟨F · Θ F⟩_{2M, N, β} ≥ 0`. -/
theorem suExpect_mul_reflect_nonneg {M N : ℕ} [NeZero (2 * M)]
    {β : ℝ} (hβ : 0 ≤ β)
    {F : SUCfg (2 * M) N → ℝ} (hF_cont : Continuous F) (hF_pos : SupportedOnPos M F) :
    0 ≤ suExpect (L := 2 * M) (N := N) β (fun U => F U * F (suReflect U)) := by
  unfold suExpect
  refine mul_nonneg (inv_nonneg.mpr (le_of_lt (suPartition_pos (2 * M) N β))) ?_
  have hΦ : Continuous (fun U : SUCfg (2 * M) N =>
      F U * F (suReflect U) * suBoltzmann (L := 2 * M) (N := N) β U) :=
    (hF_cont.mul (hF_cont.comp continuous_suReflect)).mul (suBoltzmann_continuous β)
  rw [suHaarProd_integral_eq_halfHaar_prod _ hΦ]
  rw [MeasureTheory.integral_congr_ae
    (Filter.Eventually.of_forall (suExpect_integrand_glueCfg β hF_pos))]
  rw [MeasureTheory.integral_const_mul]
  refine mul_nonneg (le_of_lt (Real.exp_pos _)) ?_
  have : BorelSpace ({e : Edge (2 * M) // isPosEdge M e} → SUN N) := Pi.borelSpace
  have : BorelSpace ({e : Edge (2 * M) // isCrossEdge M e} → SUN N) := Pi.borelSpace
  exact integral_prod_mul_exp_kernel_nonneg (halfHaar M N)
    (halfObsWeight β F) (continuous_halfObsWeight β hF_cont)
    (fun _ => β) (fun _ => hβ) crossPlaqPhi continuous_crossPlaqPhi

end YangMills.DualBook
