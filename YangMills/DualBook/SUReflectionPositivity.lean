import YangMills.DualBook.SUWilsonMeasure

/-! # Step 2b: 4D SU(N) Wilson Expectation & Time-Reflection Θ -/

namespace YangMills.DualBook

open MeasureTheory Matrix
open scoped Pointwise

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



end YangMills.DualBook
