/-
  IV3 — THE INHERITED LAWS
  R441 stone 4 of 6, against IV1 (ec0b4ca), IV2b (aa0d03b), and IV2 (e0e6008).

  Passes three finite-volume laws across the Prokhorov subsequence limit:
    1. `iv3_translation_invariant` — infinite time-translation invariance
    2. `iv3_reflection_invariant`  — infinite time-reflection invariance (Θ_∞)
    3. `iv3_os_positivity`         — OS reflection positivity on positive-time cylinders
-/

import YangMills.DualBook.SUOSInfiniteMeasure
import YangMills.DualBook.SUTransferMatrix

open MeasureTheory Filter Topology

namespace YangMills.DualBook

/-! ## The infinite time-shift family (ℤ-lifts of `SUTransferMatrix`) -/

/-- Infinite site shift in the time direction: `x 0 ↦ x 0 + τ`. -/
def shiftISite (τ : ℤ) (x : Fin 4 → ℤ) : Fin 4 → ℤ :=
  Function.update x 0 (x 0 + τ)

/-- Infinite edge shift: shifts the base site and preserves direction. -/
def shiftIEdge (τ : ℤ) (e : IEdge) : IEdge :=
  (shiftISite τ e.1, e.2)

/-- Infinite configuration shift `T_∞(τ)`. -/
def suIShift (τ : ℤ) {N : ℕ} (W : IOSCfg N) : IOSCfg N :=
  fun e => W (shiftIEdge τ e)

/-- The `ZMod (2 * M)` cast commutes with the site shift. -/
theorem toZModSite_shiftISite (M : ℕ) [NeZero (2 * M)] (τ : ℤ) (x : Fin 4 → ℤ) :
    toZModSite M (shiftISite τ x) = shiftSite (τ : ZMod (2 * M)) (toZModSite M x) := by
  funext j
  by_cases hj : j = 0
  · subst hj
    simp [toZModSite, shiftISite, shiftSite]
  · simp [toZModSite, shiftISite, shiftSite, Function.update_of_ne hj]

/-- The `ZMod (2 * M)` cast commutes with the edge shift. -/
theorem toZModSite_shiftIEdge (M : ℕ) [NeZero (2 * M)] (τ : ℤ) (e : IEdge) :
    (toZModSite M (shiftIEdge τ e).1, (shiftIEdge τ e).2)
      = shiftEdge (τ : ZMod (2 * M)) (toZModSite M e.1, e.2) := by
  simp only [shiftIEdge, shiftEdge]
  exact Prod.ext (toZModSite_shiftISite M τ e.1) rfl

/-- `suIShift τ` is continuous on `IOSCfg N`. -/
theorem iv3_suIShift_cont {N : ℕ} (τ : ℤ) :
    Continuous (suIShift (τ := τ) (N := N)) :=
  continuous_pi fun _ => continuous_apply _

/-- Per-observable shift-support condition (T4): every edge of `s` and its shift
lie in the symmetric fundamental domain `[-M, M)⁴`. -/
def WellInsideShift (τ : ℤ) (M : ℕ) (s : Finset IEdge) : Prop :=
  ∀ e ∈ s, inSymDom M e.1 ∧ inSymDom M (shiftIEdge τ e).1

/-- Pointwise shift read-off on the symmetric domain. -/
theorem iv3_shift_point {M N : ℕ} [NeZero (2 * M)] {τ : ℤ}
    {U : SUCfg (2 * M) N} {e : IEdge}
    (h1 : inSymDom M e.1) (h2 : inSymDom M (shiftIEdge τ e).1) :
    suIShift τ (suWrap U) e = suWrap (suShift (τ : ZMod (2 * M)) U) e := by
  simp only [suIShift, suWrap, suShift, ite_eq_left h1, ite_eq_left h2]
  rw [toZModSite_shiftIEdge M τ e]

/-- THE SHIFT READ-OFF: for a cylinder observable supported well inside the box,
the infinite shift read through the wrap equals the torus shift's read. -/
theorem iv3_shift_read {M N : ℕ} [NeZero (2 * M)] {τ : ℤ} {s : Finset IEdge}
    {F : IOSCfg N → ℝ} (hcyl : IsCylinderOn N s F)
    (hwell : WellInsideShift τ M s) (U : SUCfg (2 * M) N) :
    F (suIShift τ (suWrap U)) = F (suWrap (suShift (τ : ZMod (2 * M)) U)) :=
  hcyl _ _ fun e he => iv3_shift_point (hwell e he).1 (hwell e he).2

/-! ## Growing-box eventuality (T4, per-observable) -/

/-- A finite edge set has bounded site coordinates. -/
theorem iv3_site_bound (s : Finset IEdge) :
    ∃ C : ℕ, ∀ e ∈ s, ∀ j, (e.1 j).natAbs ≤ C := by
  refine ⟨s.sup (fun e => Finset.univ.sup (fun j => (e.1 j).natAbs)), ?_⟩
  intro e he j
  exact Finset.le_sup_of_le he (Finset.le_sup_of_le (Finset.mem_univ j) (le_refl _))

/-- General eventuality: if `g` maps `s` to bounded site coordinates, then for
all sufficiently large `k`, every `e ∈ s` and `g e` lie in `[-k-1, k+1)⁴`. -/
theorem iv3_eventually_inSymDom {s : Finset IEdge} {g : IEdge → IEdge}
    (hg : ∃ C : ℕ, ∀ e ∈ s, ∀ j, ((g e).1 j).natAbs ≤ C) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ e ∈ s,
      inSymDom (k + 1) e.1 ∧ inSymDom (k + 1) (g e).1 := by
  obtain ⟨C, hC⟩ := hg
  obtain ⟨C₀, hC₀⟩ := iv3_site_bound s
  refine ⟨max C₀ C + 1, fun k hk e he => ?_⟩
  constructor <;> intro j
  · have h1 := hC₀ e he j
    omega
  · have h2 := hC e he j
    omega

/-- Shift eventuality: `WellInsideShift τ (k + 1) s` holds for all large `k`. -/
theorem iv3_well_inside_shift_eventually (τ : ℤ) (s : Finset IEdge) :
    ∃ K : ℕ, ∀ k ≥ K, WellInsideShift τ (k + 1) s := by
  obtain ⟨C, hC⟩ := iv3_site_bound s
  refine iv3_eventually_inSymDom (s := s) (g := shiftIEdge τ) ⟨C + τ.natAbs, ?_⟩
  intro e he j
  by_cases hj : j = 0
  · subst hj
    have h0 := hC e he 0
    simp only [shiftIEdge, shiftISite, Function.update_self]
    omega
  · have hj' := hC e he j
    simp only [shiftIEdge, shiftISite, Function.update_of_ne hj]
    omega

/-- Reflection eventuality: `WellInside (k + 1) s` holds for all large `k`. -/
theorem iv3_well_inside_reflect_eventually (s : Finset IEdge) :
    ∃ K : ℕ, ∀ k ≥ K, WellInside (k + 1) s := by
  obtain ⟨C, hC⟩ := iv3_site_bound s
  refine iv3_eventually_inSymDom (s := s) (g := reflectIEdge) ⟨C + 2, ?_⟩
  intro e he j
  by_cases hj : j = 0
  · subst hj
    have h0 := hC e he 0
    by_cases h0e : e.2 = 0
    · simp only [reflectIEdge, ite_eq_left h0e, Function.update_self]
      omega
    · simp only [reflectIEdge, ite_eq_right h0e, reflectISite, Function.update_self]
      omega
  · have hj' := hC e he j
    by_cases h0e : e.2 = 0
    · simp only [reflectIEdge, ite_eq_left h0e, Function.update_of_ne hj]
      omega
    · simp only [reflectIEdge, ite_eq_right h0e, reflectISite, Function.update_of_ne hj]
      omega

/-- Strictly monotone sequences on `ℕ` dominate the identity: `k ≤ φ k`. -/
theorem iv3_strictMono_le {φ : ℕ → ℕ} (hφ : StrictMono φ) (k : ℕ) : k ≤ φ k :=
  hφ.id_le k

/-- Positive-time support bridge: if `s` lies in the positive time half-space
(`0 ≤ e.1 0`) and `e.1 0 + 1 < M` for all `e ∈ s`, then `fun U => F (suWrap U)`
satisfies the torus `SupportedOnPos M` predicate. -/
theorem iv3_wrap_supportedOnPos {M N : ℕ} [NeZero (2 * M)] {s : Finset IEdge}
    {F : IOSCfg N → ℝ} (hcyl : IsCylinderOn N s F)
    (hpos : ∀ e ∈ s, 0 ≤ e.1 0)
    (hroom : ∀ e ∈ s, e.1 0 + 1 < (M : ℤ)) :
    SupportedOnPos M (fun U : SUCfg (2 * M) N => F (suWrap U)) := by
  intro U V hUV
  refine iv2b_wrap_supported hcyl U V fun e he => ?_
  apply hUV
  have h0 := hpos e he
  have hr := hroom e he
  have hcast : (toZModSite M e.1 0).val = (e.1 0).toNat := by
    simp only [toZModSite]
    have hlt : (e.1 0).toNat < 2 * M := by omega
    have heq : (e.1 0 : ZMod (2 * M)) = ((e.1 0).toNat : ZMod (2 * M)) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
    rw [heq, ZMod.val_natCast_of_lt hlt]
  simp only [isPosEdge, hcast]
  split_ifs <;> omega

/-! ## Item 0: Translation invariance -/

/-- THE FIRST INHERITED LAW: the limit pairing is invariant under infinite
time-translation `suIShift τ` on every continuous cylinder observable. -/
theorem iv3_translation_invariant {N : ℕ} {β : ℝ}
    {ν : ProbabilityMeasure (IOSCfg N)} {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hconv : Tendsto (fun k => iv2_nuM_seq N β (φ k)) atTop (𝓝 ν))
    {s : Finset IEdge} {F : IOSCfg N → ℝ} (hF : Continuous F)
    (hcyl : IsCylinderOn N s F) (τ : ℤ) :
    ∫ W, F (suIShift τ W) ∂((ν : Measure (IOSCfg N)))
      = ∫ W, F W ∂((ν : Measure (IOSCfg N))) := by
  have hFs : Continuous (fun W => F (suIShift τ W)) := hF.comp (iv3_suIShift_cont τ)
  have hlims := iv2_subseq_integral hconv (BoundedContinuousFunction.mkOfCompact ⟨_, hFs⟩)
  have hlim := iv2_subseq_integral hconv (BoundedContinuousFunction.mkOfCompact ⟨F, hF⟩)
  obtain ⟨K, hK⟩ := iv3_well_inside_shift_eventually τ s
  have heq : (fun k => ∫ X, F (suIShift τ X) ∂((iv2_nuM_seq N β (φ k) : Measure (IOSCfg N))))
      =ᶠ[atTop] (fun k => ∫ X, F X ∂((iv2_nuM_seq N β (φ k) : Measure (IOSCfg N)))) := by
    refine eventually_atTop.2 ⟨K, fun k hk => ?_⟩
    have : NeZero (2 * (φ k + 1)) := ⟨by positivity⟩
    have hwell : WellInsideShift τ (φ k + 1) s :=
      hK (φ k) (le_trans hk (iv3_strictMono_le hφ k))
    change ∫ X, F (suIShift τ X) ∂((iv2_nuM (M := φ k + 1) (N := N) β : Measure (IOSCfg N)))
        = ∫ X, F X ∂((iv2_nuM (M := φ k + 1) (N := N) β : Measure (IOSCfg N)))
    rw [iv2_nuM_int (M := φ k + 1) β hFs, iv2_nuM_int (M := φ k + 1) β hF]
    have hfun : (fun U : SUCfg (2 * (φ k + 1)) N => F (suIShift τ (suWrap U)))
        = (fun U => F (suWrap (suShift (τ : ZMod (2 * (φ k + 1))) U))) :=
      funext fun U => iv3_shift_read hcyl hwell U
    rw [hfun]
    exact suExpect_shift β _ (fun U => F (suWrap U))
  exact tendsto_nhds_unique (hlims.congr' heq) hlim

/-! ## Item 1: Reflection invariance -/

/-- THE SECOND INHERITED LAW: the limit pairing is invariant under infinite
time-reflection `suIReflect` (t ↦ −1−t, T2 locked) on every continuous
cylinder observable. -/
theorem iv3_reflection_invariant {N : ℕ} {β : ℝ}
    {ν : ProbabilityMeasure (IOSCfg N)} {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hconv : Tendsto (fun k => iv2_nuM_seq N β (φ k)) atTop (𝓝 ν))
    {s : Finset IEdge} {F : IOSCfg N → ℝ} (hF : Continuous F)
    (hcyl : IsCylinderOn N s F) :
    ∫ W, F (suIReflect W) ∂((ν : Measure (IOSCfg N)))
      = ∫ W, F W ∂((ν : Measure (IOSCfg N))) := by
  have hFr : Continuous (fun W => F (suIReflect W)) := hF.comp iv2b_ireflect_cont
  have hlimr := iv2_subseq_integral hconv (BoundedContinuousFunction.mkOfCompact ⟨_, hFr⟩)
  have hlim := iv2_subseq_integral hconv (BoundedContinuousFunction.mkOfCompact ⟨F, hF⟩)
  obtain ⟨K, hK⟩ := iv3_well_inside_reflect_eventually s
  have heq : (fun k => ∫ X, F (suIReflect X) ∂((iv2_nuM_seq N β (φ k) : Measure (IOSCfg N))))
      =ᶠ[atTop] (fun k => ∫ X, F X ∂((iv2_nuM_seq N β (φ k) : Measure (IOSCfg N)))) := by
    refine eventually_atTop.2 ⟨K, fun k hk => ?_⟩
    have : NeZero (2 * (φ k + 1)) := ⟨by positivity⟩
    have hwell : WellInside (φ k + 1) s :=
      hK (φ k) (le_trans hk (iv3_strictMono_le hφ k))
    change ∫ X, F (suIReflect X) ∂((iv2_nuM (M := φ k + 1) (N := N) β : Measure (IOSCfg N)))
        = ∫ X, F X ∂((iv2_nuM (M := φ k + 1) (N := N) β : Measure (IOSCfg N)))
    rw [iv2_nuM_int (M := φ k + 1) β hFr, iv2_nuM_int (M := φ k + 1) β hF]
    have hfun : (fun U : SUCfg (2 * (φ k + 1)) N => F (suIReflect (suWrap U)))
        = (fun U => F (suWrap (suReflect U))) :=
      funext fun U => iv2b_read hcyl hwell U
    rw [hfun]
    exact suExpect_reflect β (fun U => F (suWrap U))
  exact tendsto_nhds_unique (hlimr.congr' heq) hlim

/-! ## Item 2: OS reflection positivity — the mirror's law crosses -/

/-- THE MIRROR'S LAW, CROSSED: `0 ≤ ∫ W, F W * F (suIReflect W) ∂ν` for every
continuous cylinder observable supported in the positive-time half-space
(`0 ≤ e.1 0`) and `0 ≤ β`. -/
theorem iv3_os_positivity {N : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    {ν : ProbabilityMeasure (IOSCfg N)} {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hconv : Tendsto (fun k => iv2_nuM_seq N β (φ k)) atTop (𝓝 ν))
    {s : Finset IEdge} {F : IOSCfg N → ℝ} (hF : Continuous F)
    (hcyl : IsCylinderOn N s F) (hpos : ∀ e ∈ s, 0 ≤ e.1 0) :
    0 ≤ ∫ W, F W * F (suIReflect W) ∂((ν : Measure (IOSCfg N))) := by
  have hG : Continuous (fun W => F W * F (suIReflect W)) :=
    hF.mul (hF.comp iv2b_ireflect_cont)
  have hlim := iv2_subseq_integral hconv (BoundedContinuousFunction.mkOfCompact ⟨_, hG⟩)
  obtain ⟨K₁, hK₁⟩ := iv3_well_inside_reflect_eventually s
  obtain ⟨C, hC⟩ := iv3_site_bound s
  refine ge_of_tendsto hlim (eventually_atTop.2 ⟨max K₁ (C + 1), fun k hk => ?_⟩)
  have : NeZero (2 * (φ k + 1)) := ⟨by positivity⟩
  have hφk : max K₁ (C + 1) ≤ φ k := le_trans hk (iv3_strictMono_le hφ k)
  have hwell : WellInside (φ k + 1) s := hK₁ (φ k) (le_trans (le_max_left _ _) hφk)
  have hroom : ∀ e ∈ s, e.1 0 + 1 < ((φ k + 1 : ℕ) : ℤ) := by
    intro e he
    have h0 := hC e he 0
    have hC' : C + 1 ≤ φ k := le_trans (le_max_right _ _) hφk
    omega
  change 0 ≤ ∫ X, F X * F (suIReflect X) ∂((iv2_nuM (M := φ k + 1) (N := N) β : Measure (IOSCfg N)))
  rw [iv2_nuM_int (M := φ k + 1) β hG, iv2b_expect_read hcyl hwell β]
  exact suExpect_mul_reflect_nonneg hβ (hF.comp iv2b_wrap_cont)
    (iv3_wrap_supportedOnPos hcyl hpos hroom)

end YangMills.DualBook
