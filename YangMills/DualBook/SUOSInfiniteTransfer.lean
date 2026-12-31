/-
  IV5 — THE TRANSFER SEMIGROUP AND THE CONTRACTION ON THE INFINITE LATTICE
  R441 stone 6 of 6, against IV1 (ec0b4ca), IV2b (aa0d03b), IV2 (e0e6008),
  IV3 (2194c68), and IV4 (8c3f2d1).

  Delivers:
    0. `iv5_time_shift`         — T(τ) on Ω, continuous and measurable
    1. `iv5_semigroup`          — T(τ + σ) = T(τ) ∘ T(σ)
    2. `iv5_reflection_commute` — Θ_∞ ∘ T(τ) = T(-τ) ∘ Θ_∞ (T2) & adjoint law
    3. `iv5_contraction` / `iv5_contraction_norm` — ‖T(τ)q‖ ≤ ‖q‖ on the OS Core
    4. `iv5_TQuot` / `iv5_extension` — room-free quotient lift & L² isometry
-/

import YangMills.DualBook.SUOSInfiniteHilbert

open MeasureTheory Filter Topology ContinuousMap

namespace YangMills.DualBook

/-! ## Pointwise semigroup & mirror-commute identities (B34, B35) -/

theorem iv5_shift_add {N : ℕ} (σ τ : ℤ) (W : IOSCfg N) :
    suIShift σ (suIShift τ W) = suIShift (σ + τ) W := by
  funext e
  simp only [suIShift, shiftIEdge, shiftISite]
  congr 1
  exact Prod.ext (by
    funext j
    by_cases hj : j = 0
    · subst hj; simp [add_assoc]
    · simp [Function.update_of_ne hj]) rfl

theorem iv5_shift_zero {N : ℕ} (W : IOSCfg N) : suIShift 0 W = W := by
  funext e
  simp only [suIShift, shiftIEdge, shiftISite]
  congr 1
  exact Prod.ext (by
    funext j
    by_cases hj : j = 0
    · subst hj; simp
    · simp [Function.update_of_ne hj]) rfl

theorem iv5_shift_cancel {N : ℕ} (τ : ℤ) (W : IOSCfg N) :
    suIShift (-τ) (suIShift τ W) = W := by
  rw [iv5_shift_add (-τ) τ W, neg_add_cancel, iv5_shift_zero]

theorem iv5_shift_double {N : ℕ} (τ : ℤ) (W : IOSCfg N) :
    suIShift τ (suIShift τ W) = suIShift (2 * τ) W := by
  rw [iv5_shift_add τ τ W, two_mul]

/-- ITEM 2's pointwise seat (T2): `Θ_∞ ∘ T(τ) = T(-τ) ∘ Θ_∞`, including temporal inversion. -/
theorem iv5_reflection_commute {N : ℕ} (τ : ℤ) (W : IOSCfg N) :
    suIReflect (suIShift τ W) = suIShift (-τ) (suIReflect W) := by
  funext e
  have hEdge : shiftIEdge τ (reflectIEdge e) = reflectIEdge (shiftIEdge (-τ) e) := by
    rcases e with ⟨x, μ⟩
    by_cases h0 : μ = 0
    · subst h0
      simp only [reflectIEdge, shiftIEdge, shiftISite, ↓reduceIte, Prod.mk.injEq, and_true]
      funext j
      by_cases hj : j = 0
      · subst hj; simp; omega
      · simp [Function.update_of_ne hj]
    · simp only [reflectIEdge, shiftIEdge, shiftISite, reflectISite, h0, ↓reduceIte,
        Prod.mk.injEq, and_true]
      funext j
      by_cases hj : j = 0
      · subst hj; simp; omega
      · simp [Function.update_of_ne hj]
  simp only [suIReflect, suIShift]
  have h2 : (shiftIEdge (-τ) e).2 = e.2 := rfl
  rw [h2]
  split_ifs <;> rw [hEdge]

theorem iv5_shift_reflect' {N : ℕ} (τ : ℤ) (W : IOSCfg N) :
    suIReflect (suIShift (-τ) W) = suIShift τ (suIReflect W) := by
  rw [iv5_reflection_commute (-τ) W, neg_neg]

/-! ## ITEM 0 & Transfer action on observables -/

/-- ITEM 0: `suIShift τ` is continuous and measurable on `IOSCfg N`. -/
theorem iv5_time_shift {N : ℕ} (τ : ℤ) :
    Continuous (suIShift (N := N) τ) ∧ Measurable (suIShift (N := N) τ) :=
  ⟨iv3_suIShift_cont τ, (iv3_suIShift_cont τ).measurable⟩

/-- Pullback transfer action: `(iv5_T τ F) W = F (suIShift τ W)`. -/
def iv5_T {N : ℕ} (τ : ℤ) (F : IOSCfg N → ℂ) : IOSCfg N → ℂ :=
  fun W => F (suIShift τ W)

theorem iv5_T_cont {N : ℕ} (τ : ℤ) {F : IOSCfg N → ℂ} (hF : Continuous F) :
    Continuous (iv5_T τ F) :=
  hF.comp (iv3_suIShift_cont τ)

/-- ITEM 1: semigroup law `T(τ + σ) = T(τ) ∘ T(σ)` on observables. -/
theorem iv5_semigroup {N : ℕ} (τ σ : ℤ) (F : IOSCfg N → ℂ) :
    iv5_T (τ + σ) F = iv5_T τ (iv5_T σ F) := by
  funext W
  show F (suIShift (τ + σ) W) = F (suIShift σ (suIShift τ W))
  rw [iv5_shift_add σ τ W, add_comm σ τ]

/-- ITEM 2's observable form: `(T(τ)F) ∘ Θ_∞ = T(-τ)(F ∘ Θ_∞)`. -/
theorem iv5_T_reflect {N : ℕ} (τ : ℤ) (F : IOSCfg N → ℂ) (W : IOSCfg N) :
    iv5_T τ F (suIReflect W) = iv5_T (-τ) (fun V => F (suIReflect V)) W := by
  show F (suIShift τ (suIReflect W)) = F (suIReflect (suIShift (-τ) W))
  rw [iv5_shift_reflect' τ W]

/-- B37: forward time shift preserves `PosCylSpace N`. -/
theorem iv5_posCyl_shift {N : ℕ} {τ : ℤ} (hτ : 0 ≤ τ) {F : IOSCfg N → ℂ}
    (hF : F ∈ PosCylSpace N) : iv5_T τ F ∈ PosCylSpace N := by
  obtain ⟨s, ⟨hFc, hs1, hs2⟩, hps⟩ := hF
  refine ⟨s.image (shiftIEdge τ), ⟨hFc.comp (iv3_suIShift_cont τ), ?_, ?_⟩, ?_⟩
  · intro W W' h
    exact hs1 (suIShift τ W) (suIShift τ W') fun e he =>
      h (shiftIEdge τ e) (Finset.mem_image_of_mem (shiftIEdge τ) he)
  · intro W W' h
    exact hs2 (suIShift τ W) (suIShift τ W') fun e he =>
      h (shiftIEdge τ e) (Finset.mem_image_of_mem (shiftIEdge τ) he)
  · intro e' he'
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp he'
    have h0 := hps e he
    simp only [shiftIEdge, shiftISite, Function.update_self]
    omega

/-! ## Carried laws & Stone–Weierstrass shift extension -/

section CarriedLaws

variable {N : ℕ} {ν : ProbabilityMeasure (IOSCfg N)}

variable (hshift : ∀ (τ : ℤ) {s : Finset IEdge} {F : IOSCfg N → ℝ},
    Continuous F → IsCylinderOn N s F →
    ∫ W, F (suIShift τ W) ∂((ν : Measure (IOSCfg N))) = ∫ W, F W ∂((ν : Measure (IOSCfg N))))

variable (hrefl : ∀ {s : Finset IEdge} {F : IOSCfg N → ℝ},
    Continuous F → IsCylinderOn N s F →
    ∫ W, F (suIReflect W) ∂((ν : Measure (IOSCfg N))) = ∫ W, F W ∂((ν : Measure (IOSCfg N))))

variable (hposlaw : ∀ {s : Finset IEdge} {F : IOSCfg N → ℝ},
    Continuous F → IsCylinderOn N s F → PosTimeSupport s →
    0 ≤ ∫ W, F W * F (suIReflect W) ∂((ν : Measure (IOSCfg N))))

theorem iv5_abs_integral_le {k : IOSCfg N → ℝ} (hk : Continuous k) {C : ℝ}
    (_hC : 0 ≤ C) (hbound : ∀ W, |k W| ≤ C) :
    |∫ W, k W ∂((ν : Measure (IOSCfg N)))| ≤ C := by
  have h1 : |∫ W, k W ∂((ν : Measure (IOSCfg N)))|
      ≤ ∫ W, |k W| ∂((ν : Measure (IOSCfg N))) := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm k
  have h2 : ∫ W, |k W| ∂((ν : Measure (IOSCfg N)))
      ≤ ∫ _, C ∂((ν : Measure (IOSCfg N))) :=
    integral_mono (iv4_cont_integrable_real hk).abs (integrable_const C) hbound
  have h3 : ∫ _, C ∂((ν : Measure (IOSCfg N))) = C := by simp [integral_const]
  linarith

include hshift in
theorem iv5_shift_integral_real_all (τ : ℤ) (h : IOSCfg N → ℝ) (hh : Continuous h) :
    ∫ W, h (suIShift τ W) ∂((ν : Measure (IOSCfg N)))
      = ∫ W, h W ∂((ν : Measure (IOSCfg N))) := by
  have hInt := iv4_cont_integrable_real (ν := ν) hh
  have hIntS : Integrable (fun W => h (suIShift τ W)) ((ν : Measure (IOSCfg N))) :=
    iv4_cont_integrable_real (ν := ν) (hh.comp (iv3_suIShift_cont τ))
  have key : ∀ ε : ℝ, 0 < ε →
      |∫ W, h (suIShift τ W) ∂((ν : Measure (IOSCfg N)))
        - ∫ W, h W ∂((ν : Measure (IOSCfg N)))| ≤ 2 * ε := by
    intro ε hε
    obtain ⟨s, F, hFc, hcyl, happr⟩ := iv4_cyl_uniform_approx N ⟨h, hh⟩ hε
    have hFint := iv4_cont_integrable_real (ν := ν) hFc
    have hFintS : Integrable (fun W => F (suIShift τ W)) ((ν : Measure (IOSCfg N))) :=
      iv4_cont_integrable_real (ν := ν) (hFc.comp (iv3_suIShift_cont τ))
    have hbd1 : |∫ W, (h (suIShift τ W) - F (suIShift τ W)) ∂((ν : Measure (IOSCfg N)))| ≤ ε :=
      iv5_abs_integral_le ((hh.comp (iv3_suIShift_cont τ)).sub (hFc.comp (iv3_suIShift_cont τ)))
        hε.le fun W => (happr (suIShift τ W)).le
    have hbd2 : |∫ W, (F W - h W) ∂((ν : Measure (IOSCfg N)))| ≤ ε :=
      iv5_abs_integral_le (hFc.sub hh) hε.le fun W => by dsimp only [Pi.sub_apply]; rw [abs_sub_comm]; exact (happr W).le
    have hsum : ∫ W, h (suIShift τ W) ∂((ν : Measure (IOSCfg N)))
        - ∫ W, h W ∂((ν : Measure (IOSCfg N)))
        = ∫ W, (h (suIShift τ W) - F (suIShift τ W)) ∂((ν : Measure (IOSCfg N)))
          + ∫ W, (F W - h W) ∂((ν : Measure (IOSCfg N))) := by
      rw [integral_sub hIntS hFintS, integral_sub hFint hInt, hshift τ hFc hcyl]
      ring
    rw [hsum]
    linarith [abs_add_le
      (∫ W, (h (suIShift τ W) - F (suIShift τ W)) ∂((ν : Measure (IOSCfg N))))
      (∫ W, (F W - h W) ∂((ν : Measure (IOSCfg N))))]
  by_contra hne
  have habs : 0 < |∫ W, h (suIShift τ W) ∂((ν : Measure (IOSCfg N)))
      - ∫ W, h W ∂((ν : Measure (IOSCfg N)))| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hkey := key (|∫ W, h (suIShift τ W) ∂((ν : Measure (IOSCfg N))) - ∫ W, h W ∂((ν : Measure (IOSCfg N)))| / 4) (by linarith)
  linarith

include hshift in
theorem iv5_shift_integral_all (τ : ℤ) (g : IOSCfg N → ℂ) (hg : Continuous g) :
    ∫ W, g (suIShift τ W) ∂((ν : Measure (IOSCfg N)))
      = ∫ W, g W ∂((ν : Measure (IOSCfg N))) := by
  have hInt := iv4_cont_integrable_complex (ν := ν) hg
  have hIntS : Integrable (fun W => g (suIShift τ W)) ((ν : Measure (IOSCfg N))) :=
    iv4_cont_integrable_complex (ν := ν) (hg.comp (iv3_suIShift_cont τ))
  rw [Complex.ext_iff]
  constructor
  · rw [iv4_integral_re hIntS, iv4_integral_re hInt]
    exact iv5_shift_integral_real_all (ν := ν) hshift τ (fun W => (g W).re)
      (Complex.continuous_re.comp hg)
  · rw [iv4_integral_im hIntS, iv4_integral_im hInt]
    exact iv5_shift_integral_real_all (ν := ν) hshift τ (fun W => (g W).im)
      (Complex.continuous_im.comp hg)

/-! ## Adjoint law & norm identity -/

include hshift in
theorem iv5_inner_shift (τ : ℤ) {F G : IOSCfg N → ℂ}
    (hF : F ∈ PosCylSpace N) (hG : G ∈ PosCylSpace N) :
    iv4_inner ν (iv5_T τ F) G = iv4_inner ν F (iv5_T τ G) := by
  have hcF : Continuous F := iv4_posCyl_cont hF
  have hcG : Continuous G := iv4_posCyl_cont hG
  have hcint : Continuous (fun V => starRingEnd ℂ (F V) * G (suIReflect (suIShift (-τ) V))) :=
    (Complex.continuous_conj.comp hcF).mul
      (hcG.comp (iv2b_ireflect_cont.comp (iv3_suIShift_cont (-τ))))
  have hkey := iv5_shift_integral_all (ν := ν) hshift τ
    (fun V => starRingEnd ℂ (F V) * G (suIReflect (suIShift (-τ) V))) hcint
  calc iv4_inner ν (iv5_T τ F) G
      = ∫ W, starRingEnd ℂ (F (suIShift τ W)) * G (suIReflect W) ∂((ν : Measure (IOSCfg N))) := rfl
    _ = ∫ W, starRingEnd ℂ (F (suIShift τ W)) * G (suIReflect (suIShift (-τ) (suIShift τ W)))
          ∂((ν : Measure (IOSCfg N))) :=
        integral_congr_ae (Eventually.of_forall fun W => by dsimp only; rw [iv5_shift_cancel τ W])
    _ = ∫ V, starRingEnd ℂ (F V) * G (suIReflect (suIShift (-τ) V))
          ∂((ν : Measure (IOSCfg N))) := hkey
    _ = ∫ V, starRingEnd ℂ (F V) * G (suIShift τ (suIReflect V))
          ∂((ν : Measure (IOSCfg N))) :=
        integral_congr_ae (Eventually.of_forall fun V => by dsimp only; rw [iv5_shift_reflect' τ V])
    _ = iv4_inner ν F (iv5_T τ G) := rfl

include hshift in
theorem iv5_inner_shift_self (τ : ℤ) {F : IOSCfg N → ℂ} (hF : F ∈ PosCylSpace N) :
    iv4_inner ν (iv5_T τ F) (iv5_T τ F) = iv4_inner ν F (iv5_T (2 * τ) F) := by
  have hcF : Continuous F := iv4_posCyl_cont hF
  have hcint : Continuous
      (fun V => starRingEnd ℂ (F V) * F (suIShift τ (suIReflect (suIShift (-τ) V)))) :=
    (Complex.continuous_conj.comp hcF).mul
      (hcF.comp ((iv3_suIShift_cont τ).comp (iv2b_ireflect_cont.comp (iv3_suIShift_cont (-τ)))))
  have hkey := iv5_shift_integral_all (ν := ν) hshift τ
    (fun V => starRingEnd ℂ (F V) * F (suIShift τ (suIReflect (suIShift (-τ) V)))) hcint
  calc iv4_inner ν (iv5_T τ F) (iv5_T τ F)
      = ∫ W, starRingEnd ℂ (F (suIShift τ W)) * F (suIShift τ (suIReflect W))
          ∂((ν : Measure (IOSCfg N))) := rfl
    _ = ∫ W, starRingEnd ℂ (F (suIShift τ W))
            * F (suIShift τ (suIReflect (suIShift (-τ) (suIShift τ W))))
          ∂((ν : Measure (IOSCfg N))) :=
        integral_congr_ae (Eventually.of_forall fun W => by dsimp only; rw [iv5_shift_cancel τ W])
    _ = ∫ V, starRingEnd ℂ (F V) * F (suIShift τ (suIReflect (suIShift (-τ) V)))
          ∂((ν : Measure (IOSCfg N))) := hkey
    _ = ∫ V, starRingEnd ℂ (F V) * F (suIShift (2 * τ) (suIReflect V))
          ∂((ν : Measure (IOSCfg N))) :=
        integral_congr_ae (Eventually.of_forall fun V => by
          dsimp only
          rw [iv5_shift_reflect' τ V, iv5_shift_double τ (suIReflect V)])
    _ = iv4_inner ν F (iv5_T (2 * τ) F) := rfl

include hshift hrefl in
theorem iv5_shift_corr_real {τ : ℤ} (hτ : 0 ≤ τ) {F : IOSCfg N → ℂ}
    (hF : F ∈ PosCylSpace N) :
    (iv4_inner ν F (iv5_T (2 * τ) F)).im = 0 := by
  have hTF : iv5_T (2 * τ) F ∈ PosCylSpace N := iv5_posCyl_shift (by linarith) hF
  have hs := iv5_inner_shift (ν := ν) hshift (2 * τ) hF hF
  have hconj := iv4_inner_conj_symm (ν := ν) hrefl hF hTF
  have hz : iv4_inner ν F (iv5_T (2 * τ) F)
      = starRingEnd ℂ (iv4_inner ν F (iv5_T (2 * τ) F)) := by
    conv_lhs => rw [hconj, hs]
  have him : (iv4_inner ν F (iv5_T (2 * τ) F)).im
      = -(iv4_inner ν F (iv5_T (2 * τ) F)).im := by
    simpa [Complex.conj_im] using congrArg Complex.im hz
  linarith

/-! ## ITEM 3: contraction (B36 discharged via Glimm–Jaffe repeated squaring) -/

include hshift hrefl hposlaw in
/-- **Glimm–Jaffe repeated-squaring correlation bound (`B36` discharged):**
for any `0 ≤ τ` and `F ∈ PosCylSpace N`, `re ⟨F, T(2τ)F⟩ ≤ re ⟨F, F⟩`. -/
theorem iv5_hcorr {τ : ℤ} (hτ : 0 ≤ τ) {F : IOSCfg N → ℂ}
    (hF : F ∈ PosCylSpace N) :
    (iv4_inner ν F (iv5_T (2 * τ) F)).re ≤ (iv4_inner ν F F).re := by
  let a0 : ℝ := (iv4_inner ν F F).re
  let a : ℕ → ℝ := fun k => (iv4_inner ν F (iv5_T ((2 : ℤ) ^ (k + 1) * τ) F)).re
  -- B37 positivity-domain preservation at every dyadic shift `2^k τ ≥ 0`
  have hτk : ∀ k : ℕ, 0 ≤ (2 : ℤ) ^ k * τ := fun k =>
    mul_nonneg (pow_nonneg (by norm_num) k) hτ
  have hFk : ∀ k : ℕ, iv5_T ((2 : ℤ) ^ k * τ) F ∈ PosCylSpace N := fun k =>
    iv5_posCyl_shift (hτk k) hF
  -- Each `a k` is a squared OS norm by `iv5_inner_shift_self`
  have ha_eq : ∀ k : ℕ,
      a k = (iv4_inner ν (iv5_T ((2 : ℤ) ^ k * τ) F)
        (iv5_T ((2 : ℤ) ^ k * τ) F)).re := by
    intro k
    have h2 : (2 : ℤ) ^ (k + 1) * τ = 2 * ((2 : ℤ) ^ k * τ) := by rw [pow_succ]; ring
    dsimp only [a]
    rw [h2, ← iv5_inner_shift_self (ν := ν) hshift ((2 : ℤ) ^ k * τ) hF]
  have ha0_nn : 0 ≤ a0 := iv4_positivity (ν := ν) hposlaw hF
  have ha_nn : ∀ k : ℕ, 0 ≤ a k := fun k => by
    rw [ha_eq k]
    exact iv4_positivity (ν := ν) hposlaw (hFk k)
  -- Cauchy–Schwarz in `iv4_osCore` with both vectors explicitly in `PosCylSpace N` (B37)
  have hcs : ∀ k : ℕ, a k ^ 2 ≤ a0 * a (k + 1) := by
    intro k
    let : NormedAddCommGroup (iv4_osQuotient ν) :=
      (iv4_osCore (ν := ν) hrefl hposlaw).toNormedAddCommGroup
    let : InnerProductSpace ℂ (iv4_osQuotient ν) :=
      InnerProductSpace.ofCore (iv4_osCore (ν := ν) hrefl hposlaw).toCore
    let q0 : iv4_osQuotient ν := Submodule.Quotient.mk ⟨F, hF⟩
    let qk : iv4_osQuotient ν :=
      Submodule.Quotient.mk ⟨iv5_T ((2 : ℤ) ^ (k + 1) * τ) F, hFk (k + 1)⟩
    have hinner : (inner ℂ q0 qk).re = a k := rfl
    have hle : a k ≤ ‖q0‖ * ‖qk‖ := by
      calc a k = (inner ℂ q0 qk).re := hinner.symm
        _ ≤ ‖inner ℂ q0 qk‖ := Complex.re_le_norm _
        _ ≤ ‖q0‖ * ‖qk‖ := norm_inner_le_norm q0 qk
    have hsq : a k ^ 2 ≤ (‖q0‖ * ‖qk‖) ^ 2 := pow_le_pow_left₀ (ha_nn k) hle 2
    have hq0_sq : ‖q0‖ ^ 2 = a0 := Real.sq_sqrt ha0_nn
    have hqk_sq : ‖qk‖ ^ 2 = a (k + 1) := by
      have hre : (iv4_inner ν (iv5_T ((2 : ℤ) ^ (k + 1) * τ) F)
          (iv5_T ((2 : ℤ) ^ (k + 1) * τ) F)).re = a (k + 1) := (ha_eq (k + 1)).symm
      change (Real.sqrt (iv4_inner ν (iv5_T ((2 : ℤ) ^ (k + 1) * τ) F)
        (iv5_T ((2 : ℤ) ^ (k + 1) * τ) F)).re) ^ 2 = a (k + 1)
      rw [hre, Real.sq_sqrt (ha_nn (k + 1))]
    calc a k ^ 2 ≤ (‖q0‖ * ‖qk‖) ^ 2 := hsq
      _ = ‖q0‖ ^ 2 * ‖qk‖ ^ 2 := mul_pow ‖q0‖ ‖qk‖ 2
      _ = a0 * a (k + 1) := by rw [hq0_sq, hqk_sq]
  -- Repeated-squaring induction: `a 0 ^ (2^m) ≤ a0 ^ (2^m - 1) * a m`
  have hind : ∀ m : ℕ, a 0 ^ (2 ^ m) ≤ a0 ^ (2 ^ m - 1) * a m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hpow : a 0 ^ (2 ^ (m + 1)) = (a 0 ^ (2 ^ m)) ^ 2 := by
        rw [← pow_mul, pow_succ]
      have hsq : (a 0 ^ (2 ^ m)) ^ 2 ≤ (a0 ^ (2 ^ m - 1) * a m) ^ 2 :=
        pow_le_pow_left₀ (pow_nonneg (ha_nn 0) _) ih 2
      have hstep : a0 ^ (2 * (2 ^ m - 1)) * a m ^ 2
          ≤ a0 ^ (2 * (2 ^ m - 1)) * (a0 * a (m + 1)) :=
        mul_le_mul_of_nonneg_left (hcs m) (pow_nonneg ha0_nn _)
      have hexp : 2 * (2 ^ m - 1) + 1 = 2 ^ (m + 1) - 1 := by
        have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
        omega
      calc a 0 ^ (2 ^ (m + 1))
          = (a 0 ^ (2 ^ m)) ^ 2 := hpow
        _ ≤ (a0 ^ (2 ^ m - 1) * a m) ^ 2 := hsq
        _ = a0 ^ (2 * (2 ^ m - 1)) * a m ^ 2 := by
            rw [mul_pow, ← pow_mul, mul_comm (2 ^ m - 1) 2]
        _ ≤ a0 ^ (2 * (2 ^ m - 1)) * (a0 * a (m + 1)) := hstep
        _ = (a0 ^ (2 * (2 ^ m - 1)) * a0) * a (m + 1) := by ring
        _ = a0 ^ (2 ^ (m + 1) - 1) * a (m + 1) := by rw [← pow_succ, hexp]
  -- Uniform bound from compactness of `IOSCfg N` and `ν` being a probability measure
  have hcF : Continuous F := iv4_posCyl_cont hF
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcF.continuousOn
  let B : ℝ := max C 0
  have hB_nn : 0 ≤ B := le_max_right C 0
  have hFB : ∀ W : IOSCfg N, ‖F W‖ ≤ B := fun W => (hC W (Set.mem_univ W)).trans (le_max_left C 0)
  have hub : ∀ k : ℕ, a k ≤ B * B := by
    intro k
    have hint := iv4_inner_integrable (ν := ν) hF (hFk (k + 1))
    have hpt : ∀ W : IOSCfg N,
        ‖starRingEnd ℂ (F W) * F (suIShift ((2 : ℤ) ^ (k + 1) * τ) (suIReflect W))‖ ≤ B * B := by
      intro W
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul (hFB W) (hFB _) (norm_nonneg _) hB_nn
    calc a k
        = (∫ W, starRingEnd ℂ (F W) *
            F (suIShift ((2 : ℤ) ^ (k + 1) * τ) (suIReflect W))
            ∂((ν : Measure (IOSCfg N)))).re := rfl
      _ ≤ ‖∫ W, starRingEnd ℂ (F W) *
            F (suIShift ((2 : ℤ) ^ (k + 1) * τ) (suIReflect W))
            ∂((ν : Measure (IOSCfg N)))‖ := Complex.re_le_norm _
      _ ≤ ∫ W, ‖starRingEnd ℂ (F W) *
            F (suIShift ((2 : ℤ) ^ (k + 1) * τ) (suIReflect W))‖
            ∂((ν : Measure (IOSCfg N))) := MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ _W, (B * B) ∂((ν : Measure (IOSCfg N))) :=
            MeasureTheory.integral_mono hint.norm (MeasureTheory.integrable_const (B * B)) hpt
      _ = B * B := by simp
  -- Case split on `a0 = 0` vs `0 < a0` + `pow_unbounded_of_one_lt`
  change a 0 ≤ a0
  rcases eq_or_lt_of_le ha0_nn with ha0_zero | ha0_pos
  · have h0 : a 0 ^ 2 ≤ 0 := by
      have h := hcs 0
      rw [← ha0_zero, zero_mul] at h
      exact h
    have h0' : a 0 = 0 := by nlinarith [ha_nn 0]
    linarith
  · by_contra hnot
    have hgt : a0 < a 0 := lt_of_not_ge hnot
    set r : ℝ := a 0 / a0
    have hr : 1 < r := (one_lt_div ha0_pos).mpr hgt
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (B * B / a0) hr
    have hrm : r ^ m ≤ r ^ (2 ^ m) :=
      pow_le_pow_right₀ (le_of_lt hr) (Nat.le_of_lt Nat.lt_two_pow_self)
    have hbound : r ^ (2 ^ m) ≤ B * B / a0 := by
      have h1 : a 0 ^ (2 ^ m) ≤ a0 ^ (2 ^ m - 1) * (B * B) :=
        (hind m).trans (mul_le_mul_of_nonneg_left (hub m) (pow_nonneg ha0_nn _))
      have hpow_pos : 0 < a0 ^ (2 ^ m) := pow_pos ha0_pos (2 ^ m)
      have hpow_split : a0 ^ (2 ^ m) = a0 ^ (2 ^ m - 1) * a0 := by
        rw [← pow_succ, Nat.sub_add_cancel Nat.one_le_two_pow]
      have hpow_ne : a0 ^ (2 ^ m - 1) ≠ 0 := pow_ne_zero _ (ne_of_gt ha0_pos)
      calc r ^ (2 ^ m)
          = a 0 ^ (2 ^ m) / a0 ^ (2 ^ m) := div_pow (a 0) a0 (2 ^ m)
        _ ≤ (a0 ^ (2 ^ m - 1) * (B * B)) / a0 ^ (2 ^ m) :=
            div_le_div_of_nonneg_right h1 (le_of_lt hpow_pos)
        _ = (a0 ^ (2 ^ m - 1) * (B * B)) / (a0 ^ (2 ^ m - 1) * a0) := by rw [hpow_split]
        _ = B * B / a0 := mul_div_mul_left (B * B) a0 hpow_ne
    linarith

include hshift hrefl hposlaw in
theorem iv5_contraction {τ : ℤ} (hτ : 0 ≤ τ) {F : IOSCfg N → ℂ}
    (hF : F ∈ PosCylSpace N) :
    (iv4_inner ν (iv5_T τ F) (iv5_T τ F)).re ≤ (iv4_inner ν F F).re := by
  rw [iv5_inner_shift_self (ν := ν) hshift τ hF]
  exact iv5_hcorr (ν := ν) hshift hrefl hposlaw hτ hF

/-! ## ITEM 4: room-free quotient lift, Core contraction & L² isometry -/

def iv5_Tmap (τ : ℤ) (hτ : 0 ≤ τ) : (PosCylSpace N) →ₗ[ℂ] (PosCylSpace N) where
  toFun x := ⟨iv5_T τ x.1, iv5_posCyl_shift hτ x.2⟩
  map_add' _ _ := by apply Subtype.ext; funext W; rfl
  map_smul' _ _ := by apply Subtype.ext; funext W; rfl

include hshift hrefl hposlaw in
theorem iv5_map_null (τ : ℤ) (hτ : 0 ≤ τ) (x : PosCylSpace N)
    (hx : x ∈ iv4_osNull (ν := ν)) :
    iv5_Tmap τ hτ x ∈ iv4_osNull (ν := ν) := by
  have hx0 : iv4_inner ν x.1 x.1 = 0 := (iv4_mem_osNull_iff (ν := ν) hrefl hposlaw).mp hx
  refine (iv4_mem_osNull_iff (ν := ν) hrefl hposlaw).mpr ?_
  change iv4_inner ν (iv5_T τ x.1) (iv5_T τ x.1) = 0
  rw [iv5_inner_shift_self (ν := ν) hshift τ x.2]
  exact iv4_inner_eq_zero_of_self_eq_zero (ν := ν) hrefl hposlaw x.2
    (iv5_posCyl_shift (by linarith) x.2) hx0

include hshift hrefl hposlaw in
/-- Room-free transfer operator lifted to `iv4_osQuotient ν`. -/
noncomputable def iv5_TQuot (τ : ℤ) (hτ : 0 ≤ τ) :
    iv4_osQuotient ν → iv4_osQuotient ν :=
  Quotient.map' (iv5_Tmap τ hτ) (by
    intro a b hab
    rw [Submodule.quotientRel_def] at hab ⊢
    rw [← LinearMap.map_sub]
    exact iv5_map_null (ν := ν) hshift hrefl hposlaw τ hτ (a - b) hab)

include hshift hrefl hposlaw in
theorem iv5_TQuot_mk (τ : ℤ) (hτ : 0 ≤ τ) (x : PosCylSpace N) :
    iv5_TQuot (ν := ν) hshift hrefl hposlaw τ hτ (Submodule.Quotient.mk x)
      = Submodule.Quotient.mk (iv5_Tmap τ hτ x) := rfl

include hshift hrefl hposlaw in
theorem iv5_TQuot_semigroup (τ σ : ℤ) (hτ : 0 ≤ τ) (hσ : 0 ≤ σ)
    (hτσ : 0 ≤ τ + σ) (q : iv4_osQuotient ν) :
    iv5_TQuot (ν := ν) hshift hrefl hposlaw (τ + σ) hτσ q
      = iv5_TQuot (ν := ν) hshift hrefl hposlaw τ hτ
          (iv5_TQuot (ν := ν) hshift hrefl hposlaw σ hσ q) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  change Submodule.Quotient.mk (iv5_Tmap (τ + σ) hτσ x)
      = Submodule.Quotient.mk (iv5_Tmap τ hτ (iv5_Tmap σ hσ x))
  congr 1
  apply Subtype.ext
  exact iv5_semigroup τ σ x.1

include hshift hrefl hposlaw in
theorem iv5_TQuot_adjoint {τ : ℤ} (hτ : 0 ≤ τ) (q r : iv4_osQuotient ν) :
    iv4_innerQuot hrefl (iv5_TQuot (ν := ν) hshift hrefl hposlaw τ hτ q) r
      = iv4_innerQuot hrefl q (iv5_TQuot (ν := ν) hshift hrefl hposlaw τ hτ r) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ r
  exact iv5_inner_shift (ν := ν) hshift τ x.2 y.2

include hshift hrefl hposlaw in
theorem iv5_TQuot_contraction {τ : ℤ} (hτ : 0 ≤ τ) (q : iv4_osQuotient ν) :
    (iv4_innerQuot hrefl (iv5_TQuot (ν := ν) hshift hrefl hposlaw τ hτ q)
        (iv5_TQuot (ν := ν) hshift hrefl hposlaw τ hτ q)).re
      ≤ (iv4_innerQuot hrefl q q).re := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  exact iv5_contraction (ν := ν) hshift hrefl hposlaw hτ x.2

include hshift hrefl hposlaw in
/-- ITEM 3 (norm form): `‖T(τ)q‖ ≤ ‖q‖` in the Core norm `√(re ⟨q, q⟩)`. -/
theorem iv5_contraction_norm {τ : ℤ} (hτ : 0 ≤ τ) (q : iv4_osQuotient ν) :
    letI := (iv4_osCore (ν := ν) hrefl hposlaw).toNormedAddCommGroup
    ‖iv5_TQuot (ν := ν) hshift hrefl hposlaw τ hτ q‖ ≤ ‖q‖ :=
  Real.sqrt_le_sqrt (iv5_TQuot_contraction (ν := ν) hshift hrefl hposlaw hτ q)

include hshift in
/-- ITEM 4 (L² isometry): `suIShift τ` preserves the `L²(ν)` integral of every continuous observable. -/
theorem iv5_L2_isometry_integral (τ : ℤ) {F : IOSCfg N → ℂ} (hF : Continuous F) :
    ∫ W, ‖iv5_T τ F W‖ ^ 2 ∂((ν : Measure (IOSCfg N)))
      = ∫ W, ‖F W‖ ^ 2 ∂((ν : Measure (IOSCfg N))) :=
  iv5_shift_integral_real_all (ν := ν) hshift τ (fun V => ‖F V‖ ^ 2)
    ((continuous_norm.comp hF).pow 2)

include hshift in
/-- ITEM 4 (extension): `L²(ν)` norm preservation for every continuous observable. -/
theorem iv5_extension (τ : ℤ) {F : IOSCfg N → ℂ} (hF : Continuous F) :
    (∫ W, ‖iv5_T τ F W‖ ^ 2 ∂((ν : Measure (IOSCfg N)))) ^ ((2 : ℝ)⁻¹)
      = (∫ W, ‖F W‖ ^ 2 ∂((ν : Measure (IOSCfg N)))) ^ ((2 : ℝ)⁻¹) := by
  rw [iv5_L2_isometry_integral (ν := ν) hshift τ hF]

end CarriedLaws

/-! ## Wiring (B23b): instantiating the carried laws from IV4/IV3 -/

section Wiring

variable {N : ℕ} {β : ℝ} {ν : ProbabilityMeasure (IOSCfg N)} {φ : ℕ → ℕ}

theorem iv5_wiring_shift (hφ : StrictMono φ)
    (hconv : Tendsto (fun k => iv2_nuM_seq N β (φ k)) atTop (𝓝 ν))
    (τ : ℤ) {s : Finset IEdge} {F : IOSCfg N → ℝ}
    (hF : Continuous F) (hcyl : IsCylinderOn N s F) :
    ∫ W, F (suIShift τ W) ∂((ν : Measure (IOSCfg N)))
      = ∫ W, F W ∂((ν : Measure (IOSCfg N))) :=
  iv4_wiring_shift hφ hconv τ hF hcyl

theorem iv5_wiring_reflect (hφ : StrictMono φ)
    (hconv : Tendsto (fun k => iv2_nuM_seq N β (φ k)) atTop (𝓝 ν))
    {s : Finset IEdge} {F : IOSCfg N → ℝ}
    (hF : Continuous F) (hcyl : IsCylinderOn N s F) :
    ∫ W, F (suIReflect W) ∂((ν : Measure (IOSCfg N)))
      = ∫ W, F W ∂((ν : Measure (IOSCfg N))) :=
  iv4_wiring_reflect hφ hconv hF hcyl

theorem iv5_wiring_pos (hβ : 0 ≤ β) (hφ : StrictMono φ)
    (hconv : Tendsto (fun k => iv2_nuM_seq N β (φ k)) atTop (𝓝 ν))
    {s : Finset IEdge} {F : IOSCfg N → ℝ}
    (hF : Continuous F) (hcyl : IsCylinderOn N s F) (hpos : PosTimeSupport s) :
    0 ≤ ∫ W, F W * F (suIReflect W) ∂((ν : Measure (IOSCfg N))) :=
  iv4_wiring_pos hβ hφ hconv hF hcyl hpos

theorem iv5_wiring_hcorr (hβ : 0 ≤ β) (hφ : StrictMono φ)
    (hconv : Tendsto (fun k => iv2_nuM_seq N β (φ k)) atTop (𝓝 ν))
    {τ : ℤ} (hτ : 0 ≤ τ) {F : IOSCfg N → ℂ} (hF : F ∈ PosCylSpace N) :
    (iv4_inner ν F (iv5_T (2 * τ) F)).re ≤ (iv4_inner ν F F).re :=
  iv5_hcorr (ν := ν)
    (iv5_wiring_shift hφ hconv)
    (iv5_wiring_reflect hφ hconv)
    (iv5_wiring_pos hβ hφ hconv)
    hτ hF

end Wiring

end YangMills.DualBook
