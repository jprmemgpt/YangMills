/-
  IV4 — THE OS PRE-HILBERT SPACE ON THE INFINITE LATTICE
  R441 stone 5 of 6, against IV1 (ec0b4ca), IV2b (aa0d03b), IV2 (e0e6008),
  and IV3 (2194c68).
-/

import YangMills.DualBook.SUOSInfiniteInvariance
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Function.LpSpace.Basic

open MeasureTheory Filter Topology ContinuousMap

namespace YangMills.DualBook

/-! ## Positive-time support & cylinder closure helpers -/

/-- Positive-time support: every edge of `s` sits at time ≥ 0. -/
def PosTimeSupport (s : Finset IEdge) : Prop := ∀ e ∈ s, 0 ≤ e.1 0

theorem iv4_cylOn_const {N : ℕ} (c : ℝ) (s : Finset IEdge) :
    IsCylinderOn N s (fun _ : IOSCfg N => c) :=
  fun _ _ _ => rfl

theorem iv4_cylOn_add {N : ℕ} {s t : Finset IEdge} {F G : IOSCfg N → ℝ}
    (hF : IsCylinderOn N s F) (hG : IsCylinderOn N t G) :
    IsCylinderOn N (s ∪ t) (fun W => F W + G W) := by
  intro W W' h
  dsimp only
  rw [hF W W' fun e he => h e (Finset.mem_union_left t he),
      hG W W' fun e he => h e (Finset.mem_union_right s he)]

theorem iv4_cylOn_mul {N : ℕ} {s t : Finset IEdge} {F G : IOSCfg N → ℝ}
    (hF : IsCylinderOn N s F) (hG : IsCylinderOn N t G) :
    IsCylinderOn N (s ∪ t) (fun W => F W * G W) := by
  intro W W' h
  dsimp only
  rw [hF W W' fun e he => h e (Finset.mem_union_left t he),
      hG W W' fun e he => h e (Finset.mem_union_right s he)]

theorem iv4_cylOn_neg {N : ℕ} {s : Finset IEdge} {F : IOSCfg N → ℝ}
    (hF : IsCylinderOn N s F) : IsCylinderOn N s (fun W => -F W) :=
  fun W W' h => by dsimp only; rw [hF W W' h]

theorem iv4_cylOn_smul {N : ℕ} {s : Finset IEdge} (c : ℝ) {F : IOSCfg N → ℝ}
    (hF : IsCylinderOn N s F) : IsCylinderOn N s (fun W => c * F W) :=
  fun W W' h => by dsimp only; rw [hF W W' h]

/-! ## Θ_∞ involutivity & cylinder pullback (T2 locked) -/

theorem reflectISite_invol (x : Fin 4 → ℤ) : reflectISite (reflectISite x) = x := by
  funext j
  by_cases hj : j = 0
  · subst hj; simp [reflectISite]
  · simp [reflectISite, Function.update_of_ne hj]

theorem reflectIEdge_invol (e : IEdge) : reflectIEdge (reflectIEdge e) = e := by
  rcases e with ⟨x, μ⟩
  by_cases h0 : μ = 0
  · subst h0
    simp only [reflectIEdge, ↓reduceIte, Prod.mk.injEq, and_true]
    funext j
    by_cases hj : j = 0
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  · simp only [reflectIEdge, ite_eq_right h0, Prod.mk.injEq, and_true]
    exact reflectISite_invol x

theorem iv4_ireflect_invol {N : ℕ} (W : IOSCfg N) :
    suIReflect (suIReflect W) = W := by
  funext e
  have he2 : (reflectIEdge e).2 = e.2 := by
    by_cases h0 : e.2 = 0
    · simp [reflectIEdge, h0]
    · simp [reflectIEdge, h0]
  by_cases h0 : e.2 = 0
  · simp only [suIReflect, ite_eq_left h0, he2, reflectIEdge_invol, inv_inv]
  · simp only [suIReflect, ite_eq_right h0, he2, reflectIEdge_invol]

theorem iv4_cylOn_reflect {N : ℕ} {s : Finset IEdge} {F : IOSCfg N → ℝ}
    (hcyl : IsCylinderOn N s F) :
    IsCylinderOn N (s.image reflectIEdge) (fun W => F (suIReflect W)) := by
  intro W W' h
  apply hcyl
  intro e he
  have hmem := h (reflectIEdge e) (Finset.mem_image_of_mem reflectIEdge he)
  by_cases h0 : e.2 = 0
  · simp only [suIReflect, ite_eq_left h0, hmem]
  · simp only [suIReflect, ite_eq_right h0, hmem]

/-! ## The complex positive-time cylinder space (T6) -/

def IsCylC (N : ℕ) (s : Finset IEdge) (F : IOSCfg N → ℂ) : Prop :=
  Continuous F ∧
  IsCylinderOn N s (fun W => (F W).re) ∧
  IsCylinderOn N s (fun W => (F W).im)

def PosCylSpace (N : ℕ) : Submodule ℂ (IOSCfg N → ℂ) where
  carrier := {F | ∃ s, IsCylC N s F ∧ PosTimeSupport s}
  add_mem' := by
    rintro F G ⟨s, ⟨hFc, hs1, hs2⟩, hps⟩ ⟨t, ⟨hGc, ht1, ht2⟩, hpt⟩
    refine ⟨s ∪ t, ⟨hFc.add hGc, ?_, ?_⟩, ?_⟩
    · intro W W' h
      simp only [Pi.add_apply, Complex.add_re,
        hs1 W W' fun e he => h e (Finset.mem_union_left t he),
        ht1 W W' fun e he => h e (Finset.mem_union_right s he)]
    · intro W W' h
      simp only [Pi.add_apply, Complex.add_im,
        hs2 W W' fun e he => h e (Finset.mem_union_left t he),
        ht2 W W' fun e he => h e (Finset.mem_union_right s he)]
    · intro e he
      rcases Finset.mem_union.mp he with he | he
      · exact hps e he
      · exact hpt e he
  zero_mem' :=
    ⟨∅, ⟨continuous_const, iv4_cylOn_const 0 ∅, iv4_cylOn_const 0 ∅⟩,
      fun _ h => absurd h (Finset.notMem_empty _)⟩
  smul_mem' := by
    rintro c F ⟨s, ⟨hFc, hs1, hs2⟩, hps⟩
    refine ⟨s, ⟨continuous_const.mul hFc, ?_, ?_⟩, hps⟩
    · intro W W' h
      simp only [Pi.smul_apply, smul_eq_mul, Complex.mul_re, hs1 W W' h, hs2 W W' h]
    · intro W W' h
      simp only [Pi.smul_apply, smul_eq_mul, Complex.mul_im, hs1 W W' h, hs2 W W' h]

theorem iv4_posCyl_iff {N : ℕ} {F : IOSCfg N → ℂ} :
    F ∈ PosCylSpace N ↔ ∃ s, IsCylC N s F ∧ PosTimeSupport s := Iff.rfl

theorem iv4_posCyl_cont {N : ℕ} {F : IOSCfg N → ℂ} (hF : F ∈ PosCylSpace N) :
    Continuous F := by
  obtain ⟨_, ⟨hFc, _, _⟩, _⟩ := hF
  exact hFc

theorem iv4_isCylC_reflect {N : ℕ} {s : Finset IEdge} {F : IOSCfg N → ℂ}
    (hF : IsCylC N s F) :
    IsCylC N (s.image reflectIEdge) (fun W => F (suIReflect W)) :=
  ⟨hF.1.comp iv2b_ireflect_cont, iv4_cylOn_reflect hF.2.1, iv4_cylOn_reflect hF.2.2⟩

theorem iv4_isCylC_conj {N : ℕ} {s : Finset IEdge} {F : IOSCfg N → ℂ}
    (hF : IsCylC N s F) :
    IsCylC N s (fun W => starRingEnd ℂ (F W)) :=
  ⟨Complex.continuous_conj.comp hF.1,
    fun W W' h => by simp [hF.2.1 W W' h],
    fun W W' h => by simp [hF.2.2 W W' h]⟩

theorem iv4_isCylC_mul {N : ℕ} {s t : Finset IEdge} {F G : IOSCfg N → ℂ}
    (hF : IsCylC N s F) (hG : IsCylC N t G) :
    IsCylC N (s ∪ t) (fun W => F W * G W) := by
  refine ⟨hF.1.mul hG.1, ?_, ?_⟩
  · intro W W' h
    simp only [Complex.mul_re,
      hF.2.1 W W' fun e he => h e (Finset.mem_union_left t he),
      hF.2.2 W W' fun e he => h e (Finset.mem_union_left t he),
      hG.2.1 W W' fun e he => h e (Finset.mem_union_right s he),
      hG.2.2 W W' fun e he => h e (Finset.mem_union_right s he)]
  · intro W W' h
    simp only [Complex.mul_im,
      hF.2.1 W W' fun e he => h e (Finset.mem_union_left t he),
      hF.2.2 W W' fun e he => h e (Finset.mem_union_left t he),
      hG.2.1 W W' fun e he => h e (Finset.mem_union_right s he),
      hG.2.2 W W' fun e he => h e (Finset.mem_union_right s he)]

/-! ## The carried laws section -/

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

theorem iv4_cont_integrable_real {f : IOSCfg N → ℝ} (hf : Continuous f) :
    Integrable f ((ν : Measure (IOSCfg N))) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem iv4_cont_integrable_complex {G : IOSCfg N → ℂ} (hG : Continuous G) :
    Integrable G ((ν : Measure (IOSCfg N))) :=
  hG.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem iv4_integral_re {G : IOSCfg N → ℂ}
    (hG : Integrable G ((ν : Measure (IOSCfg N)))) :
    (∫ W, G W ∂((ν : Measure (IOSCfg N)))).re
      = ∫ W, (G W).re ∂((ν : Measure (IOSCfg N))) :=
  (Complex.reCLM.integral_comp_comm hG).symm

theorem iv4_integral_im {G : IOSCfg N → ℂ}
    (hG : Integrable G ((ν : Measure (IOSCfg N)))) :
    (∫ W, G W ∂((ν : Measure (IOSCfg N)))).im
      = ∫ W, (G W).im ∂((ν : Measure (IOSCfg N))) :=
  (Complex.imCLM.integral_comp_comm hG).symm

theorem iv4_integral_conj {G : IOSCfg N → ℂ} :
    ∫ W, starRingEnd ℂ (G W) ∂((ν : Measure (IOSCfg N)))
      = starRingEnd ℂ (∫ W, G W ∂((ν : Measure (IOSCfg N)))) :=
  integral_conj

include hrefl in
theorem iv4_pairing_swap_real {s t : Finset IEdge} {A B : IOSCfg N → ℝ}
    (hAc : Continuous A) (hBc : Continuous B)
    (hA : IsCylinderOn N s A) (hB : IsCylinderOn N t B) :
    ∫ W, A W * B (suIReflect W) ∂((ν : Measure (IOSCfg N)))
      = ∫ W, B W * A (suIReflect W) ∂((ν : Measure (IOSCfg N))) := by
  have hABc : Continuous (fun W => A (suIReflect W) * B W) :=
    (hAc.comp iv2b_ireflect_cont).mul hBc
  have hAB : IsCylinderOn N (s.image reflectIEdge ∪ t)
      (fun W => A (suIReflect W) * B W) :=
    iv4_cylOn_mul (iv4_cylOn_reflect hA) hB
  have key := hrefl hABc hAB
  have step1 : ∫ W, A W * B (suIReflect W) ∂((ν : Measure (IOSCfg N)))
      = ∫ W, A (suIReflect (suIReflect W)) * B (suIReflect W) ∂((ν : Measure (IOSCfg N))) :=
    integral_congr_ae (Eventually.of_forall fun W => by dsimp only; rw [iv4_ireflect_invol])
  have step3 : ∫ W, A (suIReflect W) * B W ∂((ν : Measure (IOSCfg N)))
      = ∫ W, B W * A (suIReflect W) ∂((ν : Measure (IOSCfg N))) :=
    integral_congr_ae (Eventually.of_forall fun W => mul_comm _ _)
  rw [step1, key, step3]

include hrefl in
theorem iv4_hrefl_complex {s : Finset IEdge} {F : IOSCfg N → ℂ} (hF : IsCylC N s F) :
    ∫ W, F (suIReflect W) ∂((ν : Measure (IOSCfg N)))
      = ∫ W, F W ∂((ν : Measure (IOSCfg N))) := by
  have hInt := iv4_cont_integrable_complex (ν := ν) hF.1
  have hIntΘ : Integrable (fun W => F (suIReflect W)) ((ν : Measure (IOSCfg N))) :=
    iv4_cont_integrable_complex (ν := ν) (hF.1.comp iv2b_ireflect_cont)
  rw [Complex.ext_iff]
  constructor
  · rw [iv4_integral_re hIntΘ, iv4_integral_re hInt]
    exact hrefl (Complex.continuous_re.comp hF.1) hF.2.1
  · rw [iv4_integral_im hIntΘ, iv4_integral_im hInt]
    exact hrefl (Complex.continuous_im.comp hF.1) hF.2.2

include hrefl in
theorem iv4_pairing_swap_complex {s t : Finset IEdge} {A B : IOSCfg N → ℂ}
    (hA : IsCylC N s A) (hB : IsCylC N t B) :
    ∫ W, A W * B (suIReflect W) ∂((ν : Measure (IOSCfg N)))
      = ∫ W, B W * A (suIReflect W) ∂((ν : Measure (IOSCfg N))) := by
  have key := iv4_hrefl_complex (ν := ν) hrefl (iv4_isCylC_mul (iv4_isCylC_reflect hA) hB)
  have step1 : ∫ W, A W * B (suIReflect W) ∂((ν : Measure (IOSCfg N)))
      = ∫ W, A (suIReflect (suIReflect W)) * B (suIReflect W) ∂((ν : Measure (IOSCfg N))) :=
    integral_congr_ae (Eventually.of_forall fun W => by dsimp only; rw [iv4_ireflect_invol])
  have step3 : ∫ W, A (suIReflect W) * B W ∂((ν : Measure (IOSCfg N)))
      = ∫ W, B W * A (suIReflect W) ∂((ν : Measure (IOSCfg N))) :=
    integral_congr_ae (Eventually.of_forall fun W => mul_comm _ _)
  rw [step1, key, step3]

/-! ## ITEM 0: the OS inner product (T6, conjugate-linear-in-first) -/

noncomputable def iv4_inner (ν : ProbabilityMeasure (IOSCfg N)) (F G : IOSCfg N → ℂ) : ℂ :=
  ∫ W, starRingEnd ℂ (F W) * G (suIReflect W) ∂((ν : Measure (IOSCfg N)))

theorem iv4_inner_integrable {F G : IOSCfg N → ℂ}
    (hF : F ∈ PosCylSpace N) (hG : G ∈ PosCylSpace N) :
    Integrable (fun W => starRingEnd ℂ (F W) * G (suIReflect W)) ((ν : Measure (IOSCfg N))) :=
  iv4_cont_integrable_complex
    ((Complex.continuous_conj.comp (iv4_posCyl_cont hF)).mul
      ((iv4_posCyl_cont hG).comp iv2b_ireflect_cont))

theorem iv4_inner_add_left {F G H : IOSCfg N → ℂ}
    (hF : F ∈ PosCylSpace N) (hG : G ∈ PosCylSpace N) (hH : H ∈ PosCylSpace N) :
    iv4_inner ν (F + G) H = iv4_inner ν F H + iv4_inner ν G H := by
  have h1 := iv4_inner_integrable (ν := ν) hF hH
  have h2 := iv4_inner_integrable (ν := ν) hG hH
  unfold iv4_inner
  have hcongr : (fun W => starRingEnd ℂ ((F + G) W) * H (suIReflect W))
      = fun W => starRingEnd ℂ (F W) * H (suIReflect W)
                + starRingEnd ℂ (G W) * H (suIReflect W) := by
    funext W; simp [add_mul]
  rw [hcongr, integral_add h1 h2]

theorem iv4_inner_smul_left (c : ℂ) {F G : IOSCfg N → ℂ}
    (_hF : F ∈ PosCylSpace N) (_hG : G ∈ PosCylSpace N) :
    iv4_inner ν (c • F) G = starRingEnd ℂ c * iv4_inner ν F G := by
  unfold iv4_inner
  have hcongr : (fun W => starRingEnd ℂ ((c • F) W) * G (suIReflect W))
      = fun W => starRingEnd ℂ c * (starRingEnd ℂ (F W) * G (suIReflect W)) := by
    funext W; simp [mul_assoc]
  rw [hcongr, integral_const_mul]

theorem iv4_inner_add_right {F G H : IOSCfg N → ℂ}
    (hF : F ∈ PosCylSpace N) (hG : G ∈ PosCylSpace N) (hH : H ∈ PosCylSpace N) :
    iv4_inner ν F (G + H) = iv4_inner ν F G + iv4_inner ν F H := by
  have h1 := iv4_inner_integrable (ν := ν) hF hG
  have h2 := iv4_inner_integrable (ν := ν) hF hH
  unfold iv4_inner
  have hcongr : (fun W => starRingEnd ℂ (F W) * (G + H) (suIReflect W))
      = fun W => starRingEnd ℂ (F W) * G (suIReflect W)
                + starRingEnd ℂ (F W) * H (suIReflect W) := by
    funext W; simp [mul_add]
  rw [hcongr, integral_add h1 h2]

theorem iv4_inner_smul_right (c : ℂ) {F G : IOSCfg N → ℂ}
    (_hF : F ∈ PosCylSpace N) (_hG : G ∈ PosCylSpace N) :
    iv4_inner ν F (c • G) = c * iv4_inner ν F G := by
  unfold iv4_inner
  have hcongr : (fun W => starRingEnd ℂ (F W) * (c • G) (suIReflect W))
      = fun W => c * (starRingEnd ℂ (F W) * G (suIReflect W)) := by
    funext W; simp; ring
  rw [hcongr, integral_const_mul]

theorem iv4_inner_zero_left {G : IOSCfg N → ℂ} :
    iv4_inner ν 0 G = 0 := by
  simp [iv4_inner]

include hrefl in
theorem iv4_inner_conj_symm {F G : IOSCfg N → ℂ}
    (hF : F ∈ PosCylSpace N) (hG : G ∈ PosCylSpace N) :
    iv4_inner ν F G = starRingEnd ℂ (iv4_inner ν G F) := by
  obtain ⟨s, hs, -⟩ := hF
  obtain ⟨t, ht, -⟩ := hG
  have hswap := iv4_pairing_swap_complex (ν := ν) hrefl (iv4_isCylC_conj hs) ht
  unfold iv4_inner
  rw [hswap, ← iv4_integral_conj]
  exact integral_congr_ae (Eventually.of_forall fun W => by simp [mul_comm])

/-! ## ITEM 1: positivity -/

include hrefl in
theorem iv4_inner_self_im {F : IOSCfg N → ℂ} (hF : F ∈ PosCylSpace N) :
    (iv4_inner ν F F).im = 0 := by
  have ⟨s, ⟨hFc, hs1, hs2⟩, _⟩ := hF
  have hInt := iv4_inner_integrable (ν := ν) hF hF
  have hcre : Continuous (fun W => (F W).re) := Complex.continuous_re.comp hFc
  have hcim : Continuous (fun W => (F W).im) := Complex.continuous_im.comp hFc
  have h1 : Integrable (fun W => (F W).re * (F (suIReflect W)).im) ((ν : Measure (IOSCfg N))) :=
    iv4_cont_integrable_real (ν := ν) (hcre.mul (hcim.comp iv2b_ireflect_cont))
  have h2 : Integrable (fun W => (F W).im * (F (suIReflect W)).re) ((ν : Measure (IOSCfg N))) :=
    iv4_cont_integrable_real (ν := ν) (hcim.mul (hcre.comp iv2b_ireflect_cont))
  have hswap := iv4_pairing_swap_real (ν := ν) hrefl hcre hcim hs1 hs2
  unfold iv4_inner
  rw [iv4_integral_im hInt]
  have hcongr : (fun W => (starRingEnd ℂ (F W) * F (suIReflect W)).im)
      = fun W => (F W).re * (F (suIReflect W)).im - (F W).im * (F (suIReflect W)).re := by
    funext W; simp [Complex.mul_im]; ring
  rw [hcongr, integral_sub h1 h2, hswap, sub_self]

theorem iv4_inner_self_re {F : IOSCfg N → ℂ} (hF : F ∈ PosCylSpace N) :
    (iv4_inner ν F F).re
      = ∫ W, (F W).re * (F (suIReflect W)).re ∂((ν : Measure (IOSCfg N)))
        + ∫ W, (F W).im * (F (suIReflect W)).im ∂((ν : Measure (IOSCfg N))) := by
  have ⟨s, ⟨hFc, hs1, hs2⟩, _⟩ := hF
  have hInt := iv4_inner_integrable (ν := ν) hF hF
  have hcre : Continuous (fun W => (F W).re) := Complex.continuous_re.comp hFc
  have hcim : Continuous (fun W => (F W).im) := Complex.continuous_im.comp hFc
  have h1 : Integrable (fun W => (F W).re * (F (suIReflect W)).re) ((ν : Measure (IOSCfg N))) :=
    iv4_cont_integrable_real (ν := ν) (hcre.mul (hcre.comp iv2b_ireflect_cont))
  have h2 : Integrable (fun W => (F W).im * (F (suIReflect W)).im) ((ν : Measure (IOSCfg N))) :=
    iv4_cont_integrable_real (ν := ν) (hcim.mul (hcim.comp iv2b_ireflect_cont))
  unfold iv4_inner
  rw [iv4_integral_re hInt]
  have hcongr : (fun W => (starRingEnd ℂ (F W) * F (suIReflect W)).re)
      = fun W => (F W).re * (F (suIReflect W)).re + (F W).im * (F (suIReflect W)).im := by
    funext W; simp [Complex.mul_re]
  rw [hcongr, integral_add h1 h2]

include hposlaw in
theorem iv4_positivity {F : IOSCfg N → ℂ} (hF : F ∈ PosCylSpace N) :
    0 ≤ (iv4_inner ν F F).re := by
  have ⟨s, ⟨hFc, hs1, hs2⟩, hps⟩ := hF
  rw [iv4_inner_self_re (ν := ν) hF]
  exact add_nonneg
    (hposlaw (Complex.continuous_re.comp hFc) hs1 hps)
    (hposlaw (Complex.continuous_im.comp hFc) hs2 hps)

/-! ## The null-iff discriminant & ITEM 2: quotient Core -/

include hrefl hposlaw in
theorem iv4_inner_eq_zero_of_self_eq_zero {F G : IOSCfg N → ℂ}
    (hF : F ∈ PosCylSpace N) (hG : G ∈ PosCylSpace N)
    (h0 : iv4_inner ν F F = 0) : iv4_inner ν F G = 0 := by
  by_contra hne
  set z : ℂ := iv4_inner ν F G
  have hzsq : 0 < z.re ^ 2 + z.im ^ 2 := by
    have hre_or_im : z.re ≠ 0 ∨ z.im ≠ 0 := by
      by_contra h; push Not at h; exact hne (Complex.ext h.1 h.2)
    rcases hre_or_im with h | h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)
  set c : ℝ := (iv4_inner ν G G).re
  have hcnn : 0 ≤ c := iv4_positivity (ν := ν) hposlaw hG
  have hGGreal : iv4_inner ν G G = (c : ℂ) :=
    Complex.ext rfl (iv4_inner_self_im (ν := ν) hrefl hG)
  have key : ∀ lam : ℂ, 0 ≤ 2 * (lam * z).re + (lam.re ^ 2 + lam.im ^ 2) * c := by
    intro lam
    have hG' : lam • G ∈ PosCylSpace N := Submodule.smul_mem _ lam hG
    have hmem : F + lam • G ∈ PosCylSpace N := Submodule.add_mem _ hF hG'
    have hnonneg := iv4_positivity (ν := ν) hposlaw hmem
    have hexp : iv4_inner ν (F + lam • G) (F + lam • G)
        = iv4_inner ν F F + lam * z + starRingEnd ℂ lam * starRingEnd ℂ z
          + starRingEnd ℂ lam * (lam * (c : ℂ)) := by
      rw [iv4_inner_add_left hF hG' hmem, iv4_inner_add_right hF hF hG',
          iv4_inner_add_right hG' hF hG', iv4_inner_smul_right lam hF hG,
          iv4_inner_smul_left lam hG hF, iv4_inner_smul_left lam hG hG',
          iv4_inner_smul_right lam hG hG, iv4_inner_conj_symm (ν := ν) hrefl hG hF, hGGreal]
      ring
    rw [hexp, h0] at hnonneg
    have hre : (0 + lam * z + starRingEnd ℂ lam * starRingEnd ℂ z
        + starRingEnd ℂ lam * (lam * (c : ℂ))).re
        = 2 * (lam * z).re + (lam.re ^ 2 + lam.im ^ 2) * c := by
      simp [Complex.mul_re, Complex.mul_im]; ring
    linarith
  set s : ℝ := 1 / (c + 1)
  have hkey := key ((-(s : ℂ)) * starRingEnd ℂ z)
  have h1 : ((-(s : ℂ)) * starRingEnd ℂ z * z).re = -(s * (z.re ^ 2 + z.im ^ 2)) := by
    simp [Complex.mul_re, Complex.mul_im]; ring
  have h2 : ((-(s : ℂ)) * starRingEnd ℂ z).re ^ 2 + ((-(s : ℂ)) * starRingEnd ℂ z).im ^ 2
      = s ^ 2 * (z.re ^ 2 + z.im ^ 2) := by
    simp [Complex.mul_re, Complex.mul_im]; ring
  rw [h1, h2] at hkey
  have hneg : 2 * -(s * (z.re ^ 2 + z.im ^ 2)) + s ^ 2 * (z.re ^ 2 + z.im ^ 2) * c < 0 := by
    have hfac : 2 * -(s * (z.re ^ 2 + z.im ^ 2)) + s ^ 2 * (z.re ^ 2 + z.im ^ 2) * c
        = -((z.re ^ 2 + z.im ^ 2) * (c + 2)) / (c + 1) ^ 2 := by
      have hc1 : c + 1 ≠ 0 := by linarith
      dsimp only [s]; field_simp; ring
    rw [hfac, neg_div]
    have hnum : 0 < (z.re ^ 2 + z.im ^ 2) * (c + 2) := by nlinarith
    have hden : 0 < (c + 1) ^ 2 := by positivity
    linarith [div_pos hnum hden]
  linarith

noncomputable def iv4_osNull : Submodule ℂ (PosCylSpace N) where
  carrier := {f | ∀ g : PosCylSpace N, iv4_inner ν f.1 g.1 = 0}
  add_mem' := by
    intro f g hf hg h
    rw [Submodule.coe_add, iv4_inner_add_left f.2 g.2 h.2, hf h, hg h, add_zero]
  zero_mem' := fun _ => iv4_inner_zero_left
  smul_mem' := by
    intro c f hf g
    rw [Submodule.coe_smul, iv4_inner_smul_left c f.2 g.2, hf g, mul_zero]

include hrefl hposlaw in
theorem iv4_mem_osNull_iff {f : PosCylSpace N} :
    f ∈ iv4_osNull (ν := ν) ↔ iv4_inner ν f.1 f.1 = 0 := by
  constructor
  · intro h; exact h f
  · intro h g; exact iv4_inner_eq_zero_of_self_eq_zero (ν := ν) hrefl hposlaw f.2 g.2 h

abbrev iv4_osQuotient (ν : ProbabilityMeasure (IOSCfg N)) :=
  (PosCylSpace N) ⧸ (iv4_osNull (ν := ν))

include hrefl in
noncomputable def iv4_innerQuot (f g : iv4_osQuotient ν) : ℂ :=
  Quotient.liftOn₂' f g (fun x y => iv4_inner ν x.1 y.1) (by
    intro a₁ b₁ a₂ b₂ ha hb
    have ha' : a₁ - a₂ ∈ iv4_osNull (ν := ν) := by rwa [Submodule.quotientRel_def] at ha
    have hb' : b₁ - b₂ ∈ iv4_osNull (ν := ν) := by rwa [Submodule.quotientRel_def] at hb
    have h1 : iv4_inner ν a₁.1 b₁.1 - iv4_inner ν a₂.1 b₁.1 = 0 := by
      have heq : a₁.1 = (a₁ - a₂).1 + a₂.1 := by simp
      rw [heq, iv4_inner_add_left (a₁ - a₂).2 a₂.2 b₁.2, ha' b₁, zero_add, sub_self]
    have h2 : iv4_inner ν a₂.1 b₁.1 - iv4_inner ν a₂.1 b₂.1 = 0 := by
      have heq : b₁.1 = (b₁ - b₂).1 + b₂.1 := by simp
      rw [heq, iv4_inner_add_right a₂.2 (b₁ - b₂).2 b₂.2,
          iv4_inner_conj_symm (ν := ν) hrefl a₂.2 (b₁ - b₂).2, hb' a₂,
          map_zero, zero_add, sub_self]
    linear_combination h1 + h2)

include hrefl hposlaw in
@[instance_reducible]
noncomputable def iv4_osCore : InnerProductSpace.Core ℂ (iv4_osQuotient ν) where
  inner := iv4_innerQuot hrefl
  conj_inner_symm := by
    rintro f g
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ f
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ g
    exact (iv4_inner_conj_symm (ν := ν) hrefl x.2 y.2).symm
  re_inner_nonneg := by
    rintro f
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ f
    exact iv4_positivity (ν := ν) hposlaw x.2
  add_left := by
    rintro f g h
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ f
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ g
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ h
    exact iv4_inner_add_left x.2 y.2 w.2
  smul_left := by
    rintro f g c
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ f
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ g
    exact iv4_inner_smul_left c x.2 y.2
  definite := by
    rintro f hf
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ f
    rw [Submodule.Quotient.mk_eq_zero]
    exact (iv4_mem_osNull_iff (ν := ν) hrefl hposlaw).mpr hf

/-! ## ITEM 4 & ITEM 3: reflection invariance, Stone–Weierstrass & L² density -/

include hrefl in
theorem iv4_inner_reflect {F G : IOSCfg N → ℂ}
    (hF : F ∈ PosCylSpace N) (hG : G ∈ PosCylSpace N) :
    iv4_inner ν (fun W => F (suIReflect W)) (fun W => G (suIReflect W))
      = iv4_inner ν F G := by
  obtain ⟨s, hs, -⟩ := hF
  obtain ⟨t, ht, -⟩ := hG
  exact iv4_hrefl_complex (ν := ν) hrefl (iv4_isCylC_mul (iv4_isCylC_conj hs) (iv4_isCylC_reflect ht))

def iv4_cylAlgebra (N : ℕ) : Subalgebra ℝ C(IOSCfg N, ℝ) where
  carrier := {g | ∃ s, IsCylinderOn N s g}
  add_mem' := by rintro a b ⟨s, hs⟩ ⟨t, ht⟩; exact ⟨s ∪ t, iv4_cylOn_add hs ht⟩
  mul_mem' := by rintro a b ⟨s, hs⟩ ⟨t, ht⟩; exact ⟨s ∪ t, iv4_cylOn_mul hs ht⟩
  algebraMap_mem' r := ⟨∅, iv4_cylOn_const r ∅⟩

theorem iv4_cylAlgebra_separates (N : ℕ) : (iv4_cylAlgebra N).SeparatesPoints := by
  intro x y hxy
  have hne : ∃ e : IEdge, x e ≠ y e := by
    by_contra h; push Not at h; exact hxy (funext h)
  obtain ⟨e, he⟩ := hne
  have hmat : ∃ i j : Fin N,
      (x e : Matrix (Fin N) (Fin N) ℂ) i j ≠ (y e : Matrix (Fin N) (Fin N) ℂ) i j := by
    by_contra h; push Not at h
    exact he (Subtype.ext (Subtype.ext (Matrix.ext fun i j => h i j)))
  obtain ⟨i, j, hij⟩ := hmat
  have hcoord : Continuous (fun W : IOSCfg N => (W e : Matrix (Fin N) (Fin N) ℂ) i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp ((continuous_subtypeVal (p := fun A : Matrix (Fin N) (Fin N) ℂ => A ∈ Matrix.unitaryGroup (Fin N) ℂ)).comp ((continuous_subtypeVal (p := fun U : Matrix.unitaryGroup (Fin N) ℂ => U ∈ SUN N)).comp (continuous_apply e))))
  by_cases hre : ((x e : Matrix (Fin N) (Fin N) ℂ) i j).re
      ≠ ((y e : Matrix (Fin N) (Fin N) ℂ) i j).re
  · refine ⟨_, ⟨⟨fun W => ((W e : Matrix (Fin N) (Fin N) ℂ) i j).re,
        Complex.continuous_re.comp hcoord⟩,
      ⟨{e}, fun W W' h => by simp only [ContinuousMap.coe_mk, h e (Finset.mem_singleton_self e)]⟩, rfl⟩, hre⟩
  · push Not at hre
    have him : ((x e : Matrix (Fin N) (Fin N) ℂ) i j).im
        ≠ ((y e : Matrix (Fin N) (Fin N) ℂ) i j).im :=
      fun h => hij (Complex.ext hre h)
    refine ⟨_, ⟨⟨fun W => ((W e : Matrix (Fin N) (Fin N) ℂ) i j).im,
        Complex.continuous_im.comp hcoord⟩,
      ⟨{e}, fun W W' h => by simp only [ContinuousMap.coe_mk, h e (Finset.mem_singleton_self e)]⟩, rfl⟩, him⟩

theorem iv4_cyl_uniform_dense (N : ℕ) :
    (iv4_cylAlgebra N).topologicalClosure = ⊤ :=
  ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
    (iv4_cylAlgebra N) (iv4_cylAlgebra_separates N)

theorem iv4_cyl_uniform_approx (N : ℕ) (g : C(IOSCfg N, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset IEdge) (F : IOSCfg N → ℝ), Continuous F ∧ IsCylinderOn N s F ∧
      ∀ W, |g W - F W| < ε := by
  have hmem : g ∈ closure ((iv4_cylAlgebra N) : Set C(IOSCfg N, ℝ)) := by
    change g ∈ (iv4_cylAlgebra N).topologicalClosure
    rw [iv4_cyl_uniform_dense]; trivial
  obtain ⟨a, ha, hdist⟩ := Metric.mem_closure_iff.mp hmem ε hε
  obtain ⟨s, hcyl⟩ := ha
  refine ⟨s, a, a.continuous, hcyl, fun W => ?_⟩
  have h1 : |g W - a W| ≤ dist g a := by
    rw [← Real.norm_eq_abs, dist_eq_norm]
    exact ContinuousMap.norm_coe_le_norm (g - a) W
  exact lt_of_le_of_lt h1 hdist

theorem iv4_cylinder_dense
    (hdense : ∀ (g : IOSCfg N → ℝ),
      MemLp g 2 ((ν : Measure (IOSCfg N))) → ∀ ε : ENNReal, 0 < ε →
      ∃ (h : IOSCfg N → ℝ), Continuous h ∧
        eLpNorm (g - h) 2 ((ν : Measure (IOSCfg N))) < ε)
    (hbound : ∀ (k : IOSCfg N → ℝ), Continuous k → ∀ δ : ℝ, 0 ≤ δ →
      (∀ W, |k W| ≤ δ) →
      eLpNorm k 2 ((ν : Measure (IOSCfg N))) ≤ ENNReal.ofReal δ)
    {g : IOSCfg N → ℝ} (hg : MemLp g 2 ((ν : Measure (IOSCfg N))))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset IEdge) (F : IOSCfg N → ℝ), Continuous F ∧ IsCylinderOn N s F ∧
      eLpNorm (g - F) 2 ((ν : Measure (IOSCfg N))) < ENNReal.ofReal ε := by
  have hε2 : 0 < ε / 2 := by linarith
  obtain ⟨h, hh, h1⟩ := hdense g hg (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.mpr hε2)
  obtain ⟨s, F, hFc, hcyl, happr⟩ := iv4_cyl_uniform_approx N ⟨h, hh⟩ hε2
  have h2 : eLpNorm (h - F) 2 ((ν : Measure (IOSCfg N))) ≤ ENNReal.ofReal (ε / 2) :=
    hbound (h - F) (hh.sub hFc) (ε / 2) hε2.le fun W => (happr W).le
  refine ⟨s, F, hFc, hcyl, ?_⟩
  have htri : eLpNorm (g - F) 2 ((ν : Measure (IOSCfg N)))
      ≤ eLpNorm (g - h) 2 ((ν : Measure (IOSCfg N)))
        + eLpNorm (h - F) 2 ((ν : Measure (IOSCfg N))) := by
    have hrw : g - F = (g - h) + (h - F) := by abel
    rw [hrw]
    exact eLpNorm_add_le (by norm_num : (1 : ENNReal) ≤ 2)
  have hsum : ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) = ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_add hε2.le hε2.le]; ring_nf
  calc eLpNorm (g - F) 2 ((ν : Measure (IOSCfg N)))
      ≤ eLpNorm (g - h) 2 ((ν : Measure (IOSCfg N)))
        + eLpNorm (h - F) 2 ((ν : Measure (IOSCfg N))) := htri
    _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
        ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h2) h1 h2
    _ = ENNReal.ofReal ε := hsum

end CarriedLaws

/-! ## Wiring (B23): instantiating the carried laws from IV3 -/

section Wiring

variable {N : ℕ} {β : ℝ} {ν : ProbabilityMeasure (IOSCfg N)} {φ : ℕ → ℕ}

theorem iv4_wiring_shift (hφ : StrictMono φ)
    (hconv : Tendsto (fun k => iv2_nuM_seq N β (φ k)) atTop (𝓝 ν))
    (τ : ℤ) {s : Finset IEdge} {F : IOSCfg N → ℝ}
    (hF : Continuous F) (hcyl : IsCylinderOn N s F) :
    ∫ W, F (suIShift τ W) ∂((ν : Measure (IOSCfg N)))
      = ∫ W, F W ∂((ν : Measure (IOSCfg N))) :=
  iv3_translation_invariant hφ hconv hF hcyl τ

theorem iv4_wiring_reflect (hφ : StrictMono φ)
    (hconv : Tendsto (fun k => iv2_nuM_seq N β (φ k)) atTop (𝓝 ν))
    {s : Finset IEdge} {F : IOSCfg N → ℝ}
    (hF : Continuous F) (hcyl : IsCylinderOn N s F) :
    ∫ W, F (suIReflect W) ∂((ν : Measure (IOSCfg N)))
      = ∫ W, F W ∂((ν : Measure (IOSCfg N))) :=
  iv3_reflection_invariant hφ hconv hF hcyl

theorem iv4_wiring_pos (hβ : 0 ≤ β) (hφ : StrictMono φ)
    (hconv : Tendsto (fun k => iv2_nuM_seq N β (φ k)) atTop (𝓝 ν))
    {s : Finset IEdge} {F : IOSCfg N → ℝ}
    (hF : Continuous F) (hcyl : IsCylinderOn N s F) (hpos : PosTimeSupport s) :
    0 ≤ ∫ W, F W * F (suIReflect W) ∂((ν : Measure (IOSCfg N))) :=
  iv3_os_positivity hβ hφ hconv hF hcyl hpos

end Wiring

end YangMills.DualBook
