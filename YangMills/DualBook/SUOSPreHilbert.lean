import YangMills.DualBook.SUReflectionPositivity
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# 4D SU(N) Osterwalder–Schrader Pre-Hilbert Space

Constructs the complex OS pre-Hilbert space on positive-half observables of 4D `SU(N)`
lattice gauge theory, following the sequence:
1. Real bilinear form `osBilinReal` & complex sesquilinear form `osInner`
   (conjugate-linear in the first argument, linear in the second, matching Mathlib's
   `InnerProductSpace ℂ`).
2. Positive semi-definiteness (`osInner_self_re_nonneg`) from `suExpect_mul_reflect_nonneg`.
3. Cauchy–Schwarz (`osInner_cauchy_schwarz`).
4. Null cone submodule (`osNullSubmodule`).
5. Quotient (`OSPreHilbert`) and `InnerProductSpace.Core ℂ`.
-/

namespace YangMills.DualBook

open MeasureTheory

/-- Continuous complex-valued observables supported on positive-half edges `E_+`. -/
structure PosObs (M N : ℕ) [NeZero (2 * M)] where
  toFun : SUCfg (2 * M) N → ℂ
  continuous_toFun : Continuous toFun
  supported : ∀ U V : SUCfg (2 * M) N, (∀ e, isPosEdge M e → U e = V e) → toFun U = toFun V

namespace PosObs

variable {M N : ℕ} [NeZero (2 * M)]

@[ext]
theorem ext {F G : PosObs M N} (h : ∀ U, F.toFun U = G.toFun U) : F = G := by
  cases F; cases G; congr; funext U; exact h U

theorem continuous_re (F : PosObs M N) : Continuous (fun U => (F.toFun U).re) :=
  Complex.continuous_re.comp F.continuous_toFun

theorem continuous_im (F : PosObs M N) : Continuous (fun U => (F.toFun U).im) :=
  Complex.continuous_im.comp F.continuous_toFun

theorem supported_re (F : PosObs M N) : SupportedOnPos M (fun U => (F.toFun U).re) :=
  fun U V hUV => congrArg Complex.re (F.supported U V hUV)

theorem supported_im (F : PosObs M N) : SupportedOnPos M (fun U => (F.toFun U).im) :=
  fun U V hUV => congrArg Complex.im (F.supported U V hUV)

instance : Zero (PosObs M N) :=
  ⟨⟨fun _ => 0, continuous_const, fun _ _ _ => rfl⟩⟩

instance : Add (PosObs M N) :=
  ⟨fun F G => ⟨fun U => F.toFun U + G.toFun U,
    F.continuous_toFun.add G.continuous_toFun,
    fun U V hUV => by rw [F.supported U V hUV, G.supported U V hUV]⟩⟩

instance : Neg (PosObs M N) :=
  ⟨fun F => ⟨fun U => -F.toFun U,
    F.continuous_toFun.neg,
    fun U V hUV => by rw [F.supported U V hUV]⟩⟩

instance : Sub (PosObs M N) :=
  ⟨fun F G => ⟨fun U => F.toFun U - G.toFun U,
    F.continuous_toFun.sub G.continuous_toFun,
    fun U V hUV => by rw [F.supported U V hUV, G.supported U V hUV]⟩⟩

instance : SMul ℂ (PosObs M N) :=
  ⟨fun c F => ⟨fun U => c * F.toFun U,
    continuous_const.mul F.continuous_toFun,
    fun U V hUV => by rw [F.supported U V hUV]⟩⟩

instance : AddCommGroup (PosObs M N) where
  add_assoc a b c := ext fun U => add_assoc _ _ _
  zero_add a := ext fun U => zero_add _
  add_zero a := ext fun U => add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := ext fun U => neg_add_cancel _
  add_comm a b := ext fun U => add_comm _ _
  sub_eq_add_neg a b := ext fun U => sub_eq_add_neg _ _

instance : Module ℂ (PosObs M N) where
  one_smul _ := ext fun _ => one_mul _
  mul_smul _ _ _ := ext fun _ => mul_assoc _ _ _
  smul_zero _ := ext fun _ => mul_zero _
  smul_add _ _ _ := ext fun _ => mul_add _ _ _
  add_smul _ _ _ := ext fun _ => add_mul _ _ _
  zero_smul _ := ext fun _ => zero_mul _

end PosObs

section RealBilin

variable {M N : ℕ} [NeZero (2 * M)]

/-- Real OS bilinear form `B(f, g) = ⟨f · Θ g⟩_{2M, N, β}`. -/
noncomputable def osBilinReal (β : ℝ) (f g : SUCfg (2 * M) N → ℝ) : ℝ :=
  suExpect (L := 2 * M) (N := N) β (fun U => f U * g (suReflect U))

private theorem integrable_suExpect_term (β : ℝ) {h : SUCfg (2 * M) N → ℝ} (hh : Continuous h) :
    Integrable (fun U => h U * suBoltzmann (L := 2 * M) (N := N) β U) (suHaarProd (2 * M) N) := by
  have : BorelSpace (SUCfg (2 * M) N) := Pi.borelSpace
  exact (hh.mul (suBoltzmann_continuous β)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem osBilinReal_symm (β : ℝ) (f g : SUCfg (2 * M) N → ℝ) :
    osBilinReal (M := M) (N := N) β f g = osBilinReal (M := M) (N := N) β g f := by
  unfold osBilinReal
  rw [← suExpect_reflect β (fun U => f U * g (suReflect U))]
  congr 1; funext U
  rw [suReflect_involutive, mul_comm]

omit [NeZero (2 * M)] in
private theorem continuous_suReflect_os :
    Continuous (suReflect (L := 2 * M) (N := N)) := by
  refine continuous_pi fun e => ?_
  unfold suReflect; split_ifs
  · exact continuous_inv.comp (continuous_apply _)
  · exact continuous_apply _

theorem osBilinReal_add_left (β : ℝ) {f₁ f₂ g : SUCfg (2 * M) N → ℝ}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (hg : Continuous g) :
    osBilinReal (M := M) (N := N) β (fun U => f₁ U + f₂ U) g =
      osBilinReal (M := M) (N := N) β f₁ g + osBilinReal (M := M) (N := N) β f₂ g := by
  unfold osBilinReal suExpect
  have h1 : Integrable (fun U => f₁ U * g (suReflect U) * suBoltzmann (L := 2 * M) (N := N) β U)
      (suHaarProd (2 * M) N) :=
    integrable_suExpect_term (M := M) (N := N) β
      (hf₁.mul (hg.comp (continuous_suReflect_os (M := M) (N := N))))
  have h2 : Integrable (fun U => f₂ U * g (suReflect U) * suBoltzmann (L := 2 * M) (N := N) β U)
      (suHaarProd (2 * M) N) :=
    integrable_suExpect_term (M := M) (N := N) β
      (hf₂.mul (hg.comp (continuous_suReflect_os (M := M) (N := N))))
  have heq : (fun U => (f₁ U + f₂ U) * g (suReflect U) * suBoltzmann (L := 2 * M) (N := N) β U) =
      fun U => f₁ U * g (suReflect U) * suBoltzmann (L := 2 * M) (N := N) β U +
        f₂ U * g (suReflect U) * suBoltzmann (L := 2 * M) (N := N) β U := by
    funext U; ring
  rw [heq, integral_add h1 h2, mul_add]

theorem osBilinReal_smul_left (β : ℝ) (c : ℝ) (f g : SUCfg (2 * M) N → ℝ) :
    osBilinReal (M := M) (N := N) β (fun U => c * f U) g =
      c * osBilinReal (M := M) (N := N) β f g := by
  unfold osBilinReal suExpect
  have heq : (fun U => (c * f U) * g (suReflect U) * suBoltzmann (L := 2 * M) (N := N) β U) =
      fun U => c * (f U * g (suReflect U) * suBoltzmann (L := 2 * M) (N := N) β U) := by
    funext U; ring
  rw [heq, integral_const_mul]; ring

theorem osBilinReal_add_right (β : ℝ) {f g₁ g₂ : SUCfg (2 * M) N → ℝ}
    (hf : Continuous f) (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) :
    osBilinReal (M := M) (N := N) β f (fun U => g₁ U + g₂ U) =
      osBilinReal (M := M) (N := N) β f g₁ + osBilinReal (M := M) (N := N) β f g₂ := by
  rw [osBilinReal_symm, osBilinReal_add_left β hg₁ hg₂ hf,
    osBilinReal_symm β g₁ f, osBilinReal_symm β g₂ f]

theorem osBilinReal_smul_right (β : ℝ) (c : ℝ) (f g : SUCfg (2 * M) N → ℝ) :
    osBilinReal (M := M) (N := N) β f (fun U => c * g U) =
      c * osBilinReal (M := M) (N := N) β f g := by
  rw [osBilinReal_symm, osBilinReal_smul_left, osBilinReal_symm]

theorem osBilinReal_sub_left (β : ℝ) {f₁ f₂ g : SUCfg (2 * M) N → ℝ}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (hg : Continuous g) :
    osBilinReal (M := M) (N := N) β (fun U => f₁ U - f₂ U) g =
      osBilinReal (M := M) (N := N) β f₁ g - osBilinReal (M := M) (N := N) β f₂ g := by
  have heq : (fun U => f₁ U - f₂ U) = fun U => f₁ U + (-1) * f₂ U := by funext U; ring
  have hneg : Continuous (fun U => (-1 : ℝ) * f₂ U) := continuous_const.mul hf₂
  rw [heq, osBilinReal_add_left β hf₁ hneg hg,
    osBilinReal_smul_left]; ring

end RealBilin

section ComplexOS

variable {M N : ℕ} [NeZero (2 * M)]

/-- Complex OS sesquilinear form on `PosObs M N`:
conjugate-linear in the first argument, linear in the second. -/
noncomputable def osInner (β : ℝ) (F G : PosObs M N) : ℂ :=
  ⟨osBilinReal (M := M) (N := N) β (fun U => (F.toFun U).re) (fun U => (G.toFun U).re) +
     osBilinReal (M := M) (N := N) β (fun U => (F.toFun U).im) (fun U => (G.toFun U).im),
   osBilinReal (M := M) (N := N) β (fun U => (F.toFun U).re) (fun U => (G.toFun U).im) -
     osBilinReal (M := M) (N := N) β (fun U => (F.toFun U).im) (fun U => (G.toFun U).re)⟩

theorem osInner_conj_symm (β : ℝ) (F G : PosObs M N) :
    starRingEnd ℂ (osInner β F G) = osInner β G F := by
  apply Complex.ext
  · simp only [osInner, Complex.conj_re]
    rw [osBilinReal_symm β (fun U => (F.toFun U).re),
      osBilinReal_symm β (fun U => (F.toFun U).im)]
  · simp only [osInner, Complex.conj_im]
    rw [osBilinReal_symm β (fun U => (F.toFun U).re),
      osBilinReal_symm β (fun U => (F.toFun U).im)]
    ring

theorem osInner_self_im (β : ℝ) (F : PosObs M N) : (osInner β F F).im = 0 := by
  simp only [osInner]
  rw [osBilinReal_symm β (fun U => (F.toFun U).re) (fun U => (F.toFun U).im)]
  ring

/-- **Rung 1 (PSD):** `0 ≤ Re ⟨F, F⟩_OS`, directly from `suExpect_mul_reflect_nonneg`. -/
theorem osInner_self_re_nonneg {β : ℝ} (hβ : 0 ≤ β) (F : PosObs M N) :
    0 ≤ (osInner β F F).re := by
  simp only [osInner, osBilinReal]
  exact add_nonneg
    (suExpect_mul_reflect_nonneg hβ F.continuous_re F.supported_re)
    (suExpect_mul_reflect_nonneg hβ F.continuous_im F.supported_im)

theorem osInner_add_left (β : ℝ) (F₁ F₂ G : PosObs M N) :
    osInner β (F₁ + F₂) G = osInner β F₁ G + osInner β F₂ G := by
  apply Complex.ext
  · simp only [osInner, Complex.add_re]
    change osBilinReal β (fun U => (F₁.toFun U).re + (F₂.toFun U).re) (fun U => (G.toFun U).re) +
        osBilinReal β (fun U => (F₁.toFun U).im + (F₂.toFun U).im) (fun U => (G.toFun U).im) = _
    rw [osBilinReal_add_left β F₁.continuous_re F₂.continuous_re G.continuous_re,
      osBilinReal_add_left β F₁.continuous_im F₂.continuous_im G.continuous_im]
    ring
  · simp only [osInner, Complex.add_im]
    change osBilinReal β (fun U => (F₁.toFun U).re + (F₂.toFun U).re) (fun U => (G.toFun U).im) -
        osBilinReal β (fun U => (F₁.toFun U).im + (F₂.toFun U).im) (fun U => (G.toFun U).re) = _
    rw [osBilinReal_add_left β F₁.continuous_re F₂.continuous_re G.continuous_im,
      osBilinReal_add_left β F₁.continuous_im F₂.continuous_im G.continuous_re]
    ring

theorem osInner_smul_left (β : ℝ) (c : ℂ) (F G : PosObs M N) :
    osInner β (c • F) G = starRingEnd ℂ c * osInner β F G := by
  apply Complex.ext
  · simp only [osInner, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    change osBilinReal β (fun U => c.re * (F.toFun U).re - c.im * (F.toFun U).im)
          (fun U => (G.toFun U).re) +
        osBilinReal β (fun U => c.re * (F.toFun U).im + c.im * (F.toFun U).re)
          (fun U => (G.toFun U).im) = _
    have hrr : Continuous (fun U => c.re * (F.toFun U).re) := continuous_const.mul F.continuous_re
    have hii : Continuous (fun U => c.im * (F.toFun U).im) := continuous_const.mul F.continuous_im
    have hri : Continuous (fun U => c.re * (F.toFun U).im) := continuous_const.mul F.continuous_im
    have hir : Continuous (fun U => c.im * (F.toFun U).re) := continuous_const.mul F.continuous_re
    rw [osBilinReal_sub_left β hrr hii G.continuous_re,
      osBilinReal_add_left β hri hir G.continuous_im,
      osBilinReal_smul_left, osBilinReal_smul_left,
      osBilinReal_smul_left, osBilinReal_smul_left]
    ring
  · simp only [osInner, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    change osBilinReal β (fun U => c.re * (F.toFun U).re - c.im * (F.toFun U).im)
          (fun U => (G.toFun U).im) -
        osBilinReal β (fun U => c.re * (F.toFun U).im + c.im * (F.toFun U).re)
          (fun U => (G.toFun U).re) = _
    have hrr : Continuous (fun U => c.re * (F.toFun U).re) := continuous_const.mul F.continuous_re
    have hii : Continuous (fun U => c.im * (F.toFun U).im) := continuous_const.mul F.continuous_im
    have hri : Continuous (fun U => c.re * (F.toFun U).im) := continuous_const.mul F.continuous_im
    have hir : Continuous (fun U => c.im * (F.toFun U).re) := continuous_const.mul F.continuous_re
    rw [osBilinReal_sub_left β hrr hii G.continuous_im,
      osBilinReal_add_left β hri hir G.continuous_re,
      osBilinReal_smul_left, osBilinReal_smul_left,
      osBilinReal_smul_left, osBilinReal_smul_left]
    ring

theorem osInner_add_right (β : ℝ) (F G₁ G₂ : PosObs M N) :
    osInner β F (G₁ + G₂) = osInner β F G₁ + osInner β F G₂ := by
  rw [← osInner_conj_symm β (G₁ + G₂) F, osInner_add_left, map_add,
    osInner_conj_symm, osInner_conj_symm]

theorem osInner_smul_right (β : ℝ) (c : ℂ) (F G : PosObs M N) :
    osInner β F (c • G) = c * osInner β F G := by
  rw [← osInner_conj_symm β (c • G) F, osInner_smul_left, map_mul,
    Complex.conj_conj, osInner_conj_symm]

theorem osInner_zero_left (β : ℝ) (G : PosObs M N) : osInner β 0 G = 0 := by
  have h := osInner_smul_left β 0 (0 : PosObs M N) G
  simpa using h

theorem osInner_zero_right (β : ℝ) (F : PosObs M N) : osInner β F 0 = 0 := by
  rw [← osInner_conj_symm, osInner_zero_left, map_zero]

/-- **Rung 2 (Cauchy–Schwarz):** `‖⟨F, G⟩_OS‖^2 ≤ Re⟨F, F⟩_OS · Re⟨G, G⟩_OS`. -/
theorem osInner_cauchy_schwarz {β : ℝ} (hβ : 0 ≤ β) (F G : PosObs M N) :
    ‖osInner β F G‖ ^ 2 ≤ (osInner β F F).re * (osInner β G G).re := by
  by_cases hFG : osInner β F G = 0
  · rw [hFG, norm_zero, sq, zero_mul]
    exact mul_nonneg (osInner_self_re_nonneg hβ F) (osInner_self_re_nonneg hβ G)
  · set z : ℂ := osInner β F G
    set r : ℝ := ‖z‖
    have hr : 0 < r := norm_pos_iff.mpr hFG
    set u : ℂ := z / (r : ℂ)
    have hu_norm : u * starRingEnd ℂ u = 1 := by
      simp only [u, map_div₀, Complex.conj_ofReal]
      have hmul : z * starRingEnd ℂ z = ((r : ℂ) ^ 2) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; simp [r]
      field_simp [ne_of_gt hr]
      exact hmul
    have hu_re : (starRingEnd ℂ u * z).re = r := by
      have h1 : starRingEnd ℂ u * z = (r : ℂ) := by
        simp only [u, map_div₀, Complex.conj_ofReal]
        have hmul : starRingEnd ℂ z * z = ((r : ℂ) ^ 2) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; simp [r]
        field_simp [ne_of_gt hr]
        exact hmul
      rw [h1, Complex.ofReal_re]
    have hquad : ∀ t : ℝ,
        0 ≤ (osInner β F F).re + 2 * r * t + (osInner β G G).re * t ^ 2 := by
      intro t
      have h0 := osInner_self_re_nonneg hβ (u • F + (t : ℂ) • G)
      have hexp : osInner β (u • F + (t : ℂ) • G) (u • F + (t : ℂ) • G) =
          (starRingEnd ℂ u * u) * osInner β F F +
          (starRingEnd ℂ u * (t : ℂ)) * osInner β F G +
          ((t : ℂ) * u) * osInner β G F +
          ((t : ℂ) * (t : ℂ)) * osInner β G G := by
        rw [osInner_add_left, osInner_add_right, osInner_add_right,
          osInner_smul_left, osInner_smul_left, osInner_smul_left, osInner_smul_left,
          osInner_smul_right, osInner_smul_right, osInner_smul_right, osInner_smul_right,
          Complex.conj_ofReal]
        ring
      rw [hexp] at h0
      have h1 : starRingEnd ℂ u * u = 1 := by rw [mul_comm, hu_norm]
      have h2 : (starRingEnd ℂ u * (t : ℂ) * osInner β F G +
          (t : ℂ) * u * osInner β G F).re = 2 * r * t := by
        have hconj : (t : ℂ) * u * osInner β G F =
            starRingEnd ℂ (starRingEnd ℂ u * (t : ℂ) * osInner β F G) := by
          rw [map_mul, map_mul, Complex.conj_conj, Complex.conj_ofReal, osInner_conj_symm]
          ring
        rw [hconj, Complex.add_re, Complex.conj_re]
        have hre : (starRingEnd ℂ u * (t : ℂ) * osInner β F G).re = t * r := by
          have : starRingEnd ℂ u * (t : ℂ) * osInner β F G = (t : ℂ) * (starRingEnd ℂ u * z) := by
            simp only [z]; ring
          rw [this, Complex.re_ofReal_mul, hu_re]
        linarith
      have h3 : ((t : ℂ) * (t : ℂ) * osInner β G G).re = (osInner β G G).re * t ^ 2 := by
        have : (t : ℂ) * (t : ℂ) = ((t ^ 2 : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.re_ofReal_mul]; ring
      rw [h1, one_mul] at h0
      simp only [Complex.add_re] at h0 h2
      linarith [h0, h2, h3]
    by_cases hG : (osInner β G G).re = 0
    · exfalso
      have hlin := hquad (-((osInner β F F).re + 1) / (2 * r))
      rw [hG, zero_mul, add_zero] at hlin
      have h2r : 2 * r ≠ 0 := by positivity
      have : 2 * r * (-((osInner β F F).re + 1) / (2 * r)) = -((osInner β F F).re + 1) := by
        field_simp [h2r]
      linarith
    · have hGpos : 0 < (osInner β G G).re :=
        lt_of_le_of_ne (osInner_self_re_nonneg hβ G) (Ne.symm hG)
      have hmin := hquad (-r / (osInner β G G).re)
      have hne : (osInner β G G).re ≠ 0 := ne_of_gt hGpos
      have hcalc : (osInner β F F).re + 2 * r * (-r / (osInner β G G).re) +
          (osInner β G G).re * (-r / (osInner β G G).re) ^ 2 =
          ((osInner β F F).re * (osInner β G G).re - r ^ 2) / (osInner β G G).re := by
        field_simp [hne]; ring
      rw [hcalc, div_nonneg_iff] at hmin
      rcases hmin with ⟨hnum, _⟩ | ⟨_, hden⟩
      · linarith
      · linarith

theorem osInner_eq_zero_of_self_eq_zero {β : ℝ} (hβ : 0 ≤ β) {F : PosObs M N}
    (hF : (osInner β F F).re = 0) (G : PosObs M N) : osInner β F G = 0 := by
  have hcs := osInner_cauchy_schwarz hβ F G
  rw [hF, zero_mul] at hcs
  have hsq : ‖osInner β F G‖ ^ 2 = 0 := le_antisymm hcs (sq_nonneg _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- **Rung 3 (Null cone is a subspace):** `{ F | Re ⟨F, F⟩_OS = 0 }` as a `ℂ`-submodule. -/
noncomputable def osNullSubmodule (M N : ℕ) [NeZero (2 * M)] {β : ℝ} (hβ : 0 ≤ β) :
    Submodule ℂ (PosObs M N) where
  carrier := { F | (osInner β F F).re = 0 }
  zero_mem' := by simp [osInner_zero_left]
  add_mem' {F G} hF hG := by
    have hFG := osInner_eq_zero_of_self_eq_zero hβ hF G
    have hGF : osInner β G F = 0 := by rw [← osInner_conj_symm, hFG, map_zero]
    rw [Set.mem_ofPred_eq, osInner_add_left, osInner_add_right, osInner_add_right,
      hFG, hGF, add_zero, zero_add, Complex.add_re, hF, hG, add_zero]
  smul_mem' c {F} hF := by
    rw [Set.mem_ofPred_eq, osInner_smul_left, osInner_smul_right]
    have hFF : osInner β F F = 0 :=
      Complex.ext hF (osInner_self_im β F)
    rw [hFF, mul_zero, mul_zero, Complex.zero_re]

/-- **Rung 4 (Quotient):** The 4D `SU(N)` Osterwalder–Schrader pre-Hilbert space. -/
abbrev OSPreHilbert (M N : ℕ) [NeZero (2 * M)] {β : ℝ} (hβ : 0 ≤ β) :=
  PosObs M N ⧸ osNullSubmodule M N hβ

/-- Well-defined inner product on `OSPreHilbert M N hβ`. -/
noncomputable def osPreInner {β : ℝ} (hβ : 0 ≤ β) :
    OSPreHilbert M N hβ → OSPreHilbert M N hβ → ℂ :=
  Quotient.lift₂ (fun F G => osInner β F G) fun F₁ G₁ F₂ G₂ hF hG => by
    have hF' : (osInner β (F₁ - F₂) (F₁ - F₂)).re = 0 :=
      (Submodule.quotientRel_def (osNullSubmodule M N hβ)).mp hF
    have hG' : (osInner β (G₁ - G₂) (G₁ - G₂)).re = 0 :=
      (Submodule.quotientRel_def (osNullSubmodule M N hβ)).mp hG
    have h1 : osInner β F₁ G₁ - osInner β F₂ G₁ = 0 := by
      have := osInner_eq_zero_of_self_eq_zero hβ hF' G₁
      rw [sub_eq_add_neg, osInner_add_left, show -F₂ = (-1 : ℂ) • F₂ by simp,
        osInner_smul_left, map_neg, map_one, neg_one_mul] at this
      simpa [sub_eq_add_neg] using this
    have h2 : osInner β F₂ G₁ - osInner β F₂ G₂ = 0 := by
      have := osInner_eq_zero_of_self_eq_zero hβ hG' F₂
      rw [← osInner_conj_symm] at this
      have h0 : osInner β F₂ (G₁ - G₂) = 0 := by
        simpa using congrArg (starRingEnd ℂ) this
      rw [sub_eq_add_neg, osInner_add_right, show -G₂ = (-1 : ℂ) • G₂ by simp,
        osInner_smul_right, neg_one_mul] at h0
      simpa [sub_eq_add_neg] using h0
    linear_combination h1 + h2

/-- **Rung 5 (Pre-Hilbert Space):** `InnerProductSpace.Core ℂ (OSPreHilbert M N hβ)`. -/
@[instance_reducible]
noncomputable def osPreHilbertCore {β : ℝ} (hβ : 0 ≤ β) :
    InnerProductSpace.Core ℂ (OSPreHilbert M N hβ) where
  inner := osPreInner hβ
  conj_inner_symm x y := by
    refine Quotient.inductionOn₂ x y fun F G => ?_
    exact osInner_conj_symm β G F
  re_inner_nonneg x := by
    refine Quotient.inductionOn x fun F => ?_
    exact osInner_self_re_nonneg hβ F
  definite x hx := by
    revert hx
    refine Quotient.inductionOn x fun F hF => ?_
    have hre : (osInner β F F).re = 0 := congrArg Complex.re hF
    exact (Submodule.Quotient.mk_eq_zero (osNullSubmodule M N hβ)).mpr hre
  add_left x y z := by
    refine Quotient.inductionOn₃ x y z fun F₁ F₂ G => ?_
    exact osInner_add_left β F₁ F₂ G
  smul_left x y r := by
    refine Quotient.inductionOn₂ x y fun F G => ?_
    exact osInner_smul_left β r F G

end ComplexOS

end YangMills.DualBook
