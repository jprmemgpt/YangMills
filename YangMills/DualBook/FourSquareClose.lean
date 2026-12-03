/-
R247 — M3, THE CLOSE ASSEMBLY: Jacobi's four-square count, pointwise.

Given `jacobiCountHyp` (`r₄(N) = 8·σ̃(N)`), the theta side and the Eisenstein
side of Γ₀(4) are ONE function on the upper half plane:

    A τ := jacobiTheta (2 * τ) ^ 4  =  (4 * E2 (4τ) − E2 τ) / 3 =: C τ / 3.

Both faces are proven equal to the same explicit σ̃-book
`1 + 8·∑' σ̃(N)·e^{2πiNτ}` — closing by pure transitivity.
-/

import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Transform
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Summable
import YangMills.DualBook.LambertDischarge
import YangMills.DualBook.EisensteinSide

namespace YangMills.DualBook.FourSquareClose

open Complex EisensteinSeries ModularForm UpperHalfPlane ModularGroup
open YangMills.DualBook.EisensteinSide
open scoped MatrixGroups

/-! ## Section 0 — the house constants -/

/-- `2 * π * I` as one atom. -/
noncomputable def cpI : ℂ := 2 * (Real.pi : ℂ) * Complex.I

/-- The q'-book term: `cexp (2πi·N·τ)`. -/
noncomputable def eBook (τ : ℂ) (N : ℕ) : ℂ := Complex.exp (cpI * (N : ℂ) * τ)

/-! ## Section 1 — the complex Gaussian book -/

/-- The one-dimensional θ₃-nome family at `τ`: `cexp (2πi·z²·τ)`. -/
noncomputable def gZ (τ : ℂ) (z : ℤ) : ℂ := Complex.exp (cpI * ((z : ℂ) ^ 2) * τ)

/-- The nome term's magnitude: `|e^{2πi·z²·τ}| = e^{−2π·(im τ)·z²}`. -/
theorem gZ_abs {τ : ℂ} (_hτ : 0 < τ.im) (z : ℤ) :
    ‖gZ τ z‖ = Real.exp (-Real.pi * (2 * τ.im) * ((z : ℝ) ^ 2)) := by
  rw [gZ, Complex.norm_exp]
  congr 1
  simp only [cpI, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
    pow_two, Complex.intCast_re, Complex.intCast_im]
  ring

/-- The norm family is the certified real Gaussian at `t = 2·im τ`. -/
theorem gZ_norm_summable {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun z : ℤ => ‖gZ τ z‖ :=
  (thetaT_summable (by linarith : 0 < 2 * τ.im)).congr
    (fun z => (gZ_abs hτ z).symm)

/-- The fourfold θ₃-nome family on ℤ⁴. -/
noncomputable def g4 (τ : ℂ) (v : ℤ × ℤ × ℤ × ℤ) : ℂ :=
  gZ τ v.1 * gZ τ v.2.1 * gZ τ v.2.2.1 * gZ τ v.2.2.2

private theorem g4_nest (τ : ℂ) (v : ℤ × ℤ × ℤ × ℤ) :
    g4 τ v = gZ τ v.1 * (gZ τ v.2.1 * (gZ τ v.2.2.1 * gZ τ v.2.2.2)) := by
  simp only [g4]
  ring

set_option maxHeartbeats 2000000 in
-- Iterated 4-fold product summability over ℤ⁴ requires extra heartbeats.
theorem g4_summable {τ : ℂ} (hτ : 0 < τ.im) : Summable (g4 τ) := by
  have hNZ : Summable fun z : ℤ => ‖gZ τ z‖ := gZ_norm_summable hτ
  have h1 := hNZ.mul_norm hNZ
  have h2 := hNZ.mul_norm h1
  have h3 := hNZ.mul_norm h2
  exact h3.of_norm.congr (fun v => (g4_nest τ v).symm)

/-- The product theorem: the fourfold sum is the fourth power of the 1D tsum. -/
theorem g4_tsum {τ : ℂ} (hτ : 0 < τ.im) :
    ∑' v : ℤ × ℤ × ℤ × ℤ, g4 τ v = (∑' z : ℤ, gZ τ z) ^ 4 := by
  have hNZ : Summable fun z : ℤ => ‖gZ τ z‖ := gZ_norm_summable hτ
  have h1 := hNZ.mul_norm hNZ
  have h2 := hNZ.mul_norm h1
  have e1 := tsum_mul_tsum_of_summable_norm hNZ hNZ
  have e2 := tsum_mul_tsum_of_summable_norm hNZ h1
  have e3 := tsum_mul_tsum_of_summable_norm hNZ h2
  rw [tsum_congr (f := g4 τ)
      (g := fun v : ℤ × ℤ × ℤ × ℤ =>
        gZ τ v.1 * (gZ τ v.2.1 * (gZ τ v.2.2.1 * gZ τ v.2.2.2)))
      (fun v => g4_nest τ v)]
  rw [← e3, ← e2, ← e1]
  ring

/-! ## Section 2 — SEAM A1 (CLOSED): the theta tsum face -/

theorem theta_two_tsum (τ : ℂ) :
    jacobiTheta (2 * τ) = ∑' z : ℤ, gZ τ z := by
  unfold jacobiTheta gZ cpI
  refine tsum_congr fun z => ?_
  congr 1
  ring

/-! ## Section 3 — the complex count book and the theta face -/

theorem vecNorm_cast_c (v : ℤ × ℤ × ℤ × ℤ) :
    ((vecNorm v : ℕ) : ℂ)
      = (v.1 : ℂ) ^ 2 + (v.2.1 : ℂ) ^ 2 + (v.2.2.1 : ℂ) ^ 2
        + (v.2.2.2 : ℂ) ^ 2 := by
  rw [← Int.cast_natCast, vecNorm_cast_z]
  push_cast
  ring

theorem g4_fiber_eq {τ : ℂ} {m : ℕ}
    (v : ↥((vecNorm ⁻¹' {m} : Set (ℤ × ℤ × ℤ × ℤ)))) :
    g4 τ (v : ℤ × ℤ × ℤ × ℤ) = eBook τ m := by
  have hvm : vecNorm (v : ℤ × ℤ × ℤ × ℤ) = m :=
    Set.mem_singleton_iff.mp (Set.mem_preimage.mp v.property)
  have hn := vecNorm_cast_c (v : ℤ × ℤ × ℤ × ℤ)
  rw [hvm] at hn
  have hc : g4 τ (v : ℤ × ℤ × ℤ × ℤ)
      = Complex.exp ((cpI * (((v : ℤ × ℤ × ℤ × ℤ).1 : ℂ) ^ 2) * τ)
        + (cpI * (((v : ℤ × ℤ × ℤ × ℤ).2.1 : ℂ) ^ 2) * τ)
        + (cpI * (((v : ℤ × ℤ × ℤ × ℤ).2.2.1 : ℂ) ^ 2) * τ)
        + (cpI * (((v : ℤ × ℤ × ℤ × ℤ).2.2.2 : ℂ) ^ 2) * τ)) := by
    simp only [g4, gZ]
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  rw [hc, eBook, hn]
  congr 1
  ring

/-- The norm-`m` slice of the complex book. -/
noncomputable def cSlice (τ : ℂ) (m : ℕ) : ℂ :=
  ∑' v : ↥((vecNorm ⁻¹' {m} : Set (ℤ × ℤ × ℤ × ℤ))),
    g4 τ (v : ℤ × ℤ × ℤ × ℤ)

theorem cSlice_eq (τ : ℂ) (m : ℕ) :
    cSlice τ m = ((r4Count m : ℕ) : ℂ) * eBook τ m := by
  unfold cSlice r4Count
  rw [tsum_fintype, Finset.sum_congr rfl (fun v _ => g4_fiber_eq v),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem cSlice_hasSum {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun m : ℕ => cSlice τ m) (jacobiTheta (2 * τ) ^ 4) := by
  have hF : HasSum (g4 τ) (jacobiTheta (2 * τ) ^ 4) := by
    have hs := (g4_summable hτ).hasSum
    rwa [g4_tsum hτ, ← theta_two_tsum] at hs
  exact HasSum.tsum_fiberwise hF vecNorm

theorem cSlice_zero (τ : ℂ) : cSlice τ 0 = 1 := by
  rw [cSlice_eq, r4Count_zero]
  simp [eBook]

theorem r4_eq_sigmaTilde (hjc : jacobiCountHyp) {N : ℕ} (hN : 0 < N) :
    r4Count N = 8 * sigmaTilde N := by
  have h := (jacobiCountHyp_iff_classical.mp hjc) (N - 1)
  rw [Nat.sub_add_cancel hN] at h
  exact_mod_cast h

theorem theta_face (hjc : jacobiCountHyp) {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiTheta (2 * τ) ^ 4
      = 1 + 8 * ∑' m : ℕ, (((sigmaTilde (m + 1) : ℕ) : ℂ)
          * eBook τ (m + 1)) := by
  have h3 := cSlice_hasSum hτ
  have hsplit := Summable.sum_add_tsum_nat_add 1 h3.summable
  have hr : ∑ i ∈ Finset.range 1, cSlice τ i = cSlice τ 0 := by simp
  rw [hr, cSlice_zero] at hsplit
  rw [h3.tsum_eq] at hsplit
  rw [← hsplit]
  congr 1
  rw [tsum_congr (f := fun n : ℕ => cSlice τ (n + 1))
      (g := fun m : ℕ => (8 : ℂ) * (((sigmaTilde (m + 1) : ℕ) : ℂ)
          * eBook τ (m + 1)))
      (fun n => by
        rw [cSlice_eq, r4_eq_sigmaTilde hjc (Nat.succ_pos n)]
        push_cast
        ring)]
  exact tsum_mul_left

/-! ## Section 4 — the Eisenstein side: E2's q-face and the σ̃-regroup -/

def sigOne (N : ℕ) : ℕ := ∑ d ∈ Nat.divisors N, d

/-! ### SEAM A2 (CLOSED): E2's q-face -/

theorem e2_face (τ : ℍ) :
    E2 τ = 1 - 24 * ∑' n : ℕ, ((sigOne (n + 1) : ℕ) : ℂ)
        * eBook ((τ : ℍ) : ℂ) (n + 1) := by
  rw [E2_eq_tsum_cexp,
    tsum_pnat_eq_tsum_succ (f := fun n : ℕ =>
      ((ArithmeticFunction.sigma 1 n : ℕ) : ℂ)
        * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((τ : ℍ) : ℂ)) ^ n)]
  congr 2
  refine tsum_congr fun n => ?_
  have hsig : ((ArithmeticFunction.sigma 1 (n + 1) : ℕ) : ℂ) = ((sigOne (n + 1) : ℕ) : ℂ) := by
    simp [ArithmeticFunction.sigma_apply, sigOne]
  have hq : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((τ : ℍ) : ℂ)) ^ (n + 1)
      = eBook ((τ : ℍ) : ℂ) (n + 1) := by
    rw [eBook, cpI, ← Complex.exp_natCast_mul]
    congr 1
    ring
  rw [hsig, hq]

theorem eBook_abs {τ : ℂ} (_hτ : 0 < τ.im) (N : ℕ) :
    ‖eBook τ N‖ = Real.exp (-Real.pi * (2 * τ.im) * ((N : ℕ) : ℝ)) := by
  rw [eBook, Complex.norm_exp]
  congr 1
  simp only [cpI, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
    Complex.natCast_re, Complex.natCast_im]
  ring

theorem sigOne_le (N : ℕ) : sigOne N ≤ (N + 1) * (N + 1) := by
  have hd : ∀ d ∈ Nat.divisors N, d ≤ N := by
    intro d hd'
    have hmem := Nat.mem_divisors.mp hd'
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero hmem.2) hmem.1
  have h1 : sigOne N ≤ (Nat.divisors N).card * N := by
    calc sigOne N = ∑ d ∈ Nat.divisors N, d := rfl
      _ ≤ ∑ d ∈ Nat.divisors N, N := Finset.sum_le_sum (fun d hd' => hd d hd')
      _ = (Nat.divisors N).card * N := by rw [Finset.sum_const]; simp
  have h2 : (Nat.divisors N).card ≤ N + 1 := by
    have hsub : Nat.divisors N ⊆ Finset.range (N + 1) := by
      intro d hd'
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hd d hd'))
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
  nlinarith [h1, h2]

theorem quad_book_summable {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun m : ℕ => (((m + 2 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ))
      * Real.exp (-Real.pi * (2 * τ.im) * ((m + 1 : ℕ) : ℝ)) := by
  set q : ℝ := Real.exp (-Real.pi * (2 * τ.im)) with hq_def
  have hQpos : 0 < q := Real.exp_pos _
  have hQlt : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hg0 : Summable fun n : ℕ => ((n : ℝ) ^ 2) * q ^ n :=
    summable_pow_mul_geometric_of_norm_lt_one 2
      (by rw [Real.norm_eq_abs, abs_of_pos hQpos]; exact hQlt)
  have hg2 : Summable fun m : ℕ => (((m + 2 : ℕ) : ℝ) ^ 2) * q ^ (m + 2) :=
    (summable_nat_add_iff 2).mpr hg0
  have hg3 := hg2.mul_left q⁻¹
  refine hg3.congr fun m => ?_
  have hpow : q ^ (m + 2) = q * q ^ (m + 1) := by rw [pow_succ']
  have hexp : Real.exp (-Real.pi * (2 * τ.im) * ((m + 1 : ℕ) : ℝ)) = q ^ (m + 1) := by
    rw [hq_def, ← Real.exp_natCast_mul]
    congr 1
    ring
  rw [hpow, hexp, pow_two]
  have hqne : q ≠ 0 := hQpos.ne'
  field_simp

theorem sigOne_book_summable {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun n : ℕ => ((sigOne (n + 1) : ℕ) : ℂ) * eBook τ (n + 1) := by
  refine (Summable.of_nonneg_of_le ?_ ?_ (quad_book_summable hτ)).of_norm
  · intro n; exact norm_nonneg _
  · intro n
    rw [norm_mul, Complex.norm_natCast, eBook_abs hτ]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast sigOne_le (n + 1))
      (Real.exp_nonneg _)

theorem sigOne_book4_summable {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun n : ℕ => ((sigOne (n + 1) : ℕ) : ℂ) * eBook τ (4 * (n + 1)) := by
  refine (Summable.of_nonneg_of_le ?_ ?_ (quad_book_summable hτ)).of_norm
  · intro n; exact norm_nonneg _
  · intro n
    rw [norm_mul, Complex.norm_natCast, eBook_abs hτ]
    have hmono : Real.exp (-Real.pi * (2 * τ.im) * ((4 * (n + 1) : ℕ) : ℝ))
        ≤ Real.exp (-Real.pi * (2 * τ.im) * ((n + 1 : ℕ) : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have h4 : ((4 * (n + 1) : ℕ) : ℝ) = 4 * ((n + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [h4]
      have hpi : 0 < Real.pi * (2 * τ.im) := mul_pos Real.pi_pos (by linarith)
      nlinarith [hpi, Nat.cast_nonneg (α := ℝ) (n + 1)]
    exact mul_le_mul (by exact_mod_cast sigOne_le (n + 1))
      hmono (Real.exp_nonneg _) (by positivity)

def sigOneFiber (N : ℕ) : ℕ := if 4 ∣ N then sigOne (N / 4) else 0

theorem sigmaTilde_add (N : ℕ) :
    sigmaTilde N + 4 * sigOneFiber N = sigOne N := by
  have hsplit : sigOne N
      = (∑ d ∈ Nat.divisors N, (if 4 ∣ d then d else 0)) + sigmaTilde N := by
    have hterm : ∀ d ∈ Nat.divisors N,
        d = (if 4 ∣ d then d else 0) + (if 4 ∣ d then 0 else d) := by
      intro d _
      by_cases hd : 4 ∣ d <;> simp [hd]
    calc sigOne N = ∑ d ∈ Nat.divisors N, d := rfl
      _ = ∑ d ∈ Nat.divisors N,
          ((if 4 ∣ d then d else 0) + (if 4 ∣ d then 0 else d)) :=
          Finset.sum_congr rfl (fun d hd' => hterm d hd')
      _ = (∑ d ∈ Nat.divisors N, (if 4 ∣ d then d else 0))
          + (∑ d ∈ Nat.divisors N, (if 4 ∣ d then 0 else d)) :=
          Finset.sum_add_distrib
      _ = (∑ d ∈ Nat.divisors N, (if 4 ∣ d then d else 0)) + sigmaTilde N :=
          rfl
  unfold sigOneFiber
  by_cases h4 : 4 ∣ N
  · rw [if_pos h4]
    have hA : (∑ d ∈ Nat.divisors N, (if 4 ∣ d then d else 0))
        = 4 * sigOne (N / 4) := by
      have hfilter : (∑ d ∈ Nat.divisors N, (if 4 ∣ d then d else 0))
          = ∑ d ∈ (Nat.divisors N).filter (fun d => 4 ∣ d), d := by
        rw [Finset.sum_filter]
      have hmap : (Nat.divisors N).filter (fun d => 4 ∣ d)
          = (Nat.divisors (N / 4)).image (fun k => 4 * k) := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_image, Nat.mem_divisors]
        constructor
        · rintro ⟨⟨hdv, hN0⟩, hd4⟩
          obtain ⟨m, hm⟩ := hdv
          obtain ⟨k, hk⟩ := hd4
          refine ⟨k, ⟨⟨m, ?_⟩, ?_⟩, hk.symm⟩
          · have hN4 : N = 4 * (k * m) := by rw [hm, hk]; ring
            omega
          · omega
        · rintro ⟨k, ⟨⟨m, hm⟩, hN40⟩, rfl⟩
          have hN : N = 4 * (N / 4) := (Nat.mul_div_cancel' h4).symm
          refine ⟨⟨⟨m, ?_⟩, ?_⟩, dvd_mul_right 4 k⟩
          · rw [hN, hm]; ring
          · omega
      rw [hfilter, hmap, Finset.sum_image]
      · unfold sigOne
        rw [Finset.mul_sum]
      · intro k₁ _ k₂ _ hk
        dsimp only at hk
        omega
    omega
  · rw [if_neg h4, mul_zero, add_zero]
    have hno : ∀ d ∈ Nat.divisors N, ¬ 4 ∣ d := by
      intro d hd' hd4d
      exact h4 (dvd_trans hd4d (Nat.mem_divisors.mp hd').1)
    calc sigmaTilde N = ∑ d ∈ Nat.divisors N, (if 4 ∣ d then 0 else d) := rfl
      _ = ∑ d ∈ Nat.divisors N, d :=
          Finset.sum_congr rfl (fun d hd' => by rw [if_neg (hno d hd')])
      _ = sigOne N := rfl

def g4map (k : ℕ) : ℕ := 4 * k + 3

noncomputable instance g4map_fiber_fintype (m : ℕ) :
    Fintype ↥((g4map ⁻¹' {m} : Set ℕ)) :=
  (Set.Finite.subset (Set.finite_Icc 0 m) (fun k hk => by
    have hkm : g4map k = m := Set.mem_singleton_iff.mp (Set.mem_preimage.mp hk)
    simp only [g4map] at hkm
    exact Set.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)).fintype

theorem sFour_fiber_value {τ : ℂ} (m : ℕ) :
    ∑' k : ↥((g4map ⁻¹' {m} : Set ℕ)),
        ((sigOne ((k : ℕ) + 1) : ℕ) : ℂ) * eBook τ (4 * ((k : ℕ) + 1))
      = ((sigOneFiber (m + 1) : ℕ) : ℂ) * eBook τ (m + 1) := by
  by_cases h4 : 4 ∣ (m + 1)
  · have hdm : 4 * ((m + 1) / 4) = m + 1 := Nat.mul_div_cancel' h4
    have hkeq : ∀ k : ↥((g4map ⁻¹' {m} : Set ℕ)),
        ((k : ℕ) + 1) = (m + 1) / 4 := by
      intro k
      have hk : g4map (k : ℕ) = m :=
        Set.mem_singleton_iff.mp (Set.mem_preimage.mp k.property)
      simp only [g4map] at hk
      omega
    have huniq : Unique ↥((g4map ⁻¹' {m} : Set ℕ)) :=
      { default := ⟨(m + 1) / 4 - 1, by
          simp only [Set.mem_preimage, Set.mem_singleton_iff, g4map]
          omega⟩
        uniq := fun a => Subtype.ext (by
          have ha := hkeq a
          dsimp only
          omega) }
    rw [tsum_fintype, Finset.sum_congr rfl (fun k _ => by rw [hkeq k, hdm]),
      Finset.sum_const, Finset.card_univ, Fintype.card_unique,
      nsmul_eq_mul, Nat.cast_one, one_mul]
    unfold sigOneFiber
    rw [if_pos h4]
  · have hno : ∀ k : ℕ, g4map k = m → False := by
      intro k hk
      simp only [g4map] at hk
      exact h4 ⟨k + 1, by omega⟩
    have hempty : IsEmpty ↥((g4map ⁻¹' {m} : Set ℕ)) :=
      ⟨fun k => hno (k : ℕ) (Set.mem_singleton_iff.mp (Set.mem_preimage.mp k.property))⟩
    rw [tsum_fintype]
    simp [sigOneFiber, h4]

theorem sFour_regroup {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun m : ℕ => ((sigOneFiber (m + 1) : ℕ) : ℂ) * eBook τ (m + 1))
      (∑' k : ℕ, ((sigOne (k + 1) : ℕ) : ℂ) * eBook τ (4 * (k + 1))) := by
  have h := HasSum.tsum_fiberwise (sigOne_book4_summable hτ).hasSum g4map
  convert h using 1
  funext m
  exact (sFour_fiber_value m).symm

theorem eBook_four {τ : ℂ} (N : ℕ) : eBook (4 * τ) N = eBook τ (4 * N) := by
  simp only [eBook]
  congr 1
  push_cast
  ring

theorem eisensteinFace (τ : ℍ) :
    (4 * E2 (fourZ τ) - E2 τ) / 3
      = 1 + 8 * ∑' m : ℕ, (((sigmaTilde (m + 1) : ℕ) : ℂ)
          * eBook ((τ : ℍ) : ℂ) (m + 1)) := by
  have hτim : 0 < (((τ : ℍ) : ℂ)).im := τ.im_pos
  rw [e2_face τ, e2_face (fourZ τ)]
  have hS4eq : ∑' n : ℕ, ((sigOne (n + 1) : ℕ) : ℂ)
      * eBook ((fourZ τ : ℍ) : ℂ) (n + 1)
      = ∑' n : ℕ, ((sigOne (n + 1) : ℕ) : ℂ)
          * eBook ((τ : ℍ) : ℂ) (4 * (n + 1)) := by
    exact tsum_congr (fun n => by rw [fourZ_coe, eBook_four])
  rw [hS4eq]
  have hS₁ := (sigOne_book_summable hτim).hasSum
  have hreg := sFour_regroup hτim
  have hcomb := hS₁.sub (hreg.mul_left 4)
  have hterm : ∀ m : ℕ,
      ((sigOne (m + 1) : ℕ) : ℂ) * eBook ((τ : ℍ) : ℂ) (m + 1)
        - 4 * (((sigOneFiber (m + 1) : ℕ) : ℂ) * eBook ((τ : ℍ) : ℂ) (m + 1))
      = ((sigmaTilde (m + 1) : ℕ) : ℂ) * eBook ((τ : ℍ) : ℂ) (m + 1) := by
    intro m
    have hcast : ((sigmaTilde (m + 1) : ℕ) : ℂ)
        = ((sigOne (m + 1) : ℕ) : ℂ)
          - 4 * ((sigOneFiber (m + 1) : ℕ) : ℂ) := by
      have h := sigmaTilde_add (m + 1)
      have hC : ((sigmaTilde (m + 1) : ℕ) : ℂ) + 4 * ((sigOneFiber (m + 1) : ℕ) : ℂ)
          = ((sigOne (m + 1) : ℕ) : ℂ) := by exact_mod_cast h
      linear_combination hC
    rw [hcast]
    ring
  have hT : HasSum (fun m : ℕ => ((sigmaTilde (m + 1) : ℕ) : ℂ)
        * eBook ((τ : ℍ) : ℂ) (m + 1))
      ((∑' n : ℕ, ((sigOne (n + 1) : ℕ) : ℂ) * eBook ((τ : ℍ) : ℂ) (n + 1))
        - 4 * (∑' k : ℕ, ((sigOne (k + 1) : ℕ) : ℂ)
            * eBook ((τ : ℍ) : ℂ) (4 * (k + 1)))) := by
    convert hcomb using 1
    funext m
    exact (hterm m).symm
  rw [hT.tsum_eq]
  ring

/-- THE CLOSE — R247 M3: Jacobi's four-square identity at the theta face. -/
theorem fourSquareClose (hjc : jacobiCountHyp) (τ : ℍ) :
    jacobiTheta (2 * ((τ : ℍ) : ℂ)) ^ 4
      = (4 * E2 (fourZ τ) - E2 τ) / 3 := by
  have hτim : 0 < (((τ : ℍ) : ℂ)).im := τ.im_pos
  rw [theta_face hjc hτim, ← eisensteinFace τ]

end YangMills.DualBook.FourSquareClose
