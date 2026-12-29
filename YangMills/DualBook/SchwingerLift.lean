import Mathlib

open scoped Topology

/-!
# R437 — THE SCHWINGER-BOOK LIFT (A6 Stone 2, 252nd module)

  Baseline: aeb8c4d (R436 WardTakahashi.lean green, 248/248 FullComposite,
  251st module, 0 warnings, 8/8 notary clean). Stone 2 of 3 in the v1.1.0
  A6 Ward identity arc.

  1. RUNNING OBJECTS & HELPERS (§0–§1): `slShift`, `slDF`, `slDiv`, `slBook`,
     moment factoring, and the finite-sum pointwise-limit ladder.
  2. BOOK FACES (§2): `r437_reflection_positivity`, `r437_contact_bound`,
     `r437_cluster_bound`.
  3. CONTINUUM-LIMIT LIFTS (§3): `r437_rp_lift`, `r437_ward_limit`,
     `r437_bound_lift`, `r437_continuum_ward`.
  4. CERTIFIED WINDOW (§4–§6): `r437_window_conservation`,
     `r437_window_profile`, `r437_window_values`, `r437_window_book_values`,
     `r437_window_rp`, `r437_window_cluster`, `r437_window_ward`.
-/

namespace SchwingerLift

/-! ## §0 The running objects (self-contained) -/

def slShift (d n : ℕ) (x : Fin d → ZMod n) (μ : Fin d) : Fin d → ZMod n :=
  fun ν => if ν = μ then x μ + 1 else x ν

def slDF (d n : ℕ) (μ : Fin d) (f : (Fin d → ZMod n) → ℝ) :
    (Fin d → ZMod n) → ℝ :=
  fun x => f (slShift d n x μ) - f x

def slDiv (d n : ℕ) [NeZero n] (J : (Fin d → ZMod n) → Fin d → ℝ) :
    (Fin d → ZMod n) → ℝ :=
  fun x => ∑ μ ∈ Finset.univ, slDF d n μ (fun y => J y μ) x

def slBook (N : ℕ) (d rho : Fin N → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ, d i * rho i ^ k

/-! ## §1 Private machinery -/

private theorem sl_pow_le {x y : ℝ} (hxy : x ≤ y) (hx : 0 ≤ x) (k : ℕ) :
    x ^ k ≤ y ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hy : (0 : ℝ) ≤ y := le_trans hx hxy
      have hstep : x ^ k * x ≤ y ^ k * y :=
        mul_le_mul ih hxy hx (pow_nonneg hy k)
      rw [pow_succ, pow_succ]
      exact hstep

private theorem sl_pow_le_one {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (k : ℕ) :
    x ^ k ≤ 1 := by
  have h := sl_pow_le hx1 hx k
  rwa [one_pow] at h

private theorem sl_moment_factoring (m rho : ℝ) (a : ℕ → ℝ) (N : ℕ) :
    ∑ p ∈ Finset.range N, ∑ q ∈ Finset.range N,
        m * (a p * rho ^ p) * (a q * rho ^ q)
    = m * ((∑ p ∈ Finset.range N, a p * rho ^ p)
        * (∑ q ∈ Finset.range N, a q * rho ^ q)) := by
  rw [Finset.sum_mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  ring

private theorem sl_sum_tendsto {ι : Type*} [DecidableEq ι] :
    ∀ (s : Finset ι) (f : ℕ → ι → ℝ) (g : ι → ℝ),
      (∀ i ∈ s, Filter.Tendsto (fun n => f n i) Filter.atTop (𝓝 (g i))) →
      Filter.Tendsto (fun n => ∑ i ∈ s, f n i) Filter.atTop
        (𝓝 (∑ i ∈ s, g i)) := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
      intro f g _
      simp only [Finset.sum_empty]
      exact tendsto_const_nhds
  | insert x s hxs ih =>
      intro f g h
      have hx : Filter.Tendsto (fun n => f n x) Filter.atTop (𝓝 (g x)) :=
        h x (Finset.mem_insert_self x s)
      have hrest : ∀ i ∈ s, Filter.Tendsto (fun n => f n i) Filter.atTop
          (𝓝 (g i)) := fun i hi => h i (Finset.mem_insert_of_mem hi)
      have hsum := ih f g hrest
      simp only [Finset.sum_insert hxs]
      exact hx.add hsum

/-! ## §2 The book's faces (the OS axioms, algebraic) -/

theorem r437_reflection_positivity (N M : ℕ) (d rho : Fin N → ℝ)
    (hd : ∀ i, 0 ≤ d i) (a : ℕ → ℝ) :
    (0 : ℝ) ≤ ∑ p ∈ Finset.range M, ∑ q ∈ Finset.range M,
      a p * a q * slBook N d rho (p + q) := by
  have hterm : ∀ p ∈ Finset.range M, ∀ q ∈ Finset.range M,
      a p * a q * slBook N d rho (p + q)
        = ∑ i ∈ Finset.univ,
            d i * (a p * rho i ^ p) * (a q * rho i ^ q) := by
    intro p _ q _
    unfold slBook
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_add]
    ring
  have hEq : (∑ p ∈ Finset.range M, ∑ q ∈ Finset.range M,
        a p * a q * slBook N d rho (p + q))
      = ∑ i ∈ Finset.univ, d i
          * ((∑ p ∈ Finset.range M, a p * rho i ^ p)
              * (∑ q ∈ Finset.range M, a q * rho i ^ q)) := by
    rw [Finset.sum_congr rfl (fun p hp =>
      Finset.sum_congr rfl (fun q hq => hterm p hp q hq))]
    rw [Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun i _ =>
      sl_moment_factoring (d i) (rho i) a M)]
  rw [hEq]
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (hd i) (mul_self_nonneg _)

theorem r437_contact_bound (N : ℕ) (d rho : Fin N → ℝ) (k : ℕ)
    (hd : ∀ i, 0 ≤ d i) (hr : ∀ i, 0 ≤ rho i) (hr1 : ∀ i, rho i ≤ 1) :
    slBook N d rho k ≤ slBook N d rho 0 := by
  have hA : slBook N d rho k ≤ ∑ i ∈ Finset.univ, d i * 1 := by
    unfold slBook
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (sl_pow_le_one (hr i) (hr1 i) k) (hd i)
  have hzero : ∑ i ∈ Finset.univ, d i * 1 = slBook N d rho 0 := by
    unfold slBook
    simp only [pow_zero, mul_one]
  linarith [hA, hzero]

theorem r437_cluster_bound (N : ℕ) (d rho : Fin N → ℝ) (k : ℕ) (rhoMax : ℝ)
    (hd : ∀ i, 0 ≤ d i) (hr : ∀ i, 0 ≤ rho i) (hrD : ∀ i, rho i ≤ rhoMax) :
    slBook N d rho k ≤ rhoMax ^ k * slBook N d rho 0 := by
  have hA : slBook N d rho k ≤ ∑ i ∈ Finset.univ, d i * rhoMax ^ k := by
    unfold slBook
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (sl_pow_le (hrD i) (hr i) k) (hd i)
  have hC : ∑ i ∈ Finset.univ, d i * rhoMax ^ k
      = rhoMax ^ k * slBook N d rho 0 := by
    unfold slBook
    simp only [pow_zero, mul_one]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _
  linarith [hA, hC]

/-! ## §3 The lift — the continuum-limit faces -/

theorem r437_rp_lift (M : ℕ) (S : ℕ → ℕ → ℝ) (S' : ℕ → ℝ) (a : ℕ → ℝ)
    (hRP : ∀ n, (0 : ℝ) ≤ ∑ p ∈ Finset.range M, ∑ q ∈ Finset.range M,
      a p * a q * S n (p + q))
    (hConv : ∀ k, Filter.Tendsto (fun n => S n k) Filter.atTop
      (𝓝 (S' k))) :
    (0 : ℝ) ≤ ∑ p ∈ Finset.range M, ∑ q ∈ Finset.range M,
      a p * a q * S' (p + q) := by
  have key : Filter.Tendsto
      (fun n => ∑ p ∈ Finset.range M, ∑ q ∈ Finset.range M,
        a p * a q * S n (p + q)) Filter.atTop
      (𝓝 (∑ p ∈ Finset.range M, ∑ q ∈ Finset.range M,
        a p * a q * S' (p + q))) := by
    refine sl_sum_tendsto (Finset.range M)
      (fun n p => ∑ q ∈ Finset.range M, a p * a q * S n (p + q))
      (fun p => ∑ q ∈ Finset.range M, a p * a q * S' (p + q))
      (fun p _ => by
        refine sl_sum_tendsto (Finset.range M)
          (fun n q => a p * a q * S n (p + q))
          (fun q => a p * a q * S' (p + q))
          (fun q _ => by
            have hfun : (fun n => a p * a q * S n (p + q))
                = fun n => S n (p + q) * (a p * a q) := by
              funext n; ring
            have hlim : (a p * a q * S' (p + q))
                = S' (p + q) * (a p * a q) := by ring
            rw [hfun, hlim]
            exact (hConv (p + q)).mul tendsto_const_nhds))
  have hn : Filter.Tendsto
      (fun n => -(∑ p ∈ Finset.range M, ∑ q ∈ Finset.range M,
        a p * a q * S n (p + q))) Filter.atTop
      (𝓝 (-(∑ p ∈ Finset.range M, ∑ q ∈ Finset.range M,
        a p * a q * S' (p + q)))) := key.neg
  have h1 := le_of_tendsto hn
    (Filter.Eventually.of_forall (fun n => neg_nonpos.mpr (hRP n)))
  linarith

theorem r437_ward_limit (d n : ℕ) (C : ℕ → (Fin d → ZMod n) → Fin d → ℝ)
    (C' : (Fin d → ZMod n) → Fin d → ℝ)
    (hWard : ∀ m x, ∑ μ ∈ Finset.univ, slDF d n μ (fun y => C m y μ) x = 0)
    (hConv : ∀ μ x, Filter.Tendsto (fun m => C m x μ) Filter.atTop
      (𝓝 (C' x μ)))
    (x : Fin d → ZMod n) :
    ∑ μ ∈ Finset.univ, slDF d n μ (fun y => C' y μ) x = 0 := by
  have key : Filter.Tendsto
      (fun m => ∑ μ ∈ Finset.univ, slDF d n μ (fun y => C m y μ) x)
      Filter.atTop
      (𝓝 (∑ μ ∈ Finset.univ, slDF d n μ (fun y => C' y μ) x)) :=
    sl_sum_tendsto (Finset.univ : Finset (Fin d))
      (fun m μ => slDF d n μ (fun y => C m y μ) x)
      (fun μ => slDF d n μ (fun y => C' y μ) x)
      (fun μ _ => by
        unfold slDF
        exact (hConv μ (slShift d n x μ)).sub (hConv μ x))
  have hz : (fun m => ∑ μ ∈ Finset.univ, slDF d n μ (fun y => C m y μ) x)
      = fun _ => (0 : ℝ) := by
    funext m; exact hWard m x
  rw [hz] at key
  have h1 := le_of_tendsto key
    (Filter.Eventually.of_forall (fun _ => le_refl (0 : ℝ)))
  have h2 := le_of_tendsto key.neg
    (Filter.Eventually.of_forall (fun _ => neg_nonpos.mpr (le_refl (0 : ℝ))))
  have h3 : (0 : ℝ) ≤
      ∑ μ ∈ Finset.univ, slDF d n μ (fun y => C' y μ) x :=
    neg_nonpos.mp h2
  exact le_antisymm h1 h3

theorem r437_bound_lift (k : ℕ) (S : ℕ → ℕ → ℝ) (S' : ℕ → ℝ) (b : ℝ)
    (hB : ∀ m, |S m k| ≤ b)
    (hConv : Filter.Tendsto (fun m => S m k) Filter.atTop
      (𝓝 (S' k))) :
    |S' k| ≤ b := by
  have h1 : S' k ≤ b :=
    le_of_tendsto hConv
      (Filter.Eventually.of_forall (fun m => (abs_le.mp (hB m)).2))
  have h2 : -b ≤ S' k := by
    have hn : Filter.Tendsto (fun m => -(S m k)) Filter.atTop
        (𝓝 (-(S' k))) := hConv.neg
    have h3 := le_of_tendsto hn
      (Filter.Eventually.of_forall (fun m => by
        have h4 := (abs_le.mp (hB m)).1
        linarith))
    linarith
  exact abs_le.mpr ⟨h2, h1⟩

theorem r437_continuum_ward (d n : ℕ) (B : ℝ)
    (C : ℕ → (Fin d → ZMod n) → Fin d → ℝ)
    (C' : (Fin d → ZMod n) → Fin d → ℝ)
    (hWard : ∀ m x, ∑ μ ∈ Finset.univ, slDF d n μ (fun y => C m y μ) x = 0)
    (hB : ∀ m x μ, |C m x μ| ≤ B)
    (hConv : ∀ μ x, Filter.Tendsto (fun m => C m x μ) Filter.atTop
      (𝓝 (C' x μ)))
    (x : Fin d → ZMod n) :
    ∑ μ ∈ Finset.univ, slDF d n μ (fun y => C' y μ) x = 0
      ∧ ∀ μ, |C' x μ| ≤ B := by
  refine ⟨r437_ward_limit d n C C' hWard hConv x, ?_⟩
  intro μ
  exact r437_bound_lift 0 (fun m _ => C m x μ) (fun _ => C' x μ) B
    (fun m => hB m x μ) (hConv μ x)

/-! ## §4 The certified window instance (machine-exact) -/

def slWinMk (a b : ZMod 2) : Fin 2 → ZMod 2 :=
  fun ν => if ν = 1 then b else a

private theorem slWinMk0 (a b : ZMod 2) : slWinMk a b 0 = a := by
  have hne : ¬((0 : Fin 2) = 1) := by decide
  simp [slWinMk, hne]

private theorem slWinMk1 (a b : ZMod 2) : slWinMk a b 1 = b := by
  simp [slWinMk]

private theorem slWinZMod2Sum (G : ZMod 2 → ℝ) :
    ∑ a ∈ Finset.univ, G a = G 0 + G 1 := by
  have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have hzu : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by
    apply Finset.ext
    intro a
    rcases hz2 a with rfl | rfl <;> simp
  rw [hzu, Finset.sum_insert (by decide), Finset.sum_singleton]

private theorem slWinPairUniv (F : (Fin 2 → ZMod 2) → ℝ) :
    ∑ z ∈ Finset.univ, F z
      = F (slWinMk 0 0) + F (slWinMk 0 1)
        + F (slWinMk 1 0) + F (slWinMk 1 1) := by
  have e1 : ∑ p ∈ (Finset.univ : Finset (ZMod 2 × ZMod 2)), F (slWinMk p.1 p.2)
      = ∑ z ∈ Finset.univ, F z := by
    refine Finset.sum_bij (fun p _ => slWinMk p.1 p.2)
      (fun _ _ => Finset.mem_univ _)
      (fun p₁ _ p₂ _ h => ?_)
      (fun z _ => ⟨(z 0, z 1), Finset.mem_univ _, ?_⟩)
      (fun _ _ => rfl)
    · have h0 := congrFun h 0
      have h1 := congrFun h 1
      rw [slWinMk0, slWinMk0] at h0
      rw [slWinMk1, slWinMk1] at h1
      rw [Prod.ext_iff]
      exact ⟨h0, h1⟩
    · funext ν
      match ν with
      | ⟨0, _⟩ => exact slWinMk0 (z 0) (z 1)
      | ⟨1, _⟩ => exact slWinMk1 (z 0) (z 1)
  have hup : (Finset.univ : Finset (ZMod 2 × ZMod 2))
      = Finset.univ ×ˢ Finset.univ := by
    apply Finset.ext
    intro p
    simp
  rw [← e1, hup, Finset.sum_product]
  show ∑ a ∈ Finset.univ, ∑ b ∈ Finset.univ, F (slWinMk a b)
      = F (slWinMk 0 0) + F (slWinMk 0 1)
        + F (slWinMk 1 0) + F (slWinMk 1 1)
  rw [slWinZMod2Sum (fun a => ∑ b ∈ Finset.univ, F (slWinMk a b)),
      slWinZMod2Sum (fun b => F (slWinMk 0 b)),
      slWinZMod2Sum (fun b => F (slWinMk 1 b))]
  ring

def slWinJ : (Fin 2 → ZMod 2) → Fin 2 → ℝ :=
  fun x μ => if μ = 0 then (if x 1 = 0 then 3 else 1) else 0

def slWinO : (Fin 2 → ZMod 2) → ℝ :=
  fun z => if z 0 = 0 ∧ z 1 = 0 then 7 else 1

def slCorr (d n : ℕ) [NeZero n] (j : (Fin d → ZMod n) → ℝ)
    (O : (Fin d → ZMod n) → ℝ) : (Fin d → ZMod n) → ℝ :=
  fun x => ∑ z ∈ Finset.univ, j (z + x) * O z

theorem r437_window_conservation (x : Fin 2 → ZMod 2) :
    slDiv 2 2 slWinJ x = 0 := by
  have hne10 : ¬((1 : Fin 2) = 0) := by decide
  have hs : slShift 2 2 x 0 1 = x 1 := by
    simp [slShift, hne10]
  have h0 : slDF 2 2 0 (fun y => slWinJ y 0) x = 0 := by
    simp only [slDF, slWinJ, ↓reduceIte]
    rw [hs]
    ring
  have h1 : slDF 2 2 1 (fun y => slWinJ y 1) x = 0 := by
    simp [slDF, slWinJ, hne10]
  unfold slDiv
  rw [Fin.sum_univ_two]
  show slDF 2 2 0 (fun y => slWinJ y 0) x
      + slDF 2 2 1 (fun y => slWinJ y 1) x = 0
  rw [h0, h1]
  ring

theorem r437_window_profile (x : Fin 2 → ZMod 2) :
    slCorr 2 2 (fun y => slWinJ y 0) slWinO x
      = if x 1 = 0 then 26 else 14 := by
  have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have hz10 : ¬((1 : ZMod 2) = 0) := by decide
  have hz11 : ((1 : ZMod 2) + 1) = 0 := by decide
  rcases hz2 (x 1) with hxe | hxe
  · unfold slCorr
    rw [slWinPairUniv]
    simp [slWinJ, slWinO, slWinMk0, slWinMk1, Pi.add_apply, hxe, hz10]
    norm_num
  · unfold slCorr
    rw [slWinPairUniv]
    simp [slWinJ, slWinO, slWinMk0, slWinMk1, Pi.add_apply, hxe, hz10, hz11]
    norm_num

theorem r437_window_values :
    slCorr 2 2 (fun y => slWinJ y 0) slWinO (slWinMk 0 0) = 26
      ∧ slCorr 2 2 (fun y => slWinJ y 0) slWinO (slWinMk 0 1) = 14 := by
  have hz10 : ¬((1 : ZMod 2) = 0) := by decide
  constructor
  · rw [r437_window_profile (slWinMk 0 0), slWinMk1]
    simp
  · rw [r437_window_profile (slWinMk 0 1), slWinMk1]
    simp [hz10]

/-! ## §5 The window's book — the rational two-constituent witness -/

noncomputable def slWinD : Fin 2 → ℝ :=
  fun i => if i = 0 then 1/4 else 1/8

noncomputable def slWinR : Fin 2 → ℝ :=
  fun i => if i = 0 then 1/2 else 1/4

def slWinA : ℕ → ℝ :=
  fun k => if k = 0 then 1 else -1

theorem r437_window_book_values :
    slBook 2 slWinD slWinR 0 = 3/8 ∧ slBook 2 slWinD slWinR 1 = 5/32
      ∧ slBook 2 slWinD slWinR 2 = 9/128
      ∧ slBook 2 slWinD slWinR 3 = 17/512 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (unfold slBook slWinD slWinR; rw [Fin.sum_univ_two]; simp; norm_num)

theorem r437_window_rp :
    (0 : ℝ) < ∑ p ∈ Finset.range 2, ∑ q ∈ Finset.range 2,
      slWinA p * slWinA q * slBook 2 slWinD slWinR (p + q) := by
  have hA0 : slWinA 0 = 1 := by simp [slWinA]
  have hA1 : slWinA 1 = -1 := by simp [slWinA]
  obtain ⟨hS0, hS1, hS2, _⟩ := r437_window_book_values
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [hA0, hA1]
  norm_num
  rw [hS0, hS1, hS2]
  norm_num

theorem r437_window_cluster :
    slBook 2 slWinD slWinR 1 ≤ (1/2)^1 * (3/8)
      ∧ slBook 2 slWinD slWinR 2 ≤ (1/2)^2 * (3/8)
      ∧ slBook 2 slWinD slWinR 3 ≤ (1/2)^3 * (3/8) := by
  have hd : ∀ i : Fin 2, 0 ≤ slWinD i := by
    intro i; fin_cases i <;> simp [slWinD]
  have hr : ∀ i : Fin 2, 0 ≤ slWinR i := by
    intro i; fin_cases i <;> simp [slWinR]
  have hrD : ∀ i : Fin 2, slWinR i ≤ (1/2) := by
    intro i; fin_cases i
    · simp [slWinR]
    · simp [slWinR]; norm_num
  obtain ⟨hS0, _, _, _⟩ := r437_window_book_values
  have cl1 := r437_cluster_bound 2 slWinD slWinR 1 (1/2) hd hr hrD
  have cl2 := r437_cluster_bound 2 slWinD slWinR 2 (1/2) hd hr hrD
  have cl3 := r437_cluster_bound 2 slWinD slWinR 3 (1/2) hd hr hrD
  rw [hS0] at cl1 cl2 cl3
  exact ⟨cl1, cl2, cl3⟩

/-! ## §6 The window Ward lift — the capstone applied, machine-exact -/

private theorem slWinCorrShift0 (x : Fin 2 → ZMod 2) :
    slCorr 2 2 (fun y => slWinJ y 0) slWinO (slShift 2 2 x 0)
      = slCorr 2 2 (fun y => slWinJ y 0) slWinO x := by
  unfold slCorr
  apply Finset.sum_congr rfl
  intro z _
  have hne10 : ¬((1 : Fin 2) = 0) := by decide
  have hs : slShift 2 2 x 0 1 = x 1 := by
    simp [slShift, hne10]
  have h1 : (z + slShift 2 2 x 0) 1 = (z + x) 1 := by
    simp only [hs, Pi.add_apply]
  simp only [slWinJ, h1]

private theorem slWinCorr1Zero (y : Fin 2 → ZMod 2) :
    slCorr 2 2 (fun z => slWinJ z 1) slWinO y = 0 := by
  unfold slCorr slWinJ
  simp

theorem r437_window_ward (x : Fin 2 → ZMod 2) :
    ∑ μ ∈ Finset.univ,
        slDF 2 2 μ (fun y => slCorr 2 2 (fun z => slWinJ z μ) slWinO y) x = 0
      ∧ ∀ μ, |slCorr 2 2 (fun z => slWinJ z μ) slWinO x| ≤ 26 := by
  have hW : ∀ (m : ℕ) y, ∑ μ ∈ Finset.univ,
      slDF 2 2 μ (fun w => slCorr 2 2 (fun z => slWinJ z μ) slWinO w) y = 0 := by
    intro _ y
    rw [Fin.sum_univ_two]
    have e0 : slDF 2 2 0
        (fun w => slCorr 2 2 (fun z => slWinJ z 0) slWinO w) y = 0 := by
      unfold slDF
      dsimp only
      rw [slWinCorrShift0 y]
      ring
    have e1 : slDF 2 2 1
        (fun w => slCorr 2 2 (fun z => slWinJ z 1) slWinO w) y = 0 := by
      unfold slDF
      dsimp only
      rw [slWinCorr1Zero (slShift 2 2 y 1), slWinCorr1Zero y]
      ring
    rw [e0, e1]
    ring
  have hB : ∀ (m : ℕ) y μ,
      |slCorr 2 2 (fun z => slWinJ z μ) slWinO y| ≤ 26 := by
    intro _ y μ
    fin_cases μ
    · change |slCorr 2 2 (fun z => slWinJ z 0) slWinO y| ≤ 26
      have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      rw [r437_window_profile y]
      rcases hz2 (y 1) with hy | hy
      · rw [hy]; simp
      · rw [hy]; simp; norm_num
    · change |slCorr 2 2 (fun z => slWinJ z 1) slWinO y| ≤ 26
      rw [slWinCorr1Zero y]
      norm_num
  have hConv : ∀ μ y, Filter.Tendsto
      (fun _ : ℕ => slCorr 2 2 (fun z => slWinJ z μ) slWinO y) Filter.atTop
      (𝓝 (slCorr 2 2 (fun z => slWinJ z μ) slWinO y)) :=
    fun _ _ => tendsto_const_nhds
  exact r437_continuum_ward 2 2 26
    (fun _ y μ => slCorr 2 2 (fun z => slWinJ z μ) slWinO y)
    (fun y μ => slCorr 2 2 (fun z => slWinJ z μ) slWinO y)
    hW hB hConv x

end SchwingerLift
