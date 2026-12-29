import Mathlib

/-!
# R436 — THE LATTICE WARD-TAKAHASHI STONE (A6 Stone 1, 251st module)

  Baseline: 94135f5 (R435 Tag.lean green, 250/250, 0 warnings, 7/7
  zero-axiom notary). Opens the v1.1.0 arc targeting the A6 Ward
  identity honest seam (Stone 1 of 3).

  1. RUNNING OBJECTS & HELPERS (§0–§1): `wtShift`, `wtBack`, `wtDF`,
     `wtDB`, `wtDiv`, `wtCorr`, and torus reindexing / linearity.
  2. THE STONE'S FACES (§2): `r436_torus_boundaryless`,
     `r436_summation_by_parts`, `r436_push_through`,
     `r436_ward_takahashi`, `r436_stress_ward`.
  3. CERTIFIED WINDOW (§3): `r436_window_conservation`,
     `r436_window_values`, `r436_window_ward`.
-/

namespace WardTakahashi

/-! ## §0 The running objects (self-contained) -/

def wtShift (d n : ℕ) (x : Fin d → ZMod n) (μ : Fin d) : Fin d → ZMod n :=
  fun ν => if ν = μ then x μ + 1 else x ν

def wtBack (d n : ℕ) (x : Fin d → ZMod n) (μ : Fin d) : Fin d → ZMod n :=
  fun ν => if ν = μ then x μ - 1 else x ν

def wtDF (d n : ℕ) (μ : Fin d) (f : (Fin d → ZMod n) → ℝ) :
    (Fin d → ZMod n) → ℝ :=
  fun x => f (wtShift d n x μ) - f x

def wtDB (d n : ℕ) (μ : Fin d) (f : (Fin d → ZMod n) → ℝ) :
    (Fin d → ZMod n) → ℝ :=
  fun x => f x - f (wtBack d n x μ)

def wtDiv (d n : ℕ) [NeZero n] (J : (Fin d → ZMod n) → Fin d → ℝ) :
    (Fin d → ZMod n) → ℝ :=
  fun x => ∑ μ ∈ Finset.univ, wtDF d n μ (fun y => J y μ) x

def wtCorr (d n : ℕ) [NeZero n] (j : (Fin d → ZMod n) → ℝ)
    (O : (Fin d → ZMod n) → ℝ) : (Fin d → ZMod n) → ℝ :=
  fun x => ∑ z ∈ Finset.univ, j (z + x) * O z

/-! ## §1 Private machinery -/

private theorem wtShiftBack (d n : ℕ) (x : Fin d → ZMod n) (μ : Fin d) :
    wtBack d n (wtShift d n x μ) μ = x := by
  funext ν
  by_cases hν : ν = μ
  · subst hν
    simp only [wtBack, wtShift, ↓reduceIte]
    ring
  · simp [wtBack, wtShift, hν]

private theorem wtBackShift (d n : ℕ) (x : Fin d → ZMod n) (μ : Fin d) :
    wtShift d n (wtBack d n x μ) μ = x := by
  funext ν
  by_cases hν : ν = μ
  · subst hν
    simp only [wtBack, wtShift, ↓reduceIte]
    ring
  · simp [wtBack, wtShift, hν]

private theorem wtShiftAdd (d n : ℕ) (z x : Fin d → ZMod n) (μ : Fin d) :
    wtShift d n (z + x) μ = z + wtShift d n x μ := by
  funext ν
  by_cases hν : ν = μ
  · subst hν
    simp only [wtShift, ↓reduceIte, Pi.add_apply]
    ring
  · simp [wtShift, hν, Pi.add_apply]

private theorem wtShift_inj (d n : ℕ) (μ : Fin d) {x y : Fin d → ZMod n}
    (h : wtShift d n x μ = wtShift d n y μ) : x = y := by
  funext ν
  by_cases hν : ν = μ
  · subst hν
    have hν' := congrFun h ν
    simp only [wtShift, ↓reduceIte] at hν'
    linear_combination hν'
  · have hν' := congrFun h ν
    simp [wtShift, hν] at hν'
    exact hν'

private theorem wtSumShift (d n : ℕ) [NeZero n]
    (f : (Fin d → ZMod n) → ℝ) (μ : Fin d) :
    ∑ x ∈ Finset.univ, f (wtShift d n x μ) = ∑ x ∈ Finset.univ, f x := by
  refine Finset.sum_bij (fun x _ => wtShift d n x μ)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => wtShift_inj d n μ h)
    (fun y _ => ⟨wtBack d n y μ, Finset.mem_univ _, wtBackShift d n y μ⟩)
    (fun _ _ => rfl)

private theorem wtCorrAdd (d n : ℕ) [NeZero n] (j₁ j₂ O x) :
    wtCorr d n (fun y => j₁ y + j₂ y) O x
      = wtCorr d n j₁ O x + wtCorr d n j₂ O x := by
  unfold wtCorr
  simp only [add_mul, Finset.sum_add_distrib]

private theorem wtCorrZero (d n : ℕ) [NeZero n] (O x) :
    wtCorr d n (fun _ => (0 : ℝ)) O x = 0 := by
  unfold wtCorr
  simp

private theorem wtCorrFinsum (d n : ℕ) [NeZero n]
    (j : Fin d → (Fin d → ZMod n) → ℝ) (O x) :
    wtCorr d n (fun y => ∑ μ ∈ Finset.univ, j μ y) O x
      = ∑ μ ∈ Finset.univ, wtCorr d n (j μ) O x := by
  unfold wtCorr
  simp only [Finset.sum_mul]
  exact Finset.sum_comm

/-! ## §2 The publics — the stone's faces -/

theorem r436_torus_boundaryless (d n : ℕ) [NeZero n] (μ : Fin d)
    (f : (Fin d → ZMod n) → ℝ) :
    ∑ x ∈ Finset.univ, wtDF d n μ f x = 0 := by
  unfold wtDF
  rw [Finset.sum_sub_distrib, wtSumShift d n f μ]
  ring

theorem r436_summation_by_parts (d n : ℕ) [NeZero n] (μ : Fin d)
    (f g : (Fin d → ZMod n) → ℝ) :
    ∑ x ∈ Finset.univ, wtDF d n μ f x * g x
      = -∑ x ∈ Finset.univ, f x * wtDB d n μ g x := by
  have hexp : ∑ x ∈ Finset.univ, wtDF d n μ f x * g x
      = ∑ x ∈ Finset.univ, (f (wtShift d n x μ) * g x)
        - ∑ x ∈ Finset.univ, (f x * g x) := by
    have hsum : ∑ x ∈ Finset.univ, wtDF d n μ f x * g x
        = ∑ x ∈ Finset.univ, (f (wtShift d n x μ) * g x - f x * g x) :=
      Finset.sum_congr rfl (fun x _ => by simp only [wtDF]; ring)
    rw [hsum, Finset.sum_sub_distrib]
  have hre : ∑ x ∈ Finset.univ, (f (wtShift d n x μ) * g x)
      = ∑ x ∈ Finset.univ, (f x * g (wtBack d n x μ)) := by
    refine Finset.sum_bij (fun x _ => wtShift d n x μ)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => wtShift_inj d n μ h)
      (fun y _ => ⟨wtBack d n y μ, Finset.mem_univ _, wtBackShift d n y μ⟩)
      (fun x _ => by rw [wtShiftBack d n x μ])
  have hdb : ∑ x ∈ Finset.univ, (f x * wtDB d n μ g x)
      = ∑ x ∈ Finset.univ, (f x * g x)
        - ∑ x ∈ Finset.univ, (f x * g (wtBack d n x μ)) := by
    have hsum : ∑ x ∈ Finset.univ, (f x * wtDB d n μ g x)
        = ∑ x ∈ Finset.univ, (f x * g x - f x * g (wtBack d n x μ)) :=
      Finset.sum_congr rfl (fun x _ => by simp only [wtDB]; ring)
    rw [hsum, Finset.sum_sub_distrib]
  rw [hexp, hre, hdb]
  ring

theorem r436_push_through (d n : ℕ) [NeZero n] (μ : Fin d)
    (j : (Fin d → ZMod n) → ℝ) (O : (Fin d → ZMod n) → ℝ)
    (x : Fin d → ZMod n) :
    wtDF d n μ (wtCorr d n j O) x = wtCorr d n (wtDF d n μ j) O x := by
  have h1 : wtCorr d n j O (wtShift d n x μ)
      = wtCorr d n (fun y => wtDF d n μ j y + j y) O x := by
    unfold wtCorr
    refine Finset.sum_congr rfl (fun z _ => ?_)
    have hs : wtShift d n (z + x) μ = z + wtShift d n x μ :=
      wtShiftAdd d n z x μ
    simp only [wtDF]
    rw [hs]
    ring
  have h2 : wtCorr d n (fun y => wtDF d n μ j y + j y) O x
      = wtCorr d n (wtDF d n μ j) O x + wtCorr d n j O x :=
    wtCorrAdd d n (wtDF d n μ j) j O x
  show wtCorr d n j O (wtShift d n x μ) - wtCorr d n j O x
      = wtCorr d n (wtDF d n μ j) O x
  rw [h1, h2]
  ring

theorem r436_ward_takahashi (d n : ℕ) [NeZero n]
    (J : (Fin d → ZMod n) → Fin d → ℝ)
    (hcons : ∀ x, wtDiv d n J x = 0)
    (O : (Fin d → ZMod n) → ℝ) (x : Fin d → ZMod n) :
    ∑ μ ∈ Finset.univ, wtDF d n μ (wtCorr d n (fun y => J y μ) O) x = 0 := by
  have e1 : ∑ μ ∈ Finset.univ, wtDF d n μ (wtCorr d n (fun y => J y μ) O) x
      = ∑ μ ∈ Finset.univ, wtCorr d n (wtDF d n μ (fun z => J z μ)) O x :=
    Finset.sum_congr rfl
      (fun μ _ => r436_push_through d n μ (fun z => J z μ) O x)
  have e2 : ∑ μ ∈ Finset.univ, wtCorr d n (wtDF d n μ (fun z => J z μ)) O x
      = wtCorr d n (fun y => ∑ μ ∈ Finset.univ, wtDF d n μ (fun z => J z μ) y) O x := by
    have h := wtCorrFinsum d n (fun μ y => wtDF d n μ (fun z => J z μ) y) O x
    exact h.symm
  have e3 : (fun y => ∑ μ ∈ Finset.univ, wtDF d n μ (fun z => J z μ) y)
      = fun _ => (0 : ℝ) := by
    funext y
    exact hcons y
  rw [e1, e2, e3, wtCorrZero]

theorem r436_stress_ward (d n : ℕ) [NeZero n]
    (T : (Fin d → ZMod n) → Fin d → Fin d → ℝ)
    (hT : ∀ ν x, ∑ μ ∈ Finset.univ, wtDF d n μ (fun y => T y μ ν) x = 0)
    (O : (Fin d → ZMod n) → ℝ) (ν : Fin d) (x : Fin d → ZMod n) :
    ∑ μ ∈ Finset.univ, wtDF d n μ (wtCorr d n (fun y => T y μ ν) O) x = 0 :=
  r436_ward_takahashi d n (fun y μ' => T y μ' ν) (fun x => hT ν x) O x

/-! ## §3 The certified window instance -/

def wtMk (a b : ZMod 2) : Fin 2 → ZMod 2 :=
  fun ν => if ν = 1 then b else a

private theorem wtMk0 (a b : ZMod 2) : wtMk a b 0 = a := by
  have hne : ¬((0 : Fin 2) = 1) := by decide
  simp [wtMk, hne]

private theorem wtMk1 (a b : ZMod 2) : wtMk a b 1 = b := by
  simp only [wtMk, ↓reduceIte]

private theorem wtZMod2Sum (G : ZMod 2 → ℝ) :
    ∑ a ∈ Finset.univ, G a = G 0 + G 1 := by
  have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have hzu : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by
    apply Finset.ext
    intro a
    rcases hz2 a with rfl | rfl <;> simp
  rw [hzu, Finset.sum_insert (by decide), Finset.sum_singleton]

private theorem wtPairUniv (F : (Fin 2 → ZMod 2) → ℝ) :
    ∑ z ∈ Finset.univ, F z
      = F (wtMk 0 0) + F (wtMk 0 1) + F (wtMk 1 0) + F (wtMk 1 1) := by
  have e1 : ∑ p ∈ (Finset.univ : Finset (ZMod 2 × ZMod 2)), F (wtMk p.1 p.2)
      = ∑ z ∈ Finset.univ, F z := by
    refine Finset.sum_bij (fun p _ => wtMk p.1 p.2)
      (fun _ _ => Finset.mem_univ _)
      (fun p₁ _ p₂ _ h => ?_)
      (fun z _ => ⟨(z 0, z 1), Finset.mem_univ _, ?_⟩)
      (fun _ _ => rfl)
    · have h0 := congrFun h 0
      have h1 := congrFun h 1
      rw [wtMk0, wtMk0] at h0
      rw [wtMk1, wtMk1] at h1
      rw [Prod.ext_iff]
      exact ⟨h0, h1⟩
    · funext ν
      match ν with
      | ⟨0, _⟩ => exact wtMk0 (z 0) (z 1)
      | ⟨1, _⟩ => exact wtMk1 (z 0) (z 1)
  have hup : (Finset.univ : Finset (ZMod 2 × ZMod 2))
      = Finset.univ ×ˢ Finset.univ := by
    apply Finset.ext
    intro p
    simp
  rw [← e1, hup, Finset.sum_product]
  show ∑ a ∈ Finset.univ, ∑ b ∈ Finset.univ, F (wtMk a b)
      = F (wtMk 0 0) + F (wtMk 0 1) + F (wtMk 1 0) + F (wtMk 1 1)
  rw [wtZMod2Sum (fun a => ∑ b ∈ Finset.univ, F (wtMk a b)),
      wtZMod2Sum (fun b => F (wtMk 0 b)),
      wtZMod2Sum (fun b => F (wtMk 1 b))]
  ring

def wtWinJ : (Fin 2 → ZMod 2) → Fin 2 → ℝ :=
  fun x μ => if μ = 0 then (if x 1 = 0 then 3 else 1) else 0

def wtWinO : (Fin 2 → ZMod 2) → ℝ :=
  fun z => if z 0 = 0 ∧ z 1 = 0 then 7 else 1

theorem r436_window_conservation (x : Fin 2 → ZMod 2) :
    wtDiv 2 2 wtWinJ x = 0 := by
  have hne10 : ¬((1 : Fin 2) = 0) := by decide
  have hs : wtShift 2 2 x 0 1 = x 1 := by
    simp [wtShift, hne10]
  have h0 : wtDF 2 2 0 (fun y => wtWinJ y 0) x = 0 := by
    simp only [wtDF, wtWinJ, ↓reduceIte]
    rw [hs]
    ring
  have h1 : wtDF 2 2 1 (fun y => wtWinJ y 1) x = 0 := by
    simp [wtDF, wtWinJ, hne10]
  unfold wtDiv
  rw [Fin.sum_univ_two]
  show wtDF 2 2 0 (fun y => wtWinJ y 0) x
      + wtDF 2 2 1 (fun y => wtWinJ y 1) x = 0
  rw [h0, h1]
  ring

theorem r436_window_values :
    wtCorr 2 2 (fun y => wtWinJ y 0) wtWinO (wtMk 0 0) = 26
      ∧ wtCorr 2 2 (fun y => wtWinJ y 0) wtWinO (wtMk 0 1) = 14 := by
  have hz10 : ¬((1 : ZMod 2) = 0) := by decide
  have hz11 : ((1 : ZMod 2) + 1) = 0 := by decide
  constructor
  · unfold wtCorr
    rw [wtPairUniv]
    simp [wtWinJ, wtWinO, wtMk0, wtMk1, Pi.add_apply, add_zero, hz10]
    norm_num
  · unfold wtCorr
    rw [wtPairUniv]
    simp [wtWinJ, wtWinO, wtMk0, wtMk1, Pi.add_apply, hz10, hz11]
    norm_num

theorem r436_window_ward (x : Fin 2 → ZMod 2) :
    ∑ μ ∈ Finset.univ,
      wtDF 2 2 μ (wtCorr 2 2 (fun y => wtWinJ y μ) wtWinO) x = 0 :=
  r436_ward_takahashi 2 2 wtWinJ r436_window_conservation wtWinO x

end WardTakahashi
