/-
  R327 — THE TIME-SLICE FACTORIZATION (the transfer-matrix skeleton).

  The transfer-matrix stone of Phase 4, in its most irreducible form. The
  periodic hypercube `Fin 4 → ZMod L` carries a distinguished time direction
  (the fourth coordinate); the nonabelian Wilson action of R325 splits
  EXACTLY over the time slices: `action = ∑ t, sliceAction t`.

  Standing caveats (next stones): OS reflection positivity is NOT claimed
  whole — the reflection invariance of the action under the time reflection
  and the Wilson slice kernel's Gram representation (the character
  expansion of the compact group) are the carded R328 seams; the
  infinite-volume limit remains a standing caveat, as since R324.
-/

import YangMills.DualBook.UnitaryOrbit

noncomputable section
namespace TransferMatrix
open NonabelianWilson UnitaryOrbit

/-! ### The time coordinate and the slice decomposition of sites -/

/-- The site lift: `sl y t` is the site with spatial coordinates `y` and time
coordinate `t` (the fourth direction, the last index). -/
private def sl {L : ℕ} (y : Fin 3 → ZMod L) (a : ZMod L) : Fin 4 → ZMod L :=
  fun k => if h : k = Fin.last 3 then a
    else y ⟨k.val, by
      have hk := k.isLt
      have h3 : k.val ≠ 3 :=
        fun hv => h (Fin.ext (hv.trans (Fin.val_last (n := 3)).symm))
      omega⟩

/-- The lift reads back the time coordinate. -/
private theorem sl_last {L : ℕ} (y : Fin 3 → ZMod L) (a : ZMod L) :
    sl y a (Fin.last 3) = a := by
  simp [sl]

/-- The lift reads back a spatial coordinate. -/
private theorem sl_castSucc {L : ℕ} (y : Fin 3 → ZMod L) (a : ZMod L) (i : Fin 3) :
    sl y a (Fin.castSucc i) = y i := by
  have hne : (Fin.castSucc i : Fin 4) ≠ Fin.last 3 := by
    intro h
    have h3 : (Fin.castSucc i : Fin 4).val = (Fin.last 3).val := congrArg Fin.val h
    rw [Fin.val_castSucc, Fin.val_last] at h3
    have hi := i.isLt
    omega
  unfold sl
  split_ifs with h
  · exact absurd h hne
  · congr 1

/-- Every site is the lift of its own spatial part and time coordinate. -/
private theorem sl_eq {L : ℕ} (x : Fin 4 → ZMod L) :
    sl (fun i => x (Fin.castSucc i)) (x (Fin.last 3)) = x := by
  funext k
  by_cases hk : k = Fin.last 3
  · rw [hk, sl_last]
  · unfold sl
    split_ifs
    congr 1

/-- THE FIBER SUM: summing over all sites is summing over every time slice
and, inside it, over every spatial site. -/
private theorem sum_time_fiber {L : ℕ} [NeZero L] (g : (Fin 4 → ZMod L) → ℝ) :
    ∑ x : Fin 4 → ZMod L, g x
      = ∑ t : ZMod L, ∑ y : Fin 3 → ZMod L, g (sl y t) := by
  rw [← Fintype.sum_prod_type (f := fun p : ZMod L × (Fin 3 → ZMod L) => g (sl p.2 p.1))]
  let e : (Fin 4 → ZMod L) ≃ ZMod L × (Fin 3 → ZMod L) :=
    { toFun := fun x => (x (Fin.last 3), fun i => x (Fin.castSucc i))
      invFun := fun p => sl p.2 p.1
      left_inv := fun x => sl_eq x
      right_inv := fun p => Prod.ext (sl_last p.2 p.1) (funext fun i => sl_castSucc p.2 p.1 i) }
  refine Fintype.sum_equiv e _ _ (fun x => ?_)
  change g x = g (sl (fun i => x (Fin.castSucc i)) (x (Fin.last 3)))
  rw [sl_eq x]

/-! ### The slice action -/

/-- The slice term at time `t`: the plane sum over the sites of slice `t`. -/
def sliceTerm {L : ℕ} [NeZero L] {N : ℕ}
    (U Uinv : (Fin 4 → ZMod L) → Fin 4 → Matrix (Fin N) (Fin N) ℂ) (t : ZMod L) : ℝ :=
  ∑ y : Fin 3 → ZMod L, ∑ p ∈ planes,
    ((Fintype.card (Fin N) : ℝ) - (plaq U Uinv (sl y t) p.1 p.2).trace.re)

/-- The slice action: `β` times the slice term. -/
def sliceAction {L : ℕ} [NeZero L] {N : ℕ}
    (U Uinv : (Fin 4 → ZMod L) → Fin 4 → Matrix (Fin N) (Fin N) ℂ)
    (β : ℝ) (t : ZMod L) : ℝ :=
  β * sliceTerm U Uinv t

/-! ### The exact time-slice factorization -/

/-- THE TIME-SLICE FACTORIZATION: the nonabelian Wilson action of the
periodic hypercube is an exact sum of slice actions. -/
theorem r327_action_slice_sum {L : ℕ} [NeZero L] {N : ℕ}
    (U Uinv : (Fin 4 → ZMod L) → Fin 4 → Matrix (Fin N) (Fin N) ℂ) (β : ℝ) :
    action U Uinv β = ∑ t : ZMod L, sliceAction U Uinv β t := by
  simp only [action, sliceAction, sliceTerm]
  have hf : ∑ x : Fin 4 → ZMod L, ∑ p ∈ planes,
      ((Fintype.card (Fin N) : ℝ) - (plaq U Uinv x p.1 p.2).trace.re)
      = ∑ t : ZMod L, ∑ y : Fin 3 → ZMod L, ∑ p ∈ planes,
      ((Fintype.card (Fin N) : ℝ) - (plaq U Uinv (sl y t) p.1 p.2).trace.re) :=
    sum_time_fiber _
  rw [hf, ← Finset.mul_sum]

/-! ### Slice kernel positivity (R326-powered) -/

/-- Every slice term is nonnegative for unitary links. -/
theorem r327_sliceTerm_nonneg {L : ℕ} [NeZero L] {N : ℕ}
    {U Uinv : (Fin 4 → ZMod L) → Fin 4 → Matrix (Fin N) (Fin N) ℂ}
    (hU : ∀ (x : Fin 4 → ZMod L) (μ : Fin 4), U x μ * (U x μ).conjTranspose = 1)
    (hUi : ∀ (x : Fin 4 → ZMod L) (μ : Fin 4), Uinv x μ * (Uinv x μ).conjTranspose = 1)
    (t : ZMod L) : 0 ≤ sliceTerm U Uinv t := by
  have hterm : ∀ (x : Fin 4 → ZMod L) (p : Fin 4 × Fin 4),
      (0 : ℝ) ≤ (Fintype.card (Fin N) : ℝ) - (plaq U Uinv x p.1 p.2).trace.re := fun x p =>
    sub_nonneg.mpr (r326_trace_re_le_card _ (r326_plaq_unitary hU hUi x p.1 p.2))
  simp only [sliceTerm]
  exact Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun p _ => hterm (sl y t) p

/-- The slice action is nonnegative for `β ≥ 0` and unitary links. -/
theorem r327_sliceAction_nonneg {L : ℕ} [NeZero L] {N : ℕ}
    {U Uinv : (Fin 4 → ZMod L) → Fin 4 → Matrix (Fin N) (Fin N) ℂ}
    (hU : ∀ (x : Fin 4 → ZMod L) (μ : Fin 4), U x μ * (U x μ).conjTranspose = 1)
    (hUi : ∀ (x : Fin 4 → ZMod L) (μ : Fin 4), Uinv x μ * (Uinv x μ).conjTranspose = 1)
    (β : ℝ) (hβ : 0 ≤ β) (t : ZMod L) : 0 ≤ sliceAction U Uinv β t :=
  mul_nonneg hβ (r327_sliceTerm_nonneg hU hUi t)

/-! ### The Boltzmann product (the transfer matrix exists) -/

/-- THE BOLTZMANN SLICE PRODUCT: the weight of the periodic hypercube is
the exact product of the slice weights. -/
theorem r327_boltzmann_slice_prod {L : ℕ} [NeZero L] {N : ℕ}
    (U Uinv : (Fin 4 → ZMod L) → Fin 4 → Matrix (Fin N) (Fin N) ℂ) (β : ℝ) :
    Real.exp (-(action U Uinv β))
      = ∏ t : ZMod L, Real.exp (-(sliceAction U Uinv β t)) := by
  rw [r327_action_slice_sum U Uinv β, ← Finset.sum_neg_distrib, Real.exp_sum]

/-- The slice kernel bounds: for `β ≥ 0` and unitary links every transfer
factor lies in `(0, 1]`. -/
theorem r327_slice_factor_bounds {L : ℕ} [NeZero L] {N : ℕ}
    {U Uinv : (Fin 4 → ZMod L) → Fin 4 → Matrix (Fin N) (Fin N) ℂ}
    (hU : ∀ (x : Fin 4 → ZMod L) (μ : Fin 4), U x μ * (U x μ).conjTranspose = 1)
    (hUi : ∀ (x : Fin 4 → ZMod L) (μ : Fin 4), Uinv x μ * (Uinv x μ).conjTranspose = 1)
    (β : ℝ) (hβ : 0 ≤ β) (t : ZMod L) :
    0 < Real.exp (-(sliceAction U Uinv β t))
      ∧ Real.exp (-(sliceAction U Uinv β t)) ≤ 1 := by
  have h0 : 0 ≤ sliceAction U Uinv β t := r327_sliceAction_nonneg hU hUi β hβ t
  refine ⟨Real.exp_pos _, ?_⟩
  have hle : Real.exp (-(sliceAction U Uinv β t)) ≤ Real.exp (0 : ℝ) :=
    Real.exp_le_exp.mpr (by linarith)
  rwa [Real.exp_zero] at hle

/-! ### The Gram/OS algebra (the reflection-positivity kernel form) -/

/-- The Gram kernel of a half-slice weight `W`: the transfer-matrix form
`T = B†B`. -/
def gramKernel (S : Type) [Fintype S] (W : S → S → ℝ) : S → S → ℂ :=
  fun a b => ∑ c : S, (W a c : ℂ) * (W b c : ℂ)

/-- The conjugation bridge: conjugating the Gram column sum turns it into
the unconjugated row sum (the weight is real). -/
private theorem conj_sum_real {S : Type} [Fintype S] {f : S → ℂ} {g : S → ℝ} :
    star (∑ a : S, star (f a) * (g a : ℂ)) = ∑ a : S, f a * (g a : ℂ) := by
  rw [star_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [star_mul', star_star, Complex.star_def, Complex.conj_ofReal, mul_comm]

/-- THE GRAM FORM: the quadratic form of a Gram kernel is a sum of squared
moduli. -/
theorem r327_gram_form {S : Type} [Fintype S] (W : S → S → ℝ) (f : S → ℂ) :
    ∑ a : S, ∑ b : S, star (f a) * f b * gramKernel S W a b
      = ∑ c : S, (∑ a : S, star (f a) * (W a c : ℂ))
              * star (∑ a : S, star (f a) * (W a c : ℂ)) := by
  have hpush : ∑ a : S, ∑ b : S, star (f a) * f b * gramKernel S W a b
      = ∑ a : S, ∑ b : S, ∑ c : S,
        (star (f a) * (W a c : ℂ)) * (f b * (W b c : ℂ)) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [gramKernel, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  have hstep : ∑ a : S, ∑ b : S, ∑ c : S,
        (star (f a) * (W a c : ℂ)) * (f b * (W b c : ℂ))
      = ∑ c : S, ∑ a : S, ∑ b : S,
        (star (f a) * (W a c : ℂ)) * (f b * (W b c : ℂ)) := by
    calc ∑ a : S, ∑ b : S, ∑ c : S,
          (star (f a) * (W a c : ℂ)) * (f b * (W b c : ℂ))
        = ∑ a : S, ∑ c : S, ∑ b : S,
          (star (f a) * (W a c : ℂ)) * (f b * (W b c : ℂ)) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ c : S, ∑ a : S, ∑ b : S,
          (star (f a) * (W a c : ℂ)) * (f b * (W b c : ℂ)) :=
          Finset.sum_comm
  have hpull : ∑ c : S, ∑ a : S, ∑ b : S,
        (star (f a) * (W a c : ℂ)) * (f b * (W b c : ℂ))
      = ∑ c : S, (∑ a : S, star (f a) * (W a c : ℂ))
          * (∑ b : S, f b * (W b c : ℂ)) := by
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_mul_sum]
  rw [hpush, hstep, hpull]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [conj_sum_real]

/-- THE GRAM POSITIVITY: a transfer kernel of Gram form is positive
semidefinite — `⟨f, T f⟩` is a real nonnegative number. -/
theorem r327_gram_pos {S : Type} [Fintype S] (W : S → S → ℝ) (f : S → ℂ) :
    0 ≤ (∑ a : S, ∑ b : S, star (f a) * f b * gramKernel S W a b).re := by
  rw [r327_gram_form W f]
  simp only [Complex.re_sum]
  refine Finset.sum_nonneg fun c _ => ?_
  have hre : ∀ z : ℂ, (z * star z).re = ‖z‖ ^ 2 := by
    intro z
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
  rw [hre]
  positivity

end TransferMatrix

end
