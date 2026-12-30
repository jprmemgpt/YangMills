import YangMills.DualBook.HilbertCompletion

/-! # Bucket A Discharges: `TraceTest.centered` & `A2` Operator Content -/

namespace YangMills.DualBook

/-- Bucket A #5 (`TraceTest.centered`): For any linear normalized expectation `E`
    (`E 1 = 1`), the centered observable `f - E f` has zero vacuum expectation. -/
theorem traceTest_centered {X : Type*} (E : (X → ℝ) → ℝ)
    (hsub : ∀ f g : X → ℝ, E (fun x => f x - g x) = E f - E g)
    (hsmul : ∀ (c : ℝ) (f : X → ℝ), E (fun x => c * f x) = c * E f)
    (h1 : E (fun _ => 1) = 1)
    (f : X → ℝ) :
    E (fun x => f x - E f) = 0 := by
  have hconst : E (fun _ => E f) = E f := by
    have h := hsmul (E f) (fun _ => 1)
    simp only [mul_one] at h
    rw [h, h1, mul_one]
  rw [hsub, hconst, sub_self]

/-- Bucket A #6 (`A2` operator content): Re-exports the R428 OS inner-product
    and Källén–Lehmann window density theorems from `HilbertCompletion`. -/
abbrev a2_os_psd := @HilbertCompletion.r428_os_psd
abbrev a2_os_cs := @HilbertCompletion.r428_os_cs
abbrev a2_os_null := @HilbertCompletion.r428_os_null
abbrev a2_kl_window := @HilbertCompletion.r428_kl_window
abbrev a2_kl_mass := @HilbertCompletion.r428_kl_mass

end YangMills.DualBook
