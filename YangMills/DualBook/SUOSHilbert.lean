import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.Normed.Operator.Extend
import YangMills.DualBook.SUTransferMatrix

/-!
# 4D SU(N) Osterwalder–Schrader Hilbert Space Completion

Completes the 4D `SU(N)` Osterwalder–Schrader pre-Hilbert space `OSPreHilbert M N hβ`
to a complex Hilbert space `OSHilbert M N hβ`:
- **SH1 (`osPreHilbertNormedAddCommGroup`, `osPreHilbertInnerProductSpace`):**
  Promotes `OSPreHilbert M N hβ` from `osPreHilbertCore` to `NormedAddCommGroup` and
  `InnerProductSpace ℂ` via `InnerProductSpace.ofCore` (matching the conjugate-linear-in-first
  convention of `osInner`).
- **SH2 (`OSHilbert`):** Defines `OSHilbert M N hβ := UniformSpace.Completion (OSPreHilbert M N hβ)`
  with `InnerProductSpace ℂ` and `CompleteSpace` instances.
- **SH3 (`osToHilbert`):** Dense isometric linear embedding `OSPreHilbert →L[ℂ] OSHilbert`
  with `osToHilbert_inner`, `osToHilbert_normEq`, and `osToHilbert_dense`.
- **SH4 (`osExtendUnique`):** Unique bounded linear extension from `OSPreHilbert` to
  `OSHilbert` via `ContinuousLinearMap.extend`, with `osExtendUnique_comp`,
  `osExtendUnique_norm`, and `osExtendUnique_unique`.
- **SH5 (Route (b) — Finite-Volume Domain Honesty):**
  At finite volume `2 * M`, the shift-room domain `OSPreShiftDom M N hβ τ` is **not**
  assumed dense in `OSPreHilbert M N hβ` (observables depending on the top positive-half
  time-slice have no forward shift room). Likewise, the iterated Cauchy–Schwarz contraction
  bound `‖T̄‖ ≤ 1` requires arbitrary shift room `2^k * τ < M`. We therefore keep
  `osTransferBar` as a symmetric operator on `OSPreShiftDom M N hβ τ` (`osTransferBar_symm`)
  and defer full-space bounded extension to the infinite-volume limit.
-/

namespace YangMills.DualBook

section Completion

variable {M N : ℕ} [NeZero (2 * M)] {β : ℝ} (hβ : 0 ≤ β)

/-- **SH1:** `NormedAddCommGroup` on `OSPreHilbert M N hβ` induced by `osPreHilbertCore`. -/
noncomputable instance osPreHilbertNormedAddCommGroup :
    NormedAddCommGroup (OSPreHilbert M N hβ) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℂ (OSPreHilbert M N hβ) _ _ _
    (osPreHilbertCore hβ)

/-- **SH1:** `InnerProductSpace ℂ` on `OSPreHilbert M N hβ` induced by `osPreHilbertCore`. -/
noncomputable instance osPreHilbertInnerProductSpace :
    InnerProductSpace ℂ (OSPreHilbert M N hβ) :=
  InnerProductSpace.ofCore (osPreHilbertCore hβ).toCore

/-- **SH2:** The completed 4D `SU(N)` Osterwalder–Schrader Hilbert space. -/
abbrev OSHilbert (M N : ℕ) [NeZero (2 * M)] {β : ℝ} (hβ : 0 ≤ β) : Type :=
  UniformSpace.Completion (OSPreHilbert M N hβ)

/-- **SH2:** `InnerProductSpace ℂ` instance on `OSHilbert M N hβ`. -/
noncomputable instance osHilbertInnerProductSpace :
    InnerProductSpace ℂ (OSHilbert M N hβ) :=
  UniformSpace.Completion.innerProductSpace

/-- **SH2:** `CompleteSpace` instance on `OSHilbert M N hβ`. -/
instance osHilbertCompleteSpace :
    CompleteSpace (OSHilbert M N hβ) :=
  inferInstance

/-- **SH3:** Canonical continuous linear embedding `OSPreHilbert M N hβ →L[ℂ] OSHilbert M N hβ`. -/
noncomputable def osToHilbert :
    OSPreHilbert M N hβ →L[ℂ] OSHilbert M N hβ :=
  UniformSpace.Completion.toComplL

/-- **SH3:** `osToHilbert` preserves the complex OS inner product. -/
theorem osToHilbert_inner (x y : OSPreHilbert M N hβ) :
    inner ℂ (osToHilbert hβ x) (osToHilbert hβ y) = inner ℂ x y :=
  UniformSpace.Completion.inner_coe x y

/-- **SH3:** `osToHilbert` is an isometry (`‖osToHilbert x‖ = ‖x‖`). -/
theorem osToHilbert_normEq (x : OSPreHilbert M N hβ) :
    ‖osToHilbert hβ x‖ = ‖x‖ :=
  UniformSpace.Completion.norm_coe x

/-- **SH3:** `osToHilbert` has dense range in `OSHilbert M N hβ`. -/
theorem osToHilbert_dense :
    DenseRange (osToHilbert (M := M) (N := N) hβ) :=
  UniformSpace.Completion.denseRange_coe

/-- **SH4:** Unique continuous linear extension of a bounded operator on `OSPreHilbert`
to `OSHilbert`. -/
noncomputable def osExtendUnique {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] (A : OSPreHilbert M N hβ →L[ℂ] F) :
    OSHilbert M N hβ →L[ℂ] F :=
  A.extend (osToHilbert hβ)

/-- **SH4:** The extension commutes with `osToHilbert`: `(osExtendUnique A) (osToHilbert x) = A x`. -/
theorem osExtendUnique_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] (A : OSPreHilbert M N hβ →L[ℂ] F) (x : OSPreHilbert M N hβ) :
    osExtendUnique hβ A (osToHilbert hβ x) = A x :=
  A.extend_eq (osToHilbert_dense hβ) (UniformSpace.Completion.isUniformInducing_coe (OSPreHilbert M N hβ)) x

/-- **SH4:** The extension preserves operator norm: `‖osExtendUnique A‖ = ‖A‖`. -/
theorem osExtendUnique_norm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] (A : OSPreHilbert M N hβ →L[ℂ] F) :
    ‖osExtendUnique hβ A‖ = ‖A‖ := by
  apply le_antisymm
  · have hle := A.opNorm_extend_le (e := osToHilbert hβ) (N := 1)
      (osToHilbert_dense hβ) (fun x => by simp [osToHilbert_normEq])
    simpa [osExtendUnique] using hle
  · refine ContinuousLinearMap.opNorm_le_bound A (norm_nonneg (osExtendUnique hβ A)) fun x => ?_
    rw [← osExtendUnique_comp hβ A x, ← osToHilbert_normEq hβ x]
    exact (osExtendUnique hβ A).le_opNorm (osToHilbert hβ x)

/-- **SH4:** Uniqueness of the continuous linear extension on `OSHilbert`. -/
theorem osExtendUnique_unique {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] (A : OSPreHilbert M N hβ →L[ℂ] F)
    (B : OSHilbert M N hβ →L[ℂ] F)
    (hB : ∀ x : OSPreHilbert M N hβ, B (osToHilbert hβ x) = A x) :
    B = osExtendUnique hβ A := by
  ext y
  have hEq : Set.EqOn B (osExtendUnique hβ A) (Set.range (osToHilbert hβ)) := by
    rintro _ ⟨x, rfl⟩
    rw [hB x, osExtendUnique_comp hβ A x]
  have hcl : Set.EqOn B (osExtendUnique hβ A) Set.univ :=
    hEq.of_subset_closure B.continuous.continuousOn (osExtendUnique hβ A).continuous.continuousOn
      (Set.subset_univ _) (osToHilbert_dense (M := M) (N := N) hβ).closure_eq.symm.subset
  exact hcl (Set.mem_univ y)

end Completion

end YangMills.DualBook
