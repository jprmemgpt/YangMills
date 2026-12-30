import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Bucket A Discharge: `WilsonRegularity.localSupport`

Defines `HasLocalSupport` (a configuration-space observable depends only on a
finite stencil of lattice sites) and proves:
1. Closure under post-composition and finite sums.
2. Explicit finite-stencil support (`|S| ≤ 4`) for 4-site plaquette observables
   (matching the R408 stencil).
3. Explicit finite-stencil support (`|S| ≤ 4 * n`) for `n`-plaquette stacks
   (matching the R410 stencil).
-/

namespace YangMills.DualBook

/-- An observable `F` on configurations `X → G` has local support on a finite
    stencil `S : Finset X` if any two configurations agreeing on `S` give the
    same value. -/
def HasLocalSupport {X G α : Type*} (S : Finset X) (F : (X → G) → α) : Prop :=
  ∀ g₁ g₂ : X → G, (∀ x ∈ S, g₁ x = g₂ x) → F g₁ = F g₂

/-- Monotonicity: enlarging the stencil preserves local support. -/
theorem HasLocalSupport.mono {X G α : Type*} {S T : Finset X} {F : (X → G) → α}
    (hF : HasLocalSupport S F) (hST : S ⊆ T) : HasLocalSupport T F :=
  fun g₁ g₂ h => hF g₁ g₂ (fun x hx => h x (hST hx))

/-- Post-composition (e.g., scaling, `Re Tr`, Boltzmann weights) preserves local support. -/
theorem HasLocalSupport.comp {X G α β : Type*} {S : Finset X} {F : (X → G) → α}
    (φ : α → β) (hF : HasLocalSupport S F) : HasLocalSupport S (fun g => φ (F g)) :=
  fun g₁ g₂ h => congrArg φ (hF g₁ g₂ h)

/-- A finite sum of locally supported observables is supported on the union of their stencils. -/
theorem HasLocalSupport.sum {X G ι β : Type*} [DecidableEq X] [AddCommMonoid β]
    (I : Finset ι) (S : ι → Finset X) (F : ι → (X → G) → β)
    (hF : ∀ i ∈ I, HasLocalSupport (S i) (F i)) :
    HasLocalSupport (I.biUnion S) (fun g => ∑ i ∈ I, F i g) := by
  intro g₁ g₂ h
  refine Finset.sum_congr rfl (fun i hi => ?_)
  exact hF i hi g₁ g₂ (fun x hx => h x (Finset.mem_biUnion.mpr ⟨i, hi, hx⟩))

/-- The 4-site R408/R410 plaquette stencil at layer `i` on the 4D torus `Fin 4 → ZMod M`. -/
def plaqSite (M i kk : ℕ) : Fin 4 → ZMod M :=
  fun c =>
    if c = 0 ∧ (kk = 1 ∨ kk = 3) then 1
    else if c = 1 ∧ 2 ≤ kk then 1
    else if c = 2 then ((i : ℕ) : ZMod M) else 0

/-- The finite 4-site stencil of the `i`-th plaquette. -/
def plaqStencil (M i : ℕ) : Finset (Fin 4 → ZMod M) :=
  {plaqSite M i 0, plaqSite M i 1, plaqSite M i 2, plaqSite M i 3}

/-- Cardinality bound: a single plaquette stencil has at most 4 sites. -/
theorem plaqStencil_card_le (M i : ℕ) : (plaqStencil M i).card ≤ 4 := by
  unfold plaqStencil
  have h1 := Finset.card_insert_le (plaqSite M i 0) {plaqSite M i 1, plaqSite M i 2, plaqSite M i 3}
  have h2 := Finset.card_insert_le (plaqSite M i 1) {plaqSite M i 2, plaqSite M i 3}
  have h3 := Finset.card_insert_le (plaqSite M i 2) ({plaqSite M i 3} : Finset _)
  have h4 : ({plaqSite M i 3} : Finset (Fin 4 → ZMod M)).card = 1 := Finset.card_singleton _
  omega

/-- Any observable built from the 4 corner values of a plaquette has local support
    on `plaqStencil M i`. -/
theorem plaquette_localSupport {G α : Type*} (M i : ℕ) (φ : G → G → G → G → α) :
    HasLocalSupport (plaqStencil M i)
      (fun g : (Fin 4 → ZMod M) → G =>
        φ (g (plaqSite M i 0)) (g (plaqSite M i 1))
          (g (plaqSite M i 2)) (g (plaqSite M i 3))) := by
  intro g₁ g₂ h
  dsimp only
  have h0 : g₁ (plaqSite M i 0) = g₂ (plaqSite M i 0) := h _ (by simp [plaqStencil])
  have h1 : g₁ (plaqSite M i 1) = g₂ (plaqSite M i 1) := h _ (by simp [plaqStencil])
  have h2 : g₁ (plaqSite M i 2) = g₂ (plaqSite M i 2) := h _ (by simp [plaqStencil])
  have h3 : g₁ (plaqSite M i 3) = g₂ (plaqSite M i 3) := h _ (by simp [plaqStencil])
  rw [h0, h1, h2, h3]

/-- The finite stencil of an `n`-plaquette stack (matching R410). -/
def stackStencil (M n : ℕ) : Finset (Fin 4 → ZMod M) :=
  (Finset.range n).biUnion (fun i => plaqStencil M i)

/-- Cardinality bound: an `n`-plaquette stack stencil has at most `4 * n` sites. -/
theorem stackStencil_card_le (M n : ℕ) : (stackStencil M n).card ≤ 4 * n := by
  unfold stackStencil
  calc ((Finset.range n).biUnion (fun i => plaqStencil M i)).card
      ≤ ∑ i ∈ Finset.range n, (plaqStencil M i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ Finset.range n, 4 := Finset.sum_le_sum (fun i _ => plaqStencil_card_le M i)
    _ = 4 * n := by simp [Nat.mul_comm]

/-- Bucket A discharge of `WilsonRegularity.localSupport` for an `n`-plaquette stack sum. -/
theorem stack_localSupport {G β : Type*} [AddCommMonoid β] (M n : ℕ)
    (φ : ℕ → G → G → G → G → β) :
    HasLocalSupport (stackStencil M n)
      (fun g : (Fin 4 → ZMod M) → G =>
        ∑ i ∈ Finset.range n,
          φ i (g (plaqSite M i 0)) (g (plaqSite M i 1))
              (g (plaqSite M i 2)) (g (plaqSite M i 3))) :=
  HasLocalSupport.sum (Finset.range n) (fun i => plaqStencil M i)
    (fun i g => φ i (g (plaqSite M i 0)) (g (plaqSite M i 1))
                    (g (plaqSite M i 2)) (g (plaqSite M i 3)))
    (fun i _ => plaquette_localSupport M i (φ i))


end YangMills.DualBook
