import Mathlib
import YangMills.DualBook.T6Concrete

set_option maxRecDepth 100000

/-!
# R287 — the coset-distinctness corollary: the 64 shifted dual cosets are pairwise distinct

THE RULING. R286's receipt names the debt first in its list: "the coset-distinctness
corollary (the 64 shifted dual cosets pairwise distinct — receipt-side, provable from
the teeth here in a follow-up)". This module is that follow-up, and the promise holds:
NO new data teeth are needed. Every load-bearing fact is already a theorem in
`SectorCoset` (R283) or `T6Concrete` (R286):

* the six coordinate tori are members of the concrete code (`tori_mem`),
* the class of a torus is the standard basis vector (`tori_class`),
* the lift is the algebraic adjoint of the class map under the dot pairing, so the
  pairing identity is definitional (`hPair_core`), and
* the dual of the concrete code is `perpOf C_A`, a coset-space under `shiftOf`.

THE WITNESS (the whole theorem in one idea). A class `nu` with `nu ≠ 0` has a
coordinate `v` with `nu v = 1` (F_2). The torus `toriW v` lies in the code, and the
adjoint pairing turns its failed parity check against the lift `that nu` into a
certificate: `dot (toriW v) (that nu) = dot (phi (toriW v)) nu = nu v = 1`, so
`that nu` is OUTSIDE `perpOf C_A`. The failed check IS the certificate (the raw-row
law, R285): no elimination, no enumeration of the 2^45-element dual.

THE COROLLARIES. From the witness, by first-principles F_2 algebra alone:

* `r287_that_inj` — the adjoint lift is injective on the 64 classes.
* `r287_dual_cosets_disjoint` — the 64 shifted dual cosets are pairwise disjoint:
  a point in two cosets forces the difference lift `that mu + that nu = that (mu + nu)`
  into the dual, and a nonzero class difference has the witness against it.
* `r287_dual_cosets_distinct` — the capstone: the class-to-coset map is injective,
  the 64 cosets pairwise distinct, the dual side of the concrete sector Poisson
  identity splitting into 64 separate objects.

The numeric referee for the statements ran GREEN before this module was trusted
(305/305 exact BigInt checks: the witness on all 63 nonzero classes, the expected
fail at the zero class, the span form on all 51 generator images, the lift
injectivity on all 64 classes, the abstract coset-equality characterization with
both arms exercised, and all 4,032 ordered class pairs witness-separated).

NAMED DEBT (honest, held): the O6 alpha-border (R277+ era, untouched); the
DP-table binding (the M3-class enumeration-to-tables bridge); the B-side binding
(the same machinery on the mirror code); uniformity in L. The Clay crossing is
NEVER claimed by this module.
-/

namespace CosetDistinct

open Finset
open SectorCoset
open T6Concrete

/-! ## Section A — F_2 coordinate helpers (first principles, no data) -/

/-- A nonzero class function has a coordinate where it reads one. -/
lemma exists_one_coord {m : ℕ} (nu : Fin m → ZMod 2) (h : nu ≠ 0) :
    ∃ v : Fin m, nu v = 1 := by
  by_contra hcon
  simp only [not_exists] at hcon
  exact h (funext (fun j =>
    (SectorCoset.zmod2_cases (nu j)).resolve_right (hcon j)))

/-- In F_2, a sum of classes is zero only when the classes agree. -/
lemma add_eq_zero_iff_eq {m : ℕ} (mu nu : Fin m → ZMod 2) (h : mu + nu = 0) :
    mu = nu := by
  funext i
  have hi : mu i + nu i = 0 := congrFun h i
  have hii : nu i + nu i = 0 := SectorCoset.zmod2_add_self (nu i)
  calc mu i = mu i + 0 := by ring
    _ = mu i + (nu i + nu i) := by rw [hii]
    _ = (mu i + nu i) + nu i := by ring
    _ = 0 + nu i := by rw [hi]
    _ = nu i := by ring

/-! ## Section B — the standard basis reads as a coordinate -/

/-- The standard basis vector of `v` dots against `nu` by reading the `v`
coordinate. -/
lemma dot_std_basis {m : ℕ} (nu : Fin m → ZMod 2) (v : Fin m) :
    dot (fun u => if u = v then 1 else 0) nu = nu v := by
  have hdef : dot (fun u => if u = v then 1 else 0) nu
      = ∑ i, (if i = v then (1 : ZMod 2) else 0) * nu i := rfl
  rw [hdef,
    Finset.sum_eq_single v
      (fun i _ hiv => by simp [hiv])
      (fun hv => absurd (Finset.mem_univ v) hv)]
  simp

/-! ## Section C — the witness: a nonzero class lifts outside the dual -/

/-- Membership in the dual code, unpacked. -/
lemma mem_perpOf {n : ℕ} {C : Finset (Fin n → ZMod 2)} {v : Fin n → ZMod 2} :
    v ∈ perpOf C ↔ ∀ S ∈ C, dot S v = 0 := by
  simp [perpOf, Finset.mem_filter]

/-- THE WITNESS. A nonzero class lifts OUTSIDE the dual of the concrete code: the
torus at a coordinate where the class reads one fails the parity check against the
lift, and the failed check IS the certificate (the raw-row law, R285). -/
theorem r287_that_not_perp (nu : Fin 6 → ZMod 2) (hnu : nu ≠ 0) :
    that nu ∉ perpOf C_A := by
  obtain ⟨v, hv⟩ := exists_one_coord nu hnu
  intro hmem
  have hS := (mem_perpOf.mp hmem) (toriW v) (tori_mem v)
  rw [hPair_core, tori_class, dot_std_basis, hv] at hS
  exact absurd hS (by decide)

/-! ## Section D — the lift is linear and injective on the 64 classes -/

/-- The lift is linear in the class (the corner combination map). -/
lemma that_add (mu nu : Fin 6 → ZMod 2) :
    that (mu + nu) = that mu + that nu := by
  funext j
  simp only [that, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- A nonzero class difference lifts outside the dual, in sum form. -/
theorem r287_lift_sum_not_perp (mu nu : Fin 6 → ZMod 2) (h : mu + nu ≠ 0) :
    that mu + that nu ∉ perpOf C_A := by
  rw [← that_add]
  exact r287_that_not_perp _ h

/-- The adjoint lift is injective on the 64 classes: distinct classes lift to
distinct words. -/
theorem r287_that_inj {mu nu : Fin 6 → ZMod 2} (h : that mu = that nu) : mu = nu := by
  by_contra hne
  have hsum : mu + nu ≠ 0 := fun h0 => hne (add_eq_zero_iff_eq mu nu h0)
  obtain ⟨v, hv⟩ := exists_one_coord (mu + nu) hsum
  have hz : that (mu + nu) = 0 := by
    rw [that_add, h]
    funext j
    exact SectorCoset.zmod2_add_self _
  have h1 : dot (toriW v) (that (mu + nu)) = 1 := by
    rw [hPair_core, tori_class, dot_std_basis, hv]
  rw [hz] at h1
  simp [SectorCoset.dot] at h1

/-! ## Section E — the corollaries: disjointness and distinctness -/

/-- THE DISJOINTNESS. The 64 shifted dual cosets are pairwise disjoint: a word in
two cosets forces the difference lift into the dual, and a nonzero class
difference carries the witness against it. -/
theorem r287_dual_cosets_disjoint (mu nu : Fin 6 → ZMod 2) (h : mu ≠ nu) :
    shiftOf (that mu) (perpOf C_A) ∩ shiftOf (that nu) (perpOf C_A) = ∅ := by
  by_contra hne
  have hsum : mu + nu ≠ 0 := fun h0 => h (add_eq_zero_iff_eq mu nu h0)
  rcases Finset.eq_empty_or_nonempty
      (shiftOf (that mu) (perpOf C_A) ∩ shiftOf (that nu) (perpOf C_A)) with hE | hNE
  · exact hne hE
  · obtain ⟨F, hF⟩ := hNE
    have hFm := Finset.mem_inter.mp hF
    have hF1 := (mem_shiftOf _ _ _).mp hFm.1
    have hF2 := (mem_shiftOf _ _ _).mp hFm.2
    have hboth := perpOf_add C_A _ _ hF1 hF2
    have heq : (F + that mu) + (F + that nu) = that mu + that nu := by
      funext j
      have hff : F j + F j = 0 := SectorCoset.zmod2_add_self (F j)
      simp only [Pi.add_apply]
      calc F j + that mu j + (F j + that nu j)
          = (F j + F j) + (that mu j + that nu j) := by ring
        _ = 0 + (that mu j + that nu j) := by rw [hff]
        _ = that mu j + that nu j := by ring
    rw [heq, ← that_add] at hboth
    exact r287_that_not_perp _ hsum hboth

/-- THE CAPSTONE. The 64 shifted dual cosets of the concrete closed-surface code
are pairwise distinct — the class-to-coset map is injective on the 64 classes of
the concrete sector Poisson identity (R286's `r286_t6_concrete`, whose dual side
sums over exactly these cosets). -/
lemma zero_mem_perpOf_gen {n : ℕ} (C : Finset (Fin n → ZMod 2)) :
    (0 : Fin n → ZMod 2) ∈ perpOf C :=
  mem_perpOf.mpr (fun S _ => by simp [SectorCoset.dot])

lemma self_mem_shiftOf_perpOf {n : ℕ} (C : Finset (Fin n → ZMod 2)) (t : Fin n → ZMod 2) :
    t ∈ shiftOf t (perpOf C) := by
  rw [mem_shiftOf]
  have h0 : t + t = 0 := by
    funext j; exact SectorCoset.zmod2_add_self _
  rw [h0]
  exact zero_mem_perpOf_gen C

lemma ne_of_inter_eq_empty_of_mem {α : Type*} [DecidableEq α] {s t : Finset α} {x : α}
    (hinter : s ∩ t = ∅) (hx : x ∈ t) : s ≠ t := by
  intro h
  rw [h, Finset.inter_self] at hinter
  rw [hinter] at hx
  exact Finset.notMem_empty x hx

theorem r287_dual_cosets_distinct (mu nu : Fin 6 → ZMod 2)
    (h : shiftOf (that mu) (perpOf C_A) = shiftOf (that nu) (perpOf C_A)) :
    mu = nu := by
  by_contra hne
  exact ne_of_inter_eq_empty_of_mem (r287_dual_cosets_disjoint mu nu hne)
    (self_mem_shiftOf_perpOf C_A (that nu)) h

#print axioms r287_that_not_perp
#print axioms r287_lift_sum_not_perp
#print axioms r287_that_inj
#print axioms r287_dual_cosets_disjoint
#print axioms r287_dual_cosets_distinct

end CosetDistinct
