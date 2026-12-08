/-
R293 — THE DP-EQUALS-TRACE SYMBOLIC BRIDGE (R292's honest border #1, sealed)
===========================================================================

YangMills/DualBook/DPTraceBridge.lean — namespace DPTraceBridge — baseline a80c552
(R292, 108/108 green, notary 16/16 clean) — +1 import to FullComposite expecting 109/109.

THE STONE (one idea). The R250 house pattern computes the slab census books by a flat
dynamic-programming sweep over `List Int` polynomial cells (64 cells at Ly = 3: the step
`stepU3`, the closing contraction `bookAt`, the sweep `go3`). R292 proved the SAME books
are `Tr(M ^ k * N)` of the column-transfer matrix family (`colStep3`/`colClose3`) — but
the two views were tied only by kernel `decide` teeth at ladder index k = 2. R293 seals
the seam SYMBOLICALLY, for EVERY ladder index k:

    r293_dp_eq_trace : toPoly (bookAt tx ty (iterStep ty matI3 k))
                         = book (colStep3 ty) (colClose3 ty tx) k

The census (the pieces, counted one by one) and the whole (the trace, where a walk ends
where it began) are one number, as polynomials, by pure induction — zero `decide`, zero
new data, no kernel recompute of anything R292 certified. The swept books (ppB/p10B/
p01B/p11B rows 0..10) are the bridge's DP books, so the four vaulted R250 census tables
are the trace books as polynomials, and composing with R292's `r292_pp_pure_power`
collapses the pp ladder to `Tr(S ^ (k + 1))`.

ARCHITECTURE (first principles; the only Mathlib load-bearers are stable simp facts).
  Section A — the coefficient-list ↔ polynomial correspondence `toPoly`
    (head = constant term, tail shifted by X). The house arithmetic is exact:
    padd = +, pscale = C •, pmul = *, monoRow e = X ^ e, iadd = + monomial,
    addShift src c dst e = dst + X ^ (e + c) * src, trailing zeros are free
    (trimI preserves the polynomial).
  Section B — the flat-cell ↔ matrix correspondence `toPolyM` (cell u * 8 + v ↔ entry
    (u, v) : Fin 8 × Fin 8). Three extraction laws, each a pure foldl induction:
      the inner w-fold mutates cell (u, w0) exactly once per middle step (hp_inner_range_cell),
      the middle v-fold accumulates those mutations in range order       (hp_middle_acc),
      the outer u-fold hits the u0 row once and preserves all others     (hp_outer_range_cell);
    hence `toPolyM (stepU3 ty M) = toPolyM M * colStep3 ty` and
    `toPoly (bookAt tx ty M) = (toPolyM M * colClose3 ty tx).trace`,
    and the power chain `iterStep` mirrors `colStep3 ^ k` by induction on k.
  Section C — THE BRIDGE: the main theorem (all k), the sweep correspondence
    (k < 11), the four census corollaries (the vaulted R250 tables ARE the trace
    books), and the pp pure-power collapse composed with R292's own theorem.

NUMERIC REFEREE (r293_preflight.js, exact BigInt, vaulted with this module):
  DP book == Tr(S ^ k T) for k = 0..10 at Ly = 3, 4, 5 (all four sectors);
  k <= 4 at Ly = 6; k <= 2 at Ly = 7 — ZERO failures; the Ly = 8 leg is the named
  owed chunk (285s cap), its DP lineage already certified byte-equal by the R292
  receipts. The k = 2 anchors equal the R250 literals, each sector summing to
  2 ^ 9 = 512.

HOUSE RULES. 0 errors, 0 warnings, 0 sorry, standard axioms
[propext, Classical.choice, Quot.sound] only. No `decide` of any kind (Gemini's
28 GiB / 8-minute lesson is standing law): this module is pure symbolic induction,
compiles in seconds, barely touches RAM. Import: the R292 module (which carries
Mathlib); this file leans on nothing else.
-/

import YangMills.DualBook.TransferLadder

set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

namespace DPTraceBridge

open TransferLadder

/-! ## Section A — the coefficient-list ↔ polynomial correspondence -/

/-- The polynomial a coefficient list denotes: the head is the constant term, the tail
is shifted by one power of X. -/
noncomputable def toPoly : List Int → Polynomial ℤ
  | [] => 0
  | c :: t => Polynomial.monomial 0 c + Polynomial.X * toPoly t

private theorem hp_mono0 (c : Int) :
    (Polynomial.monomial 0 c : Polynomial ℤ) = Polynomial.C c := by
  simp

private theorem hp_X_mul_mono (k : Nat) (v : Int) :
    (Polynomial.X : Polynomial ℤ) * Polynomial.monomial k v = Polynomial.monomial (k + 1) v := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial]
  ring

private theorem hp_monomial_zero (n : Nat) :
    (Polynomial.monomial n 0 : Polynomial ℤ) = 0 := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_zero, zero_mul]

theorem toPoly_nil : toPoly [] = 0 := rfl

theorem toPoly_cons (c : Int) (t : List Int) :
    toPoly (c :: t) = Polynomial.monomial 0 c + Polynomial.X * toPoly t := rfl

theorem toPoly_zero_cons (t : List Int) :
    toPoly (0 :: t) = Polynomial.X * toPoly t := by
  rw [toPoly_cons, hp_mono0, Polynomial.C_0, zero_add]

/-- The monomial row denotes the monomial. -/
theorem toPoly_monoRow (e : Nat) :
    toPoly (monoRow e) = (Polynomial.X : Polynomial ℤ) ^ e := by
  induction e with
  | zero =>
      show toPoly [1] = (Polynomial.X : Polynomial ℤ) ^ 0
      rw [toPoly_cons, toPoly_nil, mul_zero, add_zero, hp_mono0, Polynomial.C_1, pow_zero]
  | succ e ih =>
      show toPoly (0 :: monoRow e) = (Polynomial.X : Polynomial ℤ) ^ (e + 1)
      rw [toPoly_zero_cons, ih, mul_comm, ← pow_succ]

theorem toPoly_padd : ∀ a b : List Int, toPoly (padd a b) = toPoly a + toPoly b
  | [], b => by
      simp only [padd]
      rw [toPoly_nil, zero_add]
  | a, [] => by
      cases a <;> simp [padd, toPoly_nil]
  | x :: xs, y :: ys => by
      have ih := toPoly_padd xs ys
      simp only [padd]
      rw [toPoly_cons, toPoly_cons, toPoly_cons, ih, hp_mono0, hp_mono0, hp_mono0,
        Polynomial.C_add, mul_add]
      ring_nf

theorem toPoly_pscale : ∀ (x : Int) (l : List Int),
    toPoly (pscale x l) = Polynomial.C x * toPoly l
  | _, [] => by
      simp only [pscale]
      rw [toPoly_nil, mul_zero]
  | x, a :: t => by
      have ih := toPoly_pscale x t
      simp only [pscale]
      rw [toPoly_cons, toPoly_cons, ih, hp_mono0, hp_mono0, map_mul, mul_add]
      ring_nf

theorem toPoly_pmul : ∀ a b : List Int, toPoly (pmul a b) = toPoly a * toPoly b
  | [], _ => by
      simp only [pmul]
      rw [toPoly_nil, zero_mul]
  | c :: cs, b => by
      have ih := toPoly_pmul cs b
      simp only [pmul]
      rw [toPoly_padd, toPoly_pscale, toPoly_zero_cons, toPoly_cons, ih, hp_mono0]
      ring

theorem toPoly_iadd : ∀ (l : List Int) (k : Nat) (v : Int),
    toPoly (iadd l k v) = toPoly l + Polynomial.monomial k v
  | [], 0, v => by
      simp only [iadd]
      rw [toPoly_cons, toPoly_nil, mul_zero, add_zero, hp_mono0, zero_add]
  | [], k + 1, v => by
      have ih := toPoly_iadd [] k v
      simp only [iadd]
      rw [toPoly_zero_cons, ih, toPoly_nil, zero_add, hp_X_mul_mono, zero_add]
  | a :: t, 0, v => by
      simp only [iadd]
      rw [toPoly_cons, toPoly_cons, hp_mono0, hp_mono0, hp_mono0, Polynomial.C_add]
      ring_nf
  | a :: t, k + 1, v => by
      have ih := toPoly_iadd t k v
      simp only [iadd]
      rw [toPoly_cons, toPoly_cons, ih, mul_add, hp_mono0, hp_X_mul_mono]
      ring_nf

/-- The shifted accumulator: `addShift src c dst e` adds `toPoly src * X ^ (e + c)` into
`dst` — the walk index e only shifts the exponent. -/
theorem toPoly_addShift : ∀ (src : List Int) (c e : Nat) (dst : List Int),
    toPoly (addShift src c dst e) = toPoly dst + (Polynomial.X : Polynomial ℤ) ^ (e + c) * toPoly src
  | [], _, _, dst => by
      simp only [addShift]
      rw [toPoly_nil, mul_zero, add_zero]
  | s :: st, c, e, dst => by
      have ih := toPoly_addShift st c (e + 1) (iadd dst (e + c) s)
      simp only [addShift]
      rw [ih, toPoly_iadd, toPoly_cons, hp_mono0, ← Polynomial.C_mul_X_pow_eq_monomial,
        mul_comm (Polynomial.C s) ((Polynomial.X : Polynomial ℤ) ^ (e + c)),
        show e + 1 + c = e + c + 1 by omega, pow_succ']
      ring_nf

theorem toPoly_append_singleton : ∀ (l : List Int) (c : Int),
    toPoly (l ++ [c]) = toPoly l + Polynomial.monomial l.length c
  | [], c => by
      simp [toPoly_cons, toPoly_nil]
  | a :: t, c => by
      have ih := toPoly_append_singleton t c
      rw [List.cons_append, toPoly_cons, toPoly_cons, ih, mul_add, hp_mono0, hp_X_mul_mono,
        List.length_cons]
      ring_nf

theorem toPoly_append_zero (l : List Int) : toPoly (l ++ [0]) = toPoly l := by
  rw [toPoly_append_singleton, hp_monomial_zero, add_zero]

/-- Right-induction on lists (snoc form), self-contained. -/
private theorem hp_snoc_induction {C : List Int → Prop}
    (hnil : C []) (hsnoc : ∀ (l : List Int) (a : Int), C l → C (l ++ [a])) :
    ∀ l : List Int, C l := by
  intro l
  have key : ∀ L : List Int, C L.reverse := by
    intro L
    induction L with
    | nil => exact hnil
    | cons a t ih =>
        rw [List.reverse_cons]
        exact hsnoc t.reverse a ih
  have hres := key l.reverse
  rw [List.reverse_reverse] at hres
  exact hres

/-- Trimming trailing zeros never changes the denoted polynomial. -/
theorem toPoly_trimI (l : List Int) : toPoly (trimI l) = toPoly l := by
  induction l using hp_snoc_induction with
  | hnil => rfl
  | hsnoc l a ih =>
      by_cases ha : a = 0
      · subst ha
        have hrev : (l ++ [0]).reverse = 0 :: l.reverse := by simp [List.reverse_append]
        have hdrop : List.dropWhile (fun x : Int => x == 0) (0 :: l.reverse)
            = List.dropWhile (fun x : Int => x == 0) l.reverse := rfl
        simp only [trimI, hrev, hdrop]
        rw [toPoly_append_zero]
        exact ih
      · have hrev : (l ++ [a]).reverse = a :: l.reverse := by simp [List.reverse_append]
        have hdrop : List.dropWhile (fun x : Int => x == 0) (a :: l.reverse) = a :: l.reverse := by
          cases hb : (a == 0) with
          | true => exact absurd (beq_iff_eq.mp hb) ha
          | false => simp only [List.dropWhile, hb]
        simp only [trimI, hrev, hdrop, List.reverse_cons, List.reverse_reverse]

/-! ## Section B — the flat-cell ↔ matrix correspondence -/

/-- The matrix view of a flat 64-cell polynomial matrix: cell `u * 8 + v` is entry
`(u, v)` of an 8 × 8 matrix over `Z[X]`. -/
noncomputable def toPolyM (A : List (List Int)) : Matrix (Fin 8) (Fin 8) (Polynomial ℤ) :=
  Matrix.of fun u v => toPoly (mget A ((u : ℕ) * 8 + (v : ℕ)))

/-! ### B1. the cell accessors -/

private theorem hp_mset_length (N : List (List Int)) (i : Nat) (v : List Int) :
    (mset N i v).length = N.length := by
  induction N generalizing i with
  | nil => rfl
  | cons a t ih =>
      cases i with
      | zero => rfl
      | succ i =>
          simp only [mset, List.length_cons]
          rw [ih]

private theorem hp_mget_mset_same : ∀ (N : List (List Int)) (i : Nat) (v : List Int),
    i < N.length → mget (mset N i v) i = v
  | [], _, _, h => by simp at h
  | _ :: _, 0, _, _ => rfl
  | _ :: t, i + 1, v, h => by
      have ih := hp_mget_mset_same t i v (Nat.lt_of_succ_lt_succ h)
      exact ih

private theorem hp_mget_mset_neq : ∀ (N : List (List Int)) (i j : Nat) (v : List Int),
    i ≠ j → mget (mset N i v) j = mget N j
  | [], _, _, _, _ => rfl
  | _ :: _, 0, 0, _, h => absurd rfl h
  | _ :: _, 0, _ + 1, _, _ => rfl
  | _ :: _, _ + 1, 0, _, _ => rfl
  | a :: t, i + 1, j + 1, v, h => by
      have ih := hp_mget_mset_neq t i j v (fun he => h (congrArg (· + 1) he))
      exact ih

private theorem hp_mget_replicate : ∀ (n k : Nat) (v : List Int), k < n →
    mget (List.replicate n v) k = v
  | 0, _, _, h => by omega
  | _ + 1, 0, _, _ => rfl
  | n + 1, k + 1, v, h => by
      have ih := hp_mget_replicate n k v (Nat.lt_of_succ_lt_succ h)
      rw [List.replicate_succ]
      exact ih

private def nthNat : List Nat → Nat → Nat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: t, k + 1 => nthNat t k

private theorem hp_mget_map_nat : ∀ (L : List Nat) (f : Nat → List Int) (k : Nat),
    k < L.length → mget (L.map f) k = f (nthNat L k)
  | [], _, _, h => by simp at h
  | _ :: _, _, 0, _ => rfl
  | a :: t, f, k + 1, h => by
      have ih := hp_mget_map_nat t f k (Nat.lt_of_succ_lt_succ h)
      exact ih

private theorem hp_nthNat_append : ∀ (l1 l2 : List Nat) (k : Nat), k < l1.length →
    nthNat (l1 ++ l2) k = nthNat l1 k
  | [], _, _, h => by simp at h
  | _ :: _, _, 0, _ => rfl
  | a :: t, l2, k + 1, h => by
      have ih := hp_nthNat_append t l2 k (Nat.lt_of_succ_lt_succ h)
      exact ih

private theorem hp_nthNat_snoc : ∀ (l : List Nat) (a : Nat), nthNat (l ++ [a]) l.length = a
  | [], _ => rfl
  | _ :: t, a => by
      have ih := hp_nthNat_snoc t a
      exact ih

private theorem hp_nthNat_range : ∀ (n k : Nat), k < n → nthNat (List.range n) k = k
  | 0, _, _ => by omega
  | n + 1, k, h => by
      by_cases hk : k = n
      · rw [hk, List.range_succ]
        have hsn := hp_nthNat_snoc (List.range n) n
        rw [List.length_range] at hsn
        exact hsn
      · rw [List.range_succ, hp_nthNat_append (List.range n) [n] k
          (by rw [List.length_range]; omega), hp_nthNat_range n k (by omega)]

/-- The identity flat matrix is the identity matrix. -/
theorem toPolyM_matI3 : toPolyM matI3 = 1 := by
  apply Matrix.ext
  intro u v
  have hu : (u : ℕ) < 8 := u.isLt
  have hv : (v : ℕ) < 8 := v.isLt
  simp only [toPolyM, Matrix.of_apply, matI3]
  have h3 := hp_mget_map_nat (List.range 64) (fun i => if i / 8 = i % 8 then [1] else [])
    ((u : ℕ) * 8 + (v : ℕ)) (by rw [List.length_range]; omega)
  rw [h3, hp_nthNat_range 64 ((u : ℕ) * 8 + (v : ℕ)) (by omega)]
  show toPoly (if ((u : ℕ) * 8 + (v : ℕ)) / 8 = ((u : ℕ) * 8 + (v : ℕ)) % 8 then [1] else [])
    = (1 : Matrix (Fin 8) (Fin 8) (Polynomial ℤ)) u v
  have h4 : ((u : ℕ) * 8 + (v : ℕ)) / 8 = (u : ℕ) := by omega
  have h5 : ((u : ℕ) * 8 + (v : ℕ)) % 8 = (v : ℕ) := by omega
  rw [h4, h5, Matrix.one_apply]
  by_cases huv : (u : ℕ) = (v : ℕ)
  · have huv' : u = v := Fin.val_injective huv
    simp only [huv', ↓reduceIte, toPoly_cons, toPoly_nil, mul_zero, add_zero,
      hp_mono0, Polynomial.C_1]
  · have huv' : u ≠ v := fun hh => huv (congrArg Fin.val hh)
    simp only [huv, huv', ↓reduceIte, toPoly_nil]

/-! ### B2. the fold extraction laws (pure foldl inductions) -/

/-- The workhorse: if every step of a fold preserves a cell, the fold does. -/
private theorem hp_foldl_mget_preserved (L : List Nat)
    (F : List (List Int) → Nat → List (List Int)) (j : Nat) (N0 : List (List Int)) :
    (∀ t ∈ L, ∀ N, mget (F N t) j = mget N j) → mget (L.foldl F N0) j = mget N0 j := by
  induction L generalizing N0 with
  | nil => intro _; rfl
  | cons t L ih =>
      intro h
      rw [List.foldl_cons, ih (F N0 t) (fun t' ht' N => h t' (List.mem_cons_of_mem t ht') N)]
      exact h t List.mem_cons_self _

/-- The workhorse for lengths: a fold of length-preserving steps preserves length. -/
private theorem hp_foldl_mset_length (L : List Nat)
    (F : List (List Int) → Nat → List (List Int)) (N0 : List (List Int))
    (h : ∀ t N, (F N t).length = N.length) :
    (L.foldl F N0).length = N0.length := by
  induction L generalizing N0 with
  | nil => rfl
  | cons t L ih =>
      rw [List.foldl_cons, ih]
      exact h t N0

/-- One inner mutation: `mset` at `u * 8 + w` (the inner w-fold's step at w). -/
private def innerF (ty : Bool) (M : List (List Int)) (u v : Nat)
    (N'' : List (List Int)) (w : Nat) : List (List Int) :=
  mset N'' (u * 8 + w) (addShift (mget M (u * 8 + v)) (wtU ty v w) (mget N'' (u * 8 + w)) 0)

/-- The middle v-fold's step at v: the full inner w-fold for fixed (u, v). -/
private def middleStep (ty : Bool) (M : List (List Int)) (u v : Nat)
    (N' : List (List Int)) : List (List Int) :=
  (List.range 8).foldl (innerF ty M u v) N'

/-- The outer u-fold's step at u: the full middle v-fold for fixed u. -/
private def outerStep (ty : Bool) (M : List (List Int)) (u : Nat)
    (N : List (List Int)) : List (List Int) :=
  (List.range 8).foldl (fun N' v => middleStep ty M u v N') N

private theorem hp_stepU3_eq (ty : Bool) (M : List (List Int)) :
    stepU3 ty M = (List.range 8).foldl (fun N u => outerStep ty M u N) (List.replicate 64 []) :=
  rfl

private theorem hp_innerF_pres (ty : Bool) (M : List (List Int)) (u v w j : Nat)
    (hne : u * 8 + w ≠ j) (N : List (List Int)) :
    mget (innerF ty M u v N w) j = mget N j :=
  hp_mget_mset_neq N (u * 8 + w) j _ hne

private theorem hp_middleStep_pres (ty : Bool) (M : List (List Int)) (u v u0 w0 : Nat)
    (hu : u ≠ u0) (hw : w0 < 8) (N : List (List Int)) :
    mget (middleStep ty M u v N) (u0 * 8 + w0) = mget N (u0 * 8 + w0) := by
  apply hp_foldl_mget_preserved (List.range 8) (innerF ty M u v) (u0 * 8 + w0) N
  intro t ht N'
  exact hp_innerF_pres ty M u v t (u0 * 8 + w0) (by rw [List.mem_range] at ht; omega) N'

private theorem hp_outerStep_pres (ty : Bool) (M : List (List Int)) (u u0 w0 : Nat)
    (hu : u ≠ u0) (hw : w0 < 8) (N : List (List Int)) :
    mget (outerStep ty M u N) (u0 * 8 + w0) = mget N (u0 * 8 + w0) := by
  apply hp_foldl_mget_preserved (List.range 8)
    (fun N' v => middleStep ty M u v N') (u0 * 8 + w0) N
  intro t ht N'
  exact hp_middleStep_pres ty M u t u0 w0 hu hw N'

private theorem hp_middleStep_length (ty : Bool) (M : List (List Int)) (u v : Nat)
    (N : List (List Int)) : (middleStep ty M u v N).length = N.length :=
  hp_foldl_mset_length (List.range 8) (innerF ty M u v) N
    (fun t N' => hp_mset_length N' (u * 8 + t) _)

private theorem hp_outerStep_length (ty : Bool) (M : List (List Int)) (u : Nat)
    (N : List (List Int)) : (outerStep ty M u N).length = N.length :=
  hp_foldl_mset_length (List.range 8) (fun N' v => middleStep ty M u v N') N
    (fun v N' => hp_middleStep_length ty M u v N')

/-- The inner extraction law: over `range n`, the cell `u * 8 + w0` is mutated exactly
once (at w = w0, which lies in the range) and preserved elsewhere. -/
private theorem hp_inner_range_cell (ty : Bool) (M : List (List Int)) (u v w0 : Nat) :
    ∀ (n : Nat) (N0 : List (List Int)), w0 < n → u * 8 + w0 < N0.length →
    mget ((List.range n).foldl (innerF ty M u v) N0) (u * 8 + w0)
      = addShift (mget M (u * 8 + v)) (wtU ty v w0) (mget N0 (u * 8 + w0)) 0 := by
  intro n
  induction n with
  | zero => intro N0 h hw; omega
  | succ n ih =>
      intro N0 h hL
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      by_cases hw : w0 = n
      · subst hw
        have hXlen : ((List.range w0).foldl (innerF ty M u v) N0).length = N0.length :=
          hp_foldl_mset_length (List.range w0) (innerF ty M u v) N0
            (fun t N => hp_mset_length N (u * 8 + t) _)
        show mget (mset ((List.range w0).foldl (innerF ty M u v) N0) (u * 8 + w0)
            (addShift (mget M (u * 8 + v)) (wtU ty v w0)
              (mget ((List.range w0).foldl (innerF ty M u v) N0) (u * 8 + w0)) 0))
            (u * 8 + w0)
          = addShift (mget M (u * 8 + v)) (wtU ty v w0) (mget N0 (u * 8 + w0)) 0
        rw [hp_mget_mset_same _ _ _ (by omega), hp_foldl_mget_preserved (List.range w0)
          (innerF ty M u v) (u * 8 + w0) N0
          (fun t ht N => hp_innerF_pres ty M u v t (u * 8 + w0)
            (by rw [List.mem_range] at ht; omega) N)]
      · show mget (innerF ty M u v ((List.range n).foldl (innerF ty M u v) N0) n)
          (u * 8 + w0)
        = addShift (mget M (u * 8 + v)) (wtU ty v w0) (mget N0 (u * 8 + w0)) 0
        rw [hp_innerF_pres ty M u v n (u * 8 + w0) (by omega), ih N0 (by omega) hL]

/-- The middle accumulation law: every middle step adds exactly one addShift into the
cell `u * 8 + w0` (at its inner w0-pass), in range order. -/
private theorem hp_middle_acc (ty : Bool) (M : List (List Int)) (u w0 : Nat) (hw : w0 < 8) :
    ∀ (L : List Nat) (N0 : List (List Int)), u * 8 + w0 < N0.length →
      ∀ (start : List Int), mget N0 (u * 8 + w0) = start →
      mget (L.foldl (fun N' v => middleStep ty M u v N') N0) (u * 8 + w0)
        = L.foldl (fun cell v => addShift (mget M (u * 8 + v)) (wtU ty v w0) cell 0) start := by
  intro L
  induction L with
  | nil => intro N0 hL start h; exact h
  | cons v L ih =>
      intro N0 hL start h
      have hL' : u * 8 + w0 < (middleStep ty M u v N0).length := by
        rw [hp_middleStep_length]; exact hL
      have hstep : mget (middleStep ty M u v N0) (u * 8 + w0)
          = addShift (mget M (u * 8 + v)) (wtU ty v w0) start 0 := by
        show mget ((List.range 8).foldl (innerF ty M u v) N0) (u * 8 + w0)
          = addShift (mget M (u * 8 + v)) (wtU ty v w0) start 0
        rw [hp_inner_range_cell ty M u v w0 8 N0 hw hL, h]
      show mget (L.foldl (fun N' v => middleStep ty M u v N')
          (middleStep ty M u v N0)) (u * 8 + w0)
        = L.foldl (fun cell v => addShift (mget M (u * 8 + v)) (wtU ty v w0) cell 0)
            (addShift (mget M (u * 8 + v)) (wtU ty v w0) start 0)
      exact ih (middleStep ty M u v N0) hL' _ hstep

/-- The outer extraction law: over `range n`, the row u0's cell `u0 * 8 + w0` receives
exactly the middle accumulation (at u = u0) and every other row's steps preserve it. -/
private theorem hp_outer_range_cell (ty : Bool) (M : List (List Int)) (u0 w0 : Nat)
    (hu0 : u0 < 8) (hw0 : w0 < 8) :
    ∀ (n : Nat) (N0 : List (List Int)), u0 < n → u0 * 8 + w0 < N0.length →
    mget ((List.range n).foldl (fun N u => outerStep ty M u N) N0) (u0 * 8 + w0)
      = (List.range 8).foldl
          (fun cell v => addShift (mget M (u0 * 8 + v)) (wtU ty v w0) cell 0)
          (mget N0 (u0 * 8 + w0)) := by
  intro n
  induction n with
  | zero => intro N0 h hL; omega
  | succ n ih =>
      intro N0 h hL
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      by_cases hu : u0 = n
      · subst hu
        have hXlen : ((List.range u0).foldl (fun N u => outerStep ty M u N) N0).length
            = N0.length :=
          hp_foldl_mset_length (List.range u0) (fun N u => outerStep ty M u N) N0
            (fun t N => hp_outerStep_length ty M t N)
        show mget ((List.range 8).foldl (fun N' v => middleStep ty M u0 v N')
            ((List.range u0).foldl (fun N u => outerStep ty M u N) N0)) (u0 * 8 + w0)
          = (List.range 8).foldl
              (fun cell v => addShift (mget M (u0 * 8 + v)) (wtU ty v w0) cell 0)
              (mget N0 (u0 * 8 + w0))
        rw [hp_middle_acc ty M u0 w0 hw0 (List.range 8)
          ((List.range u0).foldl (fun N u => outerStep ty M u N) N0) (by omega)
          (mget ((List.range u0).foldl (fun N u => outerStep ty M u N) N0) (u0 * 8 + w0)) rfl,
          hp_foldl_mget_preserved (List.range u0) (fun N u => outerStep ty M u N)
            (u0 * 8 + w0) N0
            (fun t ht N => hp_outerStep_pres ty M t u0 w0
              (by rw [List.mem_range] at ht; omega) hw0 N)]
      · show mget (outerStep ty M n ((List.range n).foldl (fun N u => outerStep ty M u N) N0))
          (u0 * 8 + w0)
        = (List.range 8).foldl
            (fun cell v => addShift (mget M (u0 * 8 + v)) (wtU ty v w0) cell 0)
            (mget N0 (u0 * 8 + w0))
        rw [hp_outerStep_pres ty M n u0 w0 (by omega) hw0 _, ih N0 (by omega) hL]

/-- The full cell extraction for one uniform step of the family. -/
private theorem hp_stepU3_cell (ty : Bool) (M : List (List Int)) (u0 w0 : Nat)
    (hu0 : u0 < 8) (hw0 : w0 < 8) :
    mget (stepU3 ty M) (u0 * 8 + w0)
      = (List.range 8).foldl
          (fun cell v => addShift (mget M (u0 * 8 + v)) (wtU ty v w0) cell 0) [] := by
  have hrlen : (List.replicate 64 ([] : List Int)).length = 64 := by simp
  rw [hp_stepU3_eq ty M, hp_outer_range_cell ty M u0 w0 hu0 hw0 8 (List.replicate 64 [])
    (by omega) (by omega), hp_mget_replicate 64 (u0 * 8 + w0) [] (by omega)]

/-! ### B3. the sum-side conversions (foldl to Finset to Fin) -/

private theorem hp_foldl_add_acc (L : List Nat) (F : Nat → Polynomial ℤ) (p : Polynomial ℤ) :
    L.foldl (fun q t => q + F t) p = p + L.foldl (fun q t => q + F t) 0 := by
  induction L generalizing p with
  | nil => rw [List.foldl_nil, List.foldl_nil, add_zero]
  | cons h L ih =>
      simp only [List.foldl_cons]
      rw [zero_add, ih (p + F h), ih (F h), add_assoc]

private theorem hp_toPoly_addShift_foldl (A : Nat → List Int) (c : Nat → Nat) :
    ∀ (L : List Nat) (start : List Int),
    toPoly (L.foldl (fun cell t => addShift (A t) (c t) cell 0) start)
      = toPoly start + L.foldl
          (fun q t => q + (toPoly (A t) * (Polynomial.X : Polynomial ℤ) ^ c t)) 0 := by
  intro L
  induction L with
  | nil =>
      intro start
      rw [List.foldl_nil, List.foldl_nil, add_zero]
  | cons h L ih =>
      intro start
      simp only [List.foldl_cons]
      rw [ih (addShift (A h) (c h) start 0), toPoly_addShift, Nat.zero_add,
        mul_comm ((Polynomial.X : Polynomial ℤ) ^ c h) (toPoly (A h)), zero_add,
        hp_foldl_add_acc L _ (toPoly (A h) * (Polynomial.X : Polynomial ℤ) ^ c h), add_assoc]

private theorem hp_foldl_range_sum (F : Nat → Polynomial ℤ) (n : Nat) :
    (List.range n).foldl (fun q t => q + F t) 0 = ∑ t ∈ Finset.range n, F t := by
  induction n with
  | zero =>
      simp only [List.range_zero, List.foldl_nil, Finset.range_zero, Finset.sum_empty]
  | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
        Finset.sum_range_succ]

/-- One uniform step of the family, in matrix form: the DP step IS multiplication by
the column-transfer matrix. -/
theorem toPolyM_stepU3 (ty : Bool) (M : List (List Int)) :
    toPolyM (stepU3 ty M) = toPolyM M * colStep3 ty := by
  apply Matrix.ext
  intro u v
  have hu : (u : ℕ) < 8 := u.isLt
  have hv : (v : ℕ) < 8 := v.isLt
  rw [Matrix.mul_apply]
  simp only [toPolyM, Matrix.of_apply, colStep3]
  rw [hp_stepU3_cell ty M (u : ℕ) (v : ℕ) (by omega) (by omega),
    hp_toPoly_addShift_foldl (fun t => mget M ((u : ℕ) * 8 + t))
      (fun t => wtU ty t (v : ℕ)) (List.range 8) [],
    toPoly_nil, zero_add, hp_foldl_range_sum]
  exact (Fin.sum_univ_eq_sum_range (fun t => toPoly (mget M ((u : ℕ) * 8 + t)) * (Polynomial.X : Polynomial ℤ) ^ wtU ty t (v : ℕ)) 8).symm

private theorem hp_bookAt_range (tx ty : Bool) (M : List (List Int)) :
    ∀ (n : Nat) (out : List Int),
    toPoly ((List.range n).foldl (fun out u =>
        (List.range 8).foldl (fun out' v =>
          addShift (mget M (u * 8 + v)) (wtC tx ty v u) out' 0) out) out)
      = toPoly out + ∑ t ∈ Finset.range n, ∑ v ∈ Finset.range 8,
          toPoly (mget M (t * 8 + v)) * (Polynomial.X : Polynomial ℤ) ^ (wtC tx ty v t) := by
  intro n
  induction n with
  | zero =>
      intro out
      simp only [List.range_zero, List.foldl_nil, Finset.range_zero, Finset.sum_empty]
      rw [add_zero]
  | succ n ih =>
      intro out
      rw [List.range_succ (n := n), List.foldl_append, List.foldl_cons, List.foldl_nil]
      show toPoly ((List.range 8).foldl (fun out' v =>
          addShift (mget M (n * 8 + v)) (wtC tx ty v n) out' 0)
          ((List.range n).foldl (fun out u =>
            (List.range 8).foldl (fun out' v =>
              addShift (mget M (u * 8 + v)) (wtC tx ty v u) out' 0) out) out))
        = toPoly out + ∑ t ∈ Finset.range (n + 1), ∑ v ∈ Finset.range 8,
            toPoly (mget M (t * 8 + v)) * (Polynomial.X : Polynomial ℤ) ^ (wtC tx ty v t)
      rw [hp_toPoly_addShift_foldl (fun v => mget M (n * 8 + v)) (fun v => wtC tx ty v n)
          (List.range 8)
          ((List.range n).foldl (fun out u =>
            (List.range 8).foldl (fun out' v =>
              addShift (mget M (u * 8 + v)) (wtC tx ty v u) out' 0) out) out),
        hp_foldl_range_sum, ih out, Finset.sum_range_succ _ n, add_assoc]


/-- The ladder book at the current power, in matrix form: the DP contraction IS the
twisted trace. -/
theorem toPoly_bookAt (tx ty : Bool) (M : List (List Int)) :
    toPoly (bookAt tx ty M) = (toPolyM M * colClose3 ty tx).trace := by
  have hL : toPoly ((List.range 8).foldl (fun out u =>
      (List.range 8).foldl (fun out' v =>
        addShift (mget M (u * 8 + v)) (wtC tx ty v u) out' 0) out) [])
    = ∑ t ∈ Finset.range 8, ∑ v ∈ Finset.range 8,
        toPoly (mget M (t * 8 + v)) * (Polynomial.X : Polynomial ℤ) ^ (wtC tx ty v t) := by
    rw [hp_bookAt_range tx ty M 8 [], toPoly_nil, zero_add]
  simp only [bookAt]
  rw [hL]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, toPolyM, Matrix.of_apply, colClose3]
  symm
  rw [Fin.sum_univ_eq_sum_range (fun t => ∑ v : Fin 8, toPoly (mget M (t * 8 + (v : ℕ))) * (Polynomial.X : Polynomial ℤ) ^ wtC tx ty (v : ℕ) t) 8]
  exact Finset.sum_congr rfl fun t _ =>
    Fin.sum_univ_eq_sum_range (fun v => toPoly (mget M (t * 8 + v)) * (Polynomial.X : Polynomial ℤ) ^ wtC tx ty v t) 8


/-- The power chain: iterating the DP step from the identity mirrors the matrix
power, by induction on k. -/
def iterStep (ty : Bool) (M : List (List Int)) : Nat → List (List Int)
  | 0 => M
  | k + 1 => stepU3 ty (iterStep ty M k)

theorem toPolyM_iterStep (ty : Bool) (M : List (List Int)) (k : Nat) :
    toPolyM (iterStep ty M k) = toPolyM M * (colStep3 ty) ^ k := by
  induction k with
  | zero =>
      show toPolyM M = toPolyM M * (colStep3 ty) ^ 0
      rw [pow_zero, mul_one]
  | succ k ih =>
      show toPolyM (stepU3 ty (iterStep ty M k)) = toPolyM M * (colStep3 ty) ^ (k + 1)
      rw [toPolyM_stepU3, ih, pow_succ, ← mul_assoc]

/-! ### C. The R293 bridge: the DP sweep IS the twisted trace -/

/-- The book list gathered by the ladder: `booksAt ty tx M n` holds the book at
power 0 first, then power 1, ..., power n - 1 — exactly the `rowOf` indexing the
sweep exposes. -/
private def booksAt (ty tx : Bool) (M : List (List Int)) : Nat → List (List Int)
  | 0 => []
  | k + 1 => bookAt tx ty M :: booksAt ty tx (stepU3 ty M) k

/-- The first accumulator of the sweep collects the `tx = false` books, oldest
power last; the base case's `reverse` turns it into power order. -/
private theorem hp_go3_fst (ty : Bool) :
    ∀ (n : Nat) (M : List (List Int)) (a b : List (List Int)),
      (go3 ty n M a b).1 = a.reverse ++ booksAt ty false M n := by
  intro n
  induction n with
  | zero =>
      intro M a b
      show a.reverse = a.reverse ++ []
      rw [List.append_nil]
  | succ n ih =>
      intro M a b
      show (go3 ty n (stepU3 ty M) (bookAt false ty M :: a)
          (bookAt true ty M :: b)).1
        = a.reverse ++ (bookAt false ty M :: booksAt ty false (stepU3 ty M) n)
      rw [ih (stepU3 ty M) (bookAt false ty M :: a) (bookAt true ty M :: b),
        List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]

/-- The second accumulator of the sweep collects the `tx = true` books. -/
private theorem hp_go3_snd (ty : Bool) :
    ∀ (n : Nat) (M : List (List Int)) (a b : List (List Int)),
      (go3 ty n M a b).2 = b.reverse ++ booksAt ty true M n := by
  intro n
  induction n with
  | zero =>
      intro M a b
      show b.reverse = b.reverse ++ []
      rw [List.append_nil]
  | succ n ih =>
      intro M a b
      show (go3 ty n (stepU3 ty M) (bookAt false ty M :: a)
          (bookAt true ty M :: b)).2
        = b.reverse ++ (bookAt true ty M :: booksAt ty true (stepU3 ty M) n)
      rw [ih (stepU3 ty M) (bookAt false ty M :: a) (bookAt true ty M :: b),
        List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]

/-- One more step of the DP chain is one more matrix power. -/
private theorem hp_iterStep_step (ty : Bool) (M : List (List Int)) (k : Nat) :
    iterStep ty (stepU3 ty M) k = iterStep ty M (k + 1) := by
  induction k with
  | zero => simp only [iterStep]
  | succ k ih => simp only [iterStep, ih]

/-- The k-th row of the gathered book list is the book at power k. -/
private theorem hp_rowOf_booksAt (ty tx : Bool) :
    ∀ (M : List (List Int)) (k n : Nat), k < n →
      rowOf (booksAt ty tx M n) k = bookAt tx ty (iterStep ty M k) := by
  intro M k
  induction k generalizing M with
  | zero =>
      intro n h
      cases n with
      | zero => omega
      | succ m => simp only [booksAt, rowOf, iterStep]
  | succ k ih =>
      intro n h
      cases n with
      | zero => omega
      | succ m =>
          simp only [booksAt, rowOf]
          rw [ih (stepU3 ty M) m (Nat.lt_of_succ_lt_succ h),
            hp_iterStep_step ty M k]

/-- **The R293 bridge.** The ladder book at power k, read off the `List Int` DP
sweep, IS the twisted trace `book (colStep3 ty) (colClose3 ty tx) k` of the
matrix power: the DP contraction equals the symbolic trace for EVERY ladder
index k, by pure induction — zero `decide`, zero kernel recompute. -/
theorem r293_dp_eq_trace (tx ty : Bool) (k : Nat) :
    toPoly (bookAt tx ty (iterStep ty matI3 k))
      = book (colStep3 ty) (colClose3 ty tx) k := by
  rw [toPoly_bookAt, toPolyM_iterStep, toPolyM_matI3, one_mul]
  rfl

/-- The pp sweep row at ladder index k is the pp twisted trace at power k. -/
theorem r293_sweep_pp (k : Nat) (hk : k < 11) :
    toPoly (rowOf ppB k) = book (colStep3 false) (colClose3 false false) k := by
  have hpp : ppB = booksAt false false matI3 11 := by
    delta ppB sweepF3
    rw [hp_go3_fst, List.reverse_nil, List.nil_append]
  rw [hpp, hp_rowOf_booksAt false false matI3 k 11 hk, r293_dp_eq_trace false false k]

/-- The p10 sweep row at ladder index k is the p10 twisted trace at power k. -/
theorem r293_sweep_p10 (k : Nat) (hk : k < 11) :
    toPoly (rowOf p10B k) = book (colStep3 false) (colClose3 false true) k := by
  have hp : p10B = booksAt false true matI3 11 := by
    delta p10B sweepF3
    rw [hp_go3_snd, List.reverse_nil, List.nil_append]
  rw [hp, hp_rowOf_booksAt false true matI3 k 11 hk, r293_dp_eq_trace true false k]

/-- The p01 sweep row at ladder index k is the p01 twisted trace at power k. -/
theorem r293_sweep_p01 (k : Nat) (hk : k < 11) :
    toPoly (rowOf p01B k) = book (colStep3 true) (colClose3 true false) k := by
  have hp : p01B = booksAt true false matI3 11 := by
    delta p01B sweepT3
    rw [hp_go3_fst, List.reverse_nil, List.nil_append]
  rw [hp, hp_rowOf_booksAt true false matI3 k 11 hk, r293_dp_eq_trace false true k]

/-- The p11 sweep row at ladder index k is the p11 twisted trace at power k. -/
theorem r293_sweep_p11 (k : Nat) (hk : k < 11) :
    toPoly (rowOf p11B k) = book (colStep3 true) (colClose3 true true) k := by
  have hp : p11B = booksAt true true matI3 11 := by
    delta p11B sweepT3
    rw [hp_go3_snd, List.reverse_nil, List.nil_append]
  rw [hp, hp_rowOf_booksAt true true matI3 k 11 hk, r293_dp_eq_trace true true k]

/-- The checked pp census book at power 2 IS the pp twisted trace of the
square — the R292 `decide` seam, now sealed symbolically. -/
theorem r293_pp_json_trace :
    toPoly bookPpp3 = book (colStep3 false) (colClose3 false false) 2 := by
  rw [← r292_l3_pp_json, toPoly_trimI, r293_sweep_pp 2 (by omega)]

/-- The checked p10 census book at power 2 IS the p10 twisted trace. -/
theorem r293_p10_json_trace :
    toPoly bookP10_3 = book (colStep3 false) (colClose3 false true) 2 := by
  rw [← r292_l3_p10_json, toPoly_trimI, r293_sweep_p10 2 (by omega)]

/-- The checked p01 census book at power 2 IS the p01 twisted trace (same
polynomial as p10, by the R292 symmetry). -/
theorem r293_p01_json_trace :
    toPoly bookP10_3 = book (colStep3 true) (colClose3 true false) 2 := by
  rw [← r292_l3_p01_json, toPoly_trimI, r293_sweep_p01 2 (by omega)]

/-- The checked p11 census book at power 2 IS the p11 twisted trace. -/
theorem r293_p11_json_trace :
    toPoly bookP11_3 = book (colStep3 true) (colClose3 true true) 2 := by
  rw [← r292_l3_p11_json, toPoly_trimI, r293_sweep_p11 2 (by omega)]

/-- The pure-power reading: the pp book row at k is the trace of the (k+1)-st
power — `r292_pp_pure_power` reached through the bridge, purely symbolically. -/
theorem r293_pp_pure (k : Nat) (hk : k < 11) :
    toPoly (rowOf ppB k) = ((colStep3 false) ^ (k + 1)).trace := by
  rw [r293_sweep_pp k hk, r292_pp_pure_power]

/-! ### Notary: the R293 census, standard axioms only. -/

#print axioms toPoly_monoRow
#print axioms toPoly_padd
#print axioms toPoly_pscale
#print axioms toPoly_pmul
#print axioms toPoly_iadd
#print axioms toPoly_addShift
#print axioms toPoly_trimI
#print axioms toPolyM_matI3
#print axioms toPolyM_stepU3
#print axioms toPoly_bookAt
#print axioms toPolyM_iterStep
#print axioms r293_dp_eq_trace
#print axioms r293_sweep_pp
#print axioms r293_sweep_p10
#print axioms r293_sweep_p01
#print axioms r293_sweep_p11
#print axioms r293_pp_json_trace
#print axioms r293_p10_json_trace
#print axioms r293_p01_json_trace
#print axioms r293_p11_json_trace
#print axioms r293_pp_pure

end DPTraceBridge
