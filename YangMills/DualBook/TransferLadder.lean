/-
R292 — THE TRANSFER LADDER (the uniformity-in-L groundwork, first stone)

YangMills/DualBook/TransferLadder.lean — namespace TransferLadder — baseline 2d8996e
(R291, 107/107 green, notary 7/7 clean) — +1 import to FullComposite expecting 108/108.

THE STONE. The R250 strip certificates (WCertRunner, receipt hash c63587d0) censused the
BC-sector books at SQUARES Lx = Ly = L only, L = 3..8. R292 rules the rung UNDER that
census: for FIXED Ly, the slab books

    book k := Tr(M ^ k * N),

of the Ising column-transfer family (states = the 2 ^ Ly column bit-patterns, entry
X ^ (V a + popc (a xor b), the y-wall weight V picked by ty, the closing x-wrap step N
twisted by tx) form ONE linearly recurrent sequence in the ladder index k:

  (A) any monic annihilator of M drives the recurrence
        book (k + d) + sum i < d, c i * book (k + i) = 0
      carried as a NAMED HYPOTHESIS (the R283 pattern — first principles, zero
      Mathlib name risk), with the Cayley-Hamilton instance isolated to ONE
      corollary line (`book_charpoly_recurrence`, the only charpoly plumbing);
  (B) the whole infinite ladder collapses to the companion orbit
        v (k + 1) = C * v (k),  v k j = book (k + j)
      the Phase 2 certificate object (one finite matrix carries every scale);
  (C) at tx = 0 the closing step IS the step (`rfl`), so the pp/p01 books are pure
      powers: book k = Tr (M ^ (k + 1)) — the R250 Ppp/Pap correspondence.

THE L=3 ANCHOR (kernel-decided teeth, the R250 house pattern). The concrete family at
Ly = 3 is ported as pure structural recursion (no `partial`, no `Array`, no `while` —
kernel-evaluable), and three decide batteries certify, in the Lean kernel itself:
  - the DP books at ladder index k = 2 are byte-equal (after trimming) to the R250
    vaulted tables r250_books_L3.json (Ppp, P10/P01, P11) — the census anchor;
  - the node-computed exact annihilators ann0/ann1 (the Newton charpolys of the two
    step matrices S(3, ty), Z[X]-exact, preflight hash c1261345) both annihilate the
    monomial step matrices (`r292_l3_ann_holds`) and drive the ladder recurrence on
    the DP books at k = 0, 1, 2, together with the companion orbit collapse;
  - the four sector books sum to 2 ^ 9 = 512 each (the configuration count).
The symmetry P10 = P01 falls out of the two JSON teeth (both certify against the same
literal), so `r292_l3_symmetry` is derived WITHOUT a third kernel sweep.

HONEST BORDERS (named debts, receipted in TransferLadder_R292_receipt.txt).
1. The DP-vs-matrix bridge (DP books = Tr(S^k T) symbolically) is certified
   numerically by the preflight at Ly = 3, 4, 5 (byte-equal, all four sectors) but
   is not yet a Lean lemma — the DP-equals-trace seam is the next rung's candidate.
2. ann0/ann1 are the node's Newton charpolys; the kernel certifies they annihilate
   the step matrices and drive the ladder. The Lean-level identity
   "ann = (colStep3 ty).charpoly's coefficients" is named debt (a Newton port or an
   8x8 Z[X] charpoly certificate would seal it).
3. The W t-book family (htSucc) is out of scope per the R292 ruling.
4. The teeth are the Ly = 3 anchor; the preflight carries the recurrence machinery
   numerically at Ly = 4..6 (all four sectors at x0 in {1,2,3}; Ly=6 Ppp+Paa) and the
   DP-lineage book equality at Ly = 3..8 (hash-commit tied to the R250 receipt).

HOUSE RULES. 0 errors, 0 warnings, 0 sorry, standard axioms
[propext, Classical.choice, Quot.sound] only. No native_decide; the two sweep teeth
are kernel `decide` (structural recursion only, ~10^8 reductions, one-time compile
cost of order a minute). Import Mathlib only — this module leans on nothing else.
-/

import Mathlib

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace TransferLadder

/-! ## Section A — the abstract ladder (first principles) -/

section Abstract

variable {m : Type*} [Fintype m] [DecidableEq m] {R : Type*} [CommRing R]

/-- The ladder book: the twisted trace `Tr(M ^ k * N)` of ONE column-transfer pair. -/
def book (M N : Matrix m m R) (k : ℕ) : R := (M ^ k * N).trace

/-- The pure-power collapse: when the closing step IS the step (tx = 0), the book is
just a power trace — the pp sector's ladder is `Tr(M ^ (k + 1))`. -/
theorem book_pure_power (M : Matrix m m R) (k : ℕ) : book M M k = (M ^ (k + 1)).trace := by
  simp only [book, ← pow_succ]

omit [DecidableEq m] in
/-- Trace cyclicity, the one Mathlib fact the ladder stands on
(fallback: entrywise `Matrix.mul_apply` + `Finset.sum_comm` + `mul_comm`). -/
private lemma trace_mul_comm' (A B : Matrix m m R) : (A * B).trace = (B * A).trace :=
  Matrix.trace_mul_comm A B

omit [DecidableEq m] in
/-- Brute trace linearity, entrywise (fallback names: `Matrix.trace_add`,
`Matrix.trace_smul`, `Matrix.trace_zero`). -/
private lemma trace_add' (A B : Matrix m m R) : (A + B).trace = A.trace + B.trace := by
  simp [Matrix.trace, Finset.sum_add_distrib]

omit [DecidableEq m] in
private lemma trace_smul' (c : R) (A : Matrix m m R) : (c • A).trace = c * A.trace := by
  simp [Matrix.trace, Finset.mul_sum]

omit [DecidableEq m] in
private lemma trace_zero' : (0 : Matrix m m R).trace = 0 := by
  simp [Matrix.trace]

omit [DecidableEq m] in
private lemma trace_sum_smul' (S : Finset ℕ) (f : ℕ → Matrix m m R) (c : ℕ → R) :
    (∑ i ∈ S, c i • f i).trace = ∑ i ∈ S, c i * (f i).trace := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a _ ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, trace_add', trace_smul', ih]

/-- THE MAIN LADDER LAW. Any annihilator of the step matrix drives a linear recurrence
on the twisted-trace books — the whole infinite book sequence is pinned by one
matrix's worth of data. The annihilator enters as a NAMED HYPOTHESIS (the R283
pattern); nothing here depends on Cayley-Hamilton or on a charpoly API. -/
theorem annihilator_recurrence (M N : Matrix m m R) {d : ℕ} (c : ℕ → R)
    (hann : M ^ d + ∑ i ∈ Finset.range d, c i • M ^ i = 0) (k : ℕ) :
    book M N (k + d) + ∑ i ∈ Finset.range d, c i * book M N (k + i) = 0 := by
  -- every book factors through the trace cycle: book (k + j) = Tr((M^j N) M^k)
  have key : ∀ j : ℕ, book M N (k + j) = ((M ^ j * N) * M ^ k).trace := by
    intro j
    rw [book, pow_add, Matrix.mul_assoc, trace_mul_comm']
  -- distribute the annihilator across the product, then use trace linearity
  have e1 : ∀ i ∈ Finset.range d,
      (c i • M ^ i) * (N * M ^ k) = c i • ((M ^ i * N) * M ^ k) := by
    intro i _
    rw [smul_mul_assoc, ← Matrix.mul_assoc]
  have e2 : (M ^ d + ∑ i ∈ Finset.range d, c i • M ^ i) * (N * M ^ k)
      = (M ^ d * N) * M ^ k + ∑ i ∈ Finset.range d, c i • ((M ^ i * N) * M ^ k) := by
    rw [Matrix.add_mul, Finset.sum_mul, Finset.sum_congr rfl e1, Matrix.mul_assoc]
  calc book M N (k + d) + ∑ i ∈ Finset.range d, c i * book M N (k + i)
      = ((M ^ d * N) * M ^ k).trace + ∑ i ∈ Finset.range d, c i * ((M ^ i * N) * M ^ k).trace := by
        rw [key d]; simp only [key]
    _ = ((M ^ d + ∑ i ∈ Finset.range d, c i • M ^ i) * (N * M ^ k)).trace := by
        rw [e2, trace_add', trace_sum_smul']
    _ = (0 * (N * M ^ k)).trace := by rw [hann]
    _ = 0 := by rw [zero_mul, trace_zero']

/-- The companion matrix of `c` (last row the negated coefficients, subdiagonal
ones): the finite object that carries the whole infinite ladder. -/
def companion {d : ℕ} (c : ℕ → R) : Matrix (Fin d) (Fin d) R :=
  Matrix.of fun j i =>
    if (j : ℕ) + 1 < d then (if (i : ℕ) = (j : ℕ) + 1 then 1 else 0) else -c (i : ℕ)

/-- THE ORBIT COLLAPSE (the Phase 2 certificate object). The book window vectors
`v k j = book (k + j)` satisfy `v (k + 1) = C * v (k)`: the entire ladder is ONE
companion orbit — every scale's book determined by the previous window, with no
reference to the (exponentially large) transfer matrices. -/
theorem companion_orbit (M N : Matrix m m R) {d : ℕ} (c : ℕ → R)
    (hann : M ^ d + ∑ i ∈ Finset.range d, c i • M ^ i = 0) (k : ℕ) :
    ∀ j : Fin d, ∑ i : Fin d, companion c j i * book M N (k + (i : ℕ))
      = book M N (k + 1 + (j : ℕ)) := by
  intro j
  have hrw := annihilator_recurrence M N c hann k
  by_cases hj : (j : ℕ) + 1 < d
  · -- interior row: only i = j + 1 carries a 1
    rw [Finset.sum_eq_single_of_mem (⟨(j : ℕ) + 1, by omega⟩ : Fin d) (Finset.mem_univ _)
      (fun i _ hne => by
        have h0 : companion c j i = 0 := by
          have hne' : (i : ℕ) ≠ (j : ℕ) + 1 := fun h => hne (Fin.val_injective h)
          simp only [companion, Matrix.of_apply, hj, hne', ↓reduceIte]
        rw [h0, zero_mul])]
    simp only [companion, Matrix.of_apply, hj, ↓reduceIte, one_mul]
    exact congrArg (book M N) (by omega)
  · -- the last row: the recurrence itself
    have hlast : (j : ℕ) + 1 = d := by omega
    have hrow : ∀ i : Fin d, companion c j i = -c (i : ℕ) := fun i => by
      simp only [companion, Matrix.of_apply, hj, ↓reduceIte]
    rw [Finset.sum_congr rfl (fun i _ => by rw [hrow i, neg_mul]), Finset.sum_neg_distrib]
    have hs : ∑ i : Fin d, c (i : ℕ) * book M N (k + (i : ℕ))
        = ∑ i ∈ Finset.range d, c i * book M N (k + i) :=
      Fin.sum_univ_eq_sum_range (fun i => c i * book M N (k + i)) d
    rw [hs, ← eq_neg_of_add_eq_zero_left hrw]  -- R6: sum_univ/range bridge
    exact congrArg (book M N) (by omega)

/-- THE CAYLEY-HAMILTON INSTANCE (the only charpoly plumbing in the module; R1 in
the receipt's risk ladder). The characteristic polynomial of the step matrix is an
annihilator, so the abstract ladder applies with its coefficients. -/
theorem book_charpoly_recurrence [Nontrivial R] (M N : Matrix m m R) (k : ℕ) :
    book M N (k + M.charpoly.natDegree)
      + ∑ i ∈ Finset.range M.charpoly.natDegree, M.charpoly.coeff i * book M N (k + i) = 0 := by
  have hmonic : M.charpoly.Monic := Matrix.charpoly_monic M
  have hne : M.charpoly ≠ 0 := hmonic.ne_zero
  have h0 : M.charpoly.aeval M = 0 := Matrix.aeval_self_charpoly M
  rw [Polynomial.aeval_eq_sum_range] at h0
  rw [Finset.sum_range_succ, hmonic.coeff_natDegree, one_smul, add_comm] at h0
  -- bridge the aeval sum (algebra-mul shaped) to the smul-shaped annihilator
  have hann : M ^ M.charpoly.natDegree
      + ∑ i ∈ Finset.range M.charpoly.natDegree, M.charpoly.coeff i • M ^ i = 0 := by
    simpa only [Algebra.smul_def] using h0
  exact annihilator_recurrence M N M.charpoly.coeff hann k

end Abstract

/-! ## Section B — the concrete Ising column-transfer family at Ly = 3 -/

section Family

/-! ### B1. the family weights (structural, kernel-safe) -/

/-- Bit `k` of the state `s` (a column of Ly = 3 bits). -/
def bit3 (s k : ℕ) : Bool := (s / 2 ^ k) % 2 == 1

/-- Population count over the 3 bits. -/
def popc3 (s : Nat) : Nat :=
  (if bit3 s 0 then 1 else 0) + (if bit3 s 1 then 1 else 0) + (if bit3 s 2 then 1 else 0)

/-- Broken periodic y-walls around the 3-cycle (an odd cycle cannot break all 3). -/
def vb3 (s : Nat) : Nat :=
  (if bit3 s 0 != bit3 s 1 then 1 else 0) + (if bit3 s 1 != bit3 s 2 then 1 else 0)
    + (if bit3 s 2 != bit3 s 0 then 1 else 0)

/-- Broken twisted y-walls: the y-wrap counts ALIGNED pairs as broken. -/
def vbTw3 (s : Nat) : Nat :=
  (if bit3 s 0 != bit3 s 1 then 1 else 0) + (if bit3 s 1 != bit3 s 2 then 1 else 0)
    + (if bit3 s 2 == bit3 s 0 then 1 else 0)

/-- The y-wall weight of state `s` in the ty sector. -/
def vwall3 (ty : Bool) (s : Nat) : Nat := if ty then vbTw3 s else vb3 s

/-- The uniform step weight: X ^ (V a + popc (a xor b)). -/
def wtU (ty : Bool) (a b : Nat) : Nat := vwall3 ty a + popc3 (a ^^^ b)

/-- The twist-closed step weight: the closing x-wrap breaks ALIGNED pairs when tx. -/
def wtC (tx ty : Bool) (a b : Nat) : Nat :=
  vwall3 ty a + (if tx then 3 - popc3 (a ^^^ b) else popc3 (a ^^^ b))

/-- At tx = 0 the closing step IS the step — the pure-power bridge, by `rfl`. -/
theorem wtC_false (ty : Bool) (a b : Nat) : wtC false ty a b = wtU ty a b := rfl

/-- The matrix family view (connects to Section A; entries are monomials). -/
noncomputable def colStep3 (ty : Bool) : Matrix (Fin 8) (Fin 8) (Polynomial ℤ) :=
  Matrix.of fun a b => (Polynomial.X : Polynomial ℤ) ^ wtU ty a.val b.val

noncomputable def colClose3 (ty tx : Bool) : Matrix (Fin 8) (Fin 8) (Polynomial ℤ) :=
  Matrix.of fun a b => (Polynomial.X : Polynomial ℤ) ^ wtC tx ty a.val b.val

theorem colClose3_false (ty : Bool) : colClose3 ty false = colStep3 ty := rfl

/-- The pp/p01 ladders are pure power traces (Section A + the `rfl` bridge). -/
theorem r292_pp_pure_power (ty : Bool) (k : ℕ) :
    book (colStep3 ty) (colClose3 ty false) k = ((colStep3 ty) ^ (k + 1)).trace :=
  book_pure_power _ k

/-- The family's Cayley-Hamilton instance (Section A, one line). -/
theorem r292_family_charpoly_recurrence (ty tx : Bool) (k : ℕ) :
    book (colStep3 ty) (colClose3 ty tx) (k + (colStep3 ty).charpoly.natDegree)
      + ∑ i ∈ Finset.range (colStep3 ty).charpoly.natDegree,
          (colStep3 ty).charpoly.coeff i * book (colStep3 ty) (colClose3 ty tx) (k + i) = 0 :=
  book_charpoly_recurrence _ _ k

/-! ### B2. the exact book machinery over `List Int` (the R250 house pattern) -/

/-- Monomial row `X ^ e` as a coefficient list (index = power). -/
def monoRow (e : Nat) : List Int := List.replicate e 0 ++ [1]

def iget : List Int → Nat → Int
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: t, k + 1 => iget t k

/-- Add `v` at index `k`, extending with zeros past the end. -/
def iadd : List Int → Nat → Int → List Int
  | [], 0, v => [v]
  | [], k + 1, v => 0 :: iadd [] k v
  | a :: t, 0, v => (a + v) :: t
  | a :: t, k + 1, v => a :: iadd t k v

/-- Add the shifted row `src * X ^ c` into `dst` (walks `src` by index). -/
def addShift : List Int → Nat → List Int → Nat → List Int
  | [], _, dst, _ => dst
  | s :: st, c, dst, e => addShift st c (iadd dst (e + c) s) (e + 1)

def mget : List (List Int) → Nat → List Int
  | [], _ => []
  | a :: _, 0 => a
  | _ :: t, k + 1 => mget t k

def mset : List (List Int) → Nat → List Int → List (List Int)
  | [], _, _ => []
  | _ :: t, 0, v => v :: t
  | a :: t, k + 1, v => a :: mset t k v

def rowOf : List (List Int) → Nat → List Int
  | [], _ => []
  | a :: _, 0 => a
  | _ :: t, k + 1 => rowOf t k

def powOf : List (List (List Int)) → Nat → List (List Int)
  | [], _ => []
  | a :: _, 0 => a
  | _ :: t, k + 1 => powOf t k

/-- One uniform transfer step of the 8x8 family (flat 64 cells, index u * 8 + v). -/
def stepU3 (ty : Bool) (M : List (List Int)) : List (List Int) :=
  (List.range 8).foldl (fun N u =>
    (List.range 8).foldl (fun N' v =>
      (List.range 8).foldl (fun N'' w =>
        mset N'' (u * 8 + w)
          (addShift (mget M (u * 8 + v)) (wtU ty v w) (mget N'' (u * 8 + w)) 0)) N') N)
  (List.replicate 64 [])

/-- The ladder book at the current power: the contraction with the closing weights. -/
def bookAt (tx ty : Bool) (M : List (List Int)) : List Int :=
  (List.range 8).foldl (fun out u =>
    (List.range 8).foldl (fun out' v =>
      addShift (mget M (u * 8 + v)) (wtC tx ty v u) out' 0) out)
  []

/-- The identity transfer (zero transitions). -/
def matI3 : List (List Int) :=
  (List.range 64).map (fun i => if i / 8 = i % 8 then [1] else [])

/-- The sweep: books 0..10 for BOTH tx sectors of one ty, threading ONE power chain. -/
def go3 (ty : Bool) : Nat → List (List Int) → List (List Int) → List (List Int)
  → List (List Int) × List (List Int)
  | 0, _, a, b => (a.reverse, b.reverse)
  | k + 1, M, a, b => go3 ty k (stepU3 ty M) (bookAt false ty M :: a) (bookAt true ty M :: b)

def sweepF3 : List (List Int) × List (List Int) := go3 false 11 matI3 [] []
def sweepT3 : List (List Int) × List (List Int) := go3 true 11 matI3 [] []

/-- `ppB k` = the pp book at ladder index k (books 0..10). -/
def ppB : List (List Int) := sweepF3.1
def p10B : List (List Int) := sweepF3.2
def p01B : List (List Int) := sweepT3.1
def p11B : List (List Int) := sweepT3.2

/-! ### B3. exact polynomial helpers on `List Int` -/

def padd : List Int → List Int → List Int
  | [], b => b
  | a, [] => a
  | x :: xs, y :: ys => (x + y) :: padd xs ys

def pscale (x : Int) : List Int → List Int
  | [] => []
  | a :: t => (x * a) :: pscale x t

def pmul : List Int → List Int → List Int
  | [], _ => []
  | a :: as, b => padd (pscale a b) (0 :: pmul as b)

def pzero (l : List Int) : Bool := l.all (· == 0)

/-- Trim trailing zeros (node `trimBook`; all-zero trims to `[]` here, which no
positive-sum book ever is). -/
def trimI (l : List Int) : List Int := l.reverse.dropWhile (· == 0) |>.reverse

def lsum (l : List Int) : Int := l.foldl (· + ·) 0

/-- The recurrence tooth: `book (k + 8) + sum i < 8, c i * book (k + i) = 0` at
k = 0, 1, 2, coefficientwise. -/
def recOK (bks : List (List Int)) (c : List (List Int)) : Bool :=
  (List.range 3).all fun k =>
    pzero (padd (rowOf bks (k + 8))
      ((List.range 8).foldl (fun acc i => padd acc (pmul (rowOf c i) (rowOf bks (k + i)))) []))

/-- The companion-orbit tooth: `v (k + 1) = C v (k)` at k = 0, 1, per row j
(last row of C is the NEGATED coefficient column, matching `companion`). -/
def orbitOK (bks : List (List Int)) (c : List (List Int)) : Bool :=
  (List.range 2).all fun k =>
    (List.range 8).all fun j =>
      let lhs := if j + 1 < 8 then rowOf bks (k + j + 1)
        else pscale (-1) ((List.range 8).foldl (fun acc i => padd acc (pmul (rowOf c i) (rowOf bks (k + i)))) [])
      trimI lhs == trimI (rowOf bks (k + 1 + j))

/-- Pointwise / scaled matrix helpers over flat 64-cell polynomial matrices. -/
def mpadd : List (List Int) → List (List Int) → List (List Int)
  | [], b => b
  | a, [] => a
  | x :: xs, y :: ys => padd x y :: mpadd xs ys

def mpscale (w : List Int) (A : List (List Int)) : List (List Int) := A.map (pmul w)

def mpmul (A B : List (List Int)) : List (List Int) :=
  (List.range 64).map (fun i =>
    (List.range 8).foldl (fun acc v => padd acc (pmul (mget A ((i / 8) * 8 + v)) (mget B (v * 8 + i % 8)))) [])

def matS3 (ty : Bool) : List (List Int) :=
  (List.range 64).map (fun i => monoRow (wtU ty (i / 8) (i % 8)))

def matPows (A : List (List Int)) : Nat → List (List (List Int))
  | 0 => [matI3]
  | k + 1 => let ps := matPows A k; ps ++ [mpmul (powOf ps k) A]

/-- The annihilator tooth: `S ^ 8 + sum i < 8, c i * S ^ i = 0` on the monomial
step matrix itself (the kernel certifies the node-computed charpolys). -/
def annHolds3 (ty : Bool) (c : List (List Int)) : Bool :=
  let S := matS3 ty
  let ps := matPows S 8
  let acc := (List.range 8).foldl (fun acc i => mpadd acc (mpscale (rowOf c i) (powOf ps i))) (powOf ps 8)
  acc.all pzero

/-! ### B4. the vaulted L=3 data (machine-spliced: r250_books_L3.json +
the mech3 exact Newton charpolys, preflight hash c1261345) -/

def bookPpp3 : List Int := [2,0,0,0,18,0,48,0,198,0,144,0,102]

def bookP10_3 : List Int := [0,0,0,6,0,36,0,90,0,248,0,90,0,36,0,6]

def bookP11_3 : List Int := [0,0,0,0,0,0,102,0,144,0,198,0,48,0,18,0,0,0,2]

/-- The exact annihilator of the ty=0 step matrix S(3, 0), coefficientwise in Y
(c i = the coefficient of Y ^ i in charpoly S = Y ^ 8 + sum c i Y ^ i). The constant
term is X ^ 12 (1 - X ^ 2) ^ 12 — the Lee-Yang factor lives inside the ladder. -/
def ann0 : List (List Int) := [
  [0,0,0,0,0,0,0,0,0,0,0,0,1,0,-12,0,66,0,-220,0,495,0,-792,0,924,0,-792,0,495,0,-220,0,66,0,-12,0,1],
  [0,0,0,0,0,0,0,0,0,0,-6,0,52,0,-198,0,432,0,-588,0,504,0,-252,0,48,0,18,0,-12,0,2],
  [0,0,0,0,0,0,0,0,15,0,-84,0,178,0,-153,0,-6,0,84,0,0,0,-78,0,63,0,-24,0,6,0,-1],
  [0,0,0,0,0,0,-20,0,54,0,6,0,-146,0,150,0,-30,0,-14,0,-6,0,6],
  [0,0,0,0,15,0,4,0,-84,0,72,0,14,0,-12,0,-12,0,0,0,3],
  [0,0,-6,0,-24,0,28,0,24,0,-6,0,-16],
  [1,0,12,0,9,0,-13,0,-6,0,-3],
  [-2,0,-6]]

/-- The exact annihilator of the ty=1 step matrix S(3, 1). -/
def ann1 : List (List Int) := [
  [0,0,0,0,0,0,0,0,0,0,0,0,1,0,-12,0,66,0,-220,0,495,0,-792,0,924,0,-792,0,495,0,-220,0,66,0,-12,0,1],
  [0,0,0,0,0,0,0,0,0,-2,0,12,0,-18,0,-48,0,252,0,-504,0,588,0,-432,0,198,0,-52,0,6],
  [0,0,0,0,0,0,1,0,6,0,-48,0,93,0,-18,0,-168,0,252,0,-162,0,57,0,-22,0,12,0,-3],
  [0,0,0,0,0,-6,0,-6,0,82,0,-126,0,30,0,46,0,6,0,-42,0,16],
  [0,0,0,0,15,0,4,0,-84,0,72,0,14,0,-12,0,-12,0,0,0,3],
  [0,0,0,-20,0,-6,0,48,0,-4,0,-12,0,-6],
  [0,0,15,0,6,0,-11,0,-9,0,0,0,-1],
  [0,-6,0,-2]]

/-! ### B5. the decide batteries -/

/-- The ty=0 battery: pp and p10 against the vaulted tables (JSON byte-equality at
the census index k = 2), the 512 configuration-sum teeth, the ladder recurrence at
k = 0,1,2, and the companion orbit at k = 0,1 — all driven by ann0. -/
def teethF : Bool :=
  trimI (rowOf ppB 2) == bookPpp3
  && trimI (rowOf p10B 2) == bookP10_3
  && lsum (trimI (rowOf ppB 2)) == 512
  && lsum (trimI (rowOf p10B 2)) == 512
  && recOK ppB ann0
  && recOK p10B ann0
  && orbitOK ppB ann0
  && orbitOK p10B ann0

/-- The ty=1 battery: p01 and p11, same shape, driven by ann1. -/
def teethT : Bool :=
  trimI (rowOf p01B 2) == bookP10_3
  && trimI (rowOf p11B 2) == bookP11_3
  && lsum (trimI (rowOf p01B 2)) == 512
  && lsum (trimI (rowOf p11B 2)) == 512
  && recOK p01B ann1
  && recOK p11B ann1
  && orbitOK p01B ann1
  && orbitOK p11B ann1

/-- The annihilator battery: both spliced annihilators kill the monomial step
matrices (the kernel certificate of the node's Newton charpolys). -/
def teethM : Bool := annHolds3 false ann0 && annHolds3 true ann1

theorem r292_l3_teeth_ty0 : teethF = true := by decide

theorem r292_l3_teeth_ty1 : teethT = true := by decide

theorem r292_l3_ann_holds : teethM = true := by decide

/-! ### B6. the derived teeth (Bool-algebra extraction, no kernel recompute) -/

theorem r292_l3_pp_json : trimI (rowOf ppB 2) = bookPpp3 := by
  have h : (trimI (rowOf ppB 2) == bookPpp3) = true := by
    have h0 := r292_l3_teeth_ty0
    simp only [teethF, Bool.and_eq_true] at h0
    rcases h0 with ⟨⟨⟨⟨⟨⟨⟨h1, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
    exact h1
  exact eq_of_beq h

theorem r292_l3_p10_json : trimI (rowOf p10B 2) = bookP10_3 := by
  have h : (trimI (rowOf p10B 2) == bookP10_3) = true := by
    have h0 := r292_l3_teeth_ty0
    simp only [teethF, Bool.and_eq_true] at h0
    rcases h0 with ⟨⟨⟨⟨⟨⟨⟨_, h2⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
    exact h2
  exact eq_of_beq h

theorem r292_l3_p01_json : trimI (rowOf p01B 2) = bookP10_3 := by
  have h : (trimI (rowOf p01B 2) == bookP10_3) = true := by
    have h0 := r292_l3_teeth_ty1
    simp only [teethT, Bool.and_eq_true] at h0
    rcases h0 with ⟨⟨⟨⟨⟨⟨⟨h1, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
    exact h1
  exact eq_of_beq h

theorem r292_l3_p11_json : trimI (rowOf p11B 2) = bookP11_3 := by
  have h : (trimI (rowOf p11B 2) == bookP11_3) = true := by
    have h0 := r292_l3_teeth_ty1
    simp only [teethT, Bool.and_eq_true] at h0
    rcases h0 with ⟨⟨⟨⟨⟨⟨⟨_, h2⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
    exact h2
  exact eq_of_beq h

/-- The twist symmetry P10 = P01 at the census index — derived from the two JSON
teeth (both certify against the same literal), no third kernel sweep. -/
theorem r292_l3_symmetry : trimI (rowOf p10B 2) = trimI (rowOf p01B 2) := by
  rw [r292_l3_p10_json, r292_l3_p01_json]

end Family

/-! ## The notary -/

#print axioms book_pure_power
#print axioms annihilator_recurrence
#print axioms companion_orbit
#print axioms book_charpoly_recurrence
#print axioms wtC_false
#print axioms colClose3_false
#print axioms r292_pp_pure_power
#print axioms r292_family_charpoly_recurrence
#print axioms r292_l3_teeth_ty0
#print axioms r292_l3_teeth_ty1
#print axioms r292_l3_ann_holds
#print axioms r292_l3_pp_json
#print axioms r292_l3_p10_json
#print axioms r292_l3_p01_json
#print axioms r292_l3_p11_json
#print axioms r292_l3_symmetry

end TransferLadder
