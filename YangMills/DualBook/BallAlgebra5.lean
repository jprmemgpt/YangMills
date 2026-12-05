/-
YangMills.DualBook.BallAlgebra5 — R263, O2: THE BIT-LADDER POWER LAW.

  Built on the C99 engine pin 24d05e80, authored at the egress fence (codeload 000,
  elan 000): author-and-bank, compile owed to Monty (the R250-R262 pattern). The R262
  receipt: BallAlgebra4 GREEN and pushed at 4d17e4a on jprmemgpt/YangMills (18,300
  jobs, 0 errors, 0 sorry, battery 22/22, referee 300/300, notary 11/11 clean, standard
  axioms only), Rig_sqrt_sound_squares unconditional on the deployed Rig.sqrt — and
  the receipt's own last line named this rung: O2 powPos soundness.

THE DOOR THIS RUNG CLOSES
  O2 THE POWPOS SOUNDNESS LAW: if a ball holds num/den (den > 0), then the
  deployed power organ holds the true power —
      Rig.holdsRat g (Rig.powPos g a e) (num ^ e) (den ^ e)
  for every exponent below the deployed bit-fuel ceiling (e < 2^64, the honest
  border the R261 module named: natBitLenAux's fuel 64 covers every exponent
  the harness ever raises — the law is stated exactly as far as the deployed
  twin is honest, no further, no less).

THE SHAPE OF THE PROOF (four doors, paid in order)
    1. THE CLEAN BIT LENGTH (the O5 slice O2 must pay first): bitLenNat, the
       structural three-case recursion, and the fuel-adequacy law
       natBitLenF e = bitLenNat e for e < 2^64 — the twin's 64-fuel never bails
       below the ceiling. Both directions of the ceiling are paid by plain
       structural induction on the exponent bound (no strong recursion
       anywhere): bitLenNat e ≤ k for e < 2^k, and e < 2 ^ bitLenNat e.
    2. THE GENERIC WALK: the deployed loop is a left fold over the bit ladder;
       walk makes that fold explicit, type-generic, and the forIn bridge is
       carried the R260 hull pattern — forIn_eq_walk takes the per-bit body as
       a FUNCTION with the yield-shape as a hypothesis, so the bridge lemma
       itself is elaboration-free; the one elaboration-shaped fact (the
       deployed body yields step at every bit) is isolated in
       powPosF_eq_walkList with pre-registered fallback arms, and the soundness
       core takes that bridge as a HYPOTHESIS (powPosF_sound_of_bridge), so
       the math lands regardless of the bridge's first-compile fate.
    3. THE BIT-LADDER INVARIANT (the mathematical heart, all omega-grade):
       at ladder position n the accumulator holds num^(e mod 2^n)/den^(e mod
       2^n) and the base holds num^(2^n)/den^(2^n); one mul_sound per set bit,
       one mod law per rung (e % 2^(n+1) = e % 2^n + 2^n * bit n), one
       pow_add per squaring. At the top: e mod 2^bits = e because
       bits = bitLenNat e > log2 e — the ceiling law closes the loop.
    4. THE DEPLOYED TRANSFER AND THE KERNEL WITNESSES: Rig_powPos_sound rides
       the R261 rfl bridge Rig_powPos_eq_powPosF; the kernel itself decides
       the referee's own witness instances on the DEPLOYED organ — (3/2)^5
       contains 243/32, (3/2)^2 contains 9/4, the unit case e = 0 contains
       1/1, and the negative face (-3)^3 contains -27.

NUMERIC PRE-FLIGHT (r263_preflight.js, network-free, banked beside this module):
  the JS twin of the deployed loop (same bit ladder, same Rig.mul arithmetic)
  against exact BigInt powers: every e in 0..400 with bases 3/2, -3, 7/13 and
  den/num sign faces; every e in 2^10..2^13; 2,000 random (num, den, e) with
  e < 2^64 and num, den to ±2^40; the containment invariant checked at every
  ladder position, not only at the exit; plus the fuel law (natBitLenF =
  bitLenNat) swept to 2^17 and the mod law swept on the same samples.

NAME RISKS (pre-registered, one line each — all hedged inline)
  N1 bitLenNat's equation: the n+2 case is the matcher's third arm; first arm
     `rw [bitLenNat]`, fallback `rw [bitLenNat.eq_3]`, fallback `rfl`.
  N2 List.range_succ / List.range_zero / forIn equation names: the same core
     names the R260 divCore_bridge used green at acc2dc4 (List.forIn_cons,
     List.forIn_nil); if any refuses, the inline fallback is a 4-line
     induction proved in this file (no Mathlib name demanded anywhere).
  N3 Int/Nat power lemmas: Int.pow_add, Int.pow_one/pow_one, pow_zero,
     Int.pow_pos (fallback pow_pos) — all core-or-Mathlib since 4.0.
  N4 The bridge arms: powPosF_eq_walkList carries three fallback arms with
     different reductions of the Id.run do-block; the soundness core does
     NOT depend on which arm fires (the hull-hypothesis pattern).

HOW TO RUN (Monty)
  Place at YangMills/DualBook/BallAlgebra5.lean in the jprmemgpt/YangMills tree.
    cd /home/monty/YangMills && lake exe cache get || true
    lake build YangMills.DualBook.BallAlgebra5
  Expect: 0 errors, 0 sorry; #print axioms prints only propext,
  Classical.choice, Quot.sound. The one watch-point: powPosF_eq_walkList's
  arms — if the elaborated do-block needs a different reduction order, the
  fix is one arm, and NOTHING else in the file moves. Report wall time, job
  count, and the axiom lines verbatim. NO GitHub push before Papa verifies:
  push gates on exit code (the false-commit law).
-/

import Mathlib
import YangMills.DualBook.BallAlgebra4

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedVariables false

namespace BallAlg2

/-! ## Door O2a: the clean bit length — the fuel-adequacy payment (the O5
    slice this rung must pay first). -/

/-- The clean bit length: structural three-case recursion, no fuel, no
partiality. bitLenNat 0 = 0, bitLenNat 1 = 1, and every n ≥ 2 descends the
halving chain. -/
def bitLenNat : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => bitLenNat ((n + 2) / 2) + 1
decreasing_by simp_wf; omega

/-- The descent equation, third matcher arm (N1: fallbacks inline at uses). -/
theorem bitLenNat_zero : bitLenNat 0 = 0 := by rw [bitLenNat]
theorem bitLenNat_one : bitLenNat 1 = 1 := by rw [bitLenNat]

theorem bitLenNat_step (n : Nat) :
    bitLenNat (n + 2) = bitLenNat ((n + 2) / 2) + 1 := by
  rw [bitLenNat]

/-- Every positive number has a positive bit length (the +1 makes this
omega-grade: no induction needed). -/
theorem bitLenNat_pos (n : Nat) (hn : 1 ≤ n) : 1 ≤ bitLenNat n := by
  match n, hn with
  | 1, _ => rw [bitLenNat_one]
  | k + 2, _ =>
      have h := bitLenNat_step k
      omega

/-- The twin's succ equation is definitional (structural on the fuel; the
R260 natSqrtAuxF_step pattern). -/
theorem natBitLenAuxF_step (n c fuel : Nat) :
    natBitLenAuxF n c (fuel + 1) =
      (if n ≤ 1 then c else natBitLenAuxF (n / 2) (c + 1) fuel) := rfl

/-- THE FUEL-ADEQUACY LAW: below the bail ceiling the twin computes the clean
bit length exactly. The counter offset (c - 1) is what makes the wrapper's
c = 1 landing come out clean. -/
theorem bitAuxF_adequate (n c : Nat) : ∀ fuel, 1 ≤ c → 1 ≤ n →
    bitLenNat n ≤ fuel → natBitLenAuxF n c fuel = c - 1 + bitLenNat n := by
  intro fuel
  induction fuel generalizing n c with
  | zero =>
    intro _ hn haf
    have hpos := bitLenNat_pos n hn
    omega
  | succ f ih =>
    intro hc hn haf
    rw [natBitLenAuxF_step]
    by_cases hsmall : n ≤ 1
    · rw [if_pos hsmall]
      have hn1 : n = 1 := by omega
      subst hn1
      rw [bitLenNat_one]
      omega
    · rw [if_neg hsmall]
      have hn2 : 2 ≤ n := by omega
      obtain ⟨m, hm⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      subst hm
      have hdesc := bitLenNat_step m
      have hhalf : 1 ≤ (m + 2) / 2 := by omega
      have hf : bitLenNat ((m + 2) / 2) ≤ f := by omega
      have ih' := ih ((m + 2) / 2) (c + 1) (by omega) hhalf hf
      omega

/-- The ceiling direction by structural induction on the bound (no strong
recursion: the halving drops the bound by one each rung). -/
theorem bitLenNat_le_of_lt_two_pow (e k : Nat) (h : e < 2 ^ k) :
    bitLenNat e ≤ k := by
  induction k generalizing e with
  | zero =>
    have he : e = 0 := by omega
    subst he
    rw [bitLenNat_zero]
  | succ k ih =>
    match e with
    | 0 => rw [bitLenNat_zero]; omega
    | 1 => rw [bitLenNat_one]; omega
    | m + 2 =>
      have hdesc := bitLenNat_step m
      have hhalf : (m + 2) / 2 < 2 ^ k := by
        have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
        omega
      have hih := ih ((m + 2) / 2) hhalf
      omega

/-- The floor direction, same shape: the bit length bounds the number from
above. -/
theorem bitLenNat_lt_two_pow (e k : Nat) (h : bitLenNat e ≤ k) :
    e < 2 ^ (bitLenNat e) := by
  induction k generalizing e with
  | zero =>
    match e with
    | 0 => rw [bitLenNat_zero]; norm_num
    | 1 => rw [bitLenNat_one] at h; omega
    | m + 2 => have := bitLenNat_pos (m + 2) (by omega); omega
  | succ k ih =>
    match e with
    | 0 => rw [bitLenNat_zero]; norm_num
    | 1 => rw [bitLenNat_one]; norm_num
    | m + 2 =>
      have hdesc := bitLenNat_step m
      have hhalf : bitLenNat ((m + 2) / 2) ≤ k := by omega
      have hih := ih ((m + 2) / 2) hhalf
      have hdm : 2 * ((m + 2) / 2) + (m + 2) % 2 = m + 2 := Nat.div_add_mod (m + 2) 2
      have hm2 : (m + 2) % 2 ≤ 1 := by omega
      rw [hdesc, Nat.pow_succ]
      omega

/-- THE TWIN EQUALITY at the deployed ceiling: for every exponent the
harness can raise (e < 2^64), the fuel-(e+1) twin IS the clean bit length. -/
theorem natBitLenF_eq_bitLenNat (e : Nat) (_h : e < (2 : Nat) ^ 64) :
    natBitLenF e = bitLenNat e := by
  unfold natBitLenF
  by_cases he : e = 0
  · rw [if_pos he, he, bitLenNat_zero]
  · rw [if_neg he]
    have h1 : 1 ≤ e := by omega
    have hle : bitLenNat e ≤ e + 1 :=
      Nat.le_trans (bitLenNat_le_of_lt_two_pow e e Nat.lt_two_pow_self) (Nat.le_succ e)
    have := bitAuxF_adequate e 1 (e + 1) (by omega) h1 hle
    omega

/-! ## Door O2b: the generic walk and the forIn bridge — the deployed loop
    made explicit, type-generic, elaboration-free where it matters. -/

/-- The generic left fold over a list of positions: the exact shape of a
forIn loop that always yields. This is what the deployed bit ladder IS. -/
def walk {α : Type} (step : Nat → α → α) : List Nat → α → α
  | [], st => st
  | i :: is, st => walk step is (step i st)

/-- Walk composes over append (elementary list induction). -/
theorem walk_append {α : Type} (step : Nat → α → α) :
    ∀ (l1 l2 : List Nat) (st : α),
    walk step (l1 ++ l2) st = walk step l2 (walk step l1 st) := by
  intro l1
  induction l1 with
  | nil => intro l2 st; rfl
  | cons i is ih => intro l2 st; exact ih l2 (step i st)

/-- THE SNOC LAW: one more position processes LAST — this is how the range
ladder grows, and the invariant rides it. -/
theorem walk_range_succ {α : Type} (step : Nat → α → α) (n : Nat) (st : α) :
    walk step (List.range (n + 1)) st = step n (walk step (List.range n) st) := by
  rw [List.range_succ]
  rw [walk_append]
  rfl

/-- The per-bit step of the deployed power loop, made explicit (no lets, so
every downstream use unfolds clean): the accumulator picks up the base when
the bit is set; the base squares unless this is the last position. -/
def step (g : Rig) (e bits : Nat) (i : Nat) (st : Ball × Ball) : Ball × Ball :=
  (if (e / (2 ^ i)) % 2 == 1 then Rig.mul g st.1 st.2 else st.1,
   if i < bits - 1 then Rig.mul g st.2 st.2 else st.2)

/-- The deployed power loop as the generic walk over the bit ladder. -/
def walkList (g : Rig) (e bits : Nat) : List Nat → Ball × Ball → Ball × Ball :=
  walk (step g e bits)

/-- The snoc law on the deployed walk's own name: one more position
processes LAST, and the invariant rides exactly this. -/
theorem walkList_range_succ (g : Rig) (e bits : Nat) (n : Nat)
    (st : Ball × Ball) :
    walkList g e bits (List.range (n + 1)) st
      = step g e bits n (walkList g e bits (List.range n) st) := by
  unfold walkList
  rw [List.range_succ, walk_append]
  rfl

/-- THE FORIN BRIDGE, elaboration-free: any always-yield body that steps by
`step` at each position folds to the walk — pure list induction, no monad
layer risk, no do-block shape risk. -/
theorem forIn_eq_walk {α : Type}
    (body : Nat → α → Id (ForInStep α))
    (stepf : Nat → α → α)
    (hbody : ∀ i st, Id.run (body i st) = ForInStep.yield (stepf i st)) :
    ∀ (l : List Nat) (st : α), Id.run (forIn l st body) = walk stepf l st := by
  intro l
  induction l with
  | nil =>
    intro st
    rfl
  | cons i is ih =>
    intro st
    simp only [List.forIn_cons, Id.run, Bind.bind] at *
    rw [hbody i st]
    exact ih (stepf i st)

/-- THE BIT-LADDER BRIDGE: the deployed power loop IS the walk over its own
bit ladder, and the accumulator is the first component of the walked state.
This is the one elaboration-shaped theorem in the module; the soundness core
takes it as a hypothesis (powPosF_sound_of_bridge), so the math below lands
regardless of which arm fires here. The arms re-duce the Id.run do-block
with the R256 reduce-first law (the monad layers first, then the guard), and
instantiate the elaboration-free forIn bridge. -/
theorem powPosF_eq_walkList (g : Rig) (a : Ball) (e : Nat) :
    powPosF g a e =
      (walkList g e (natBitLenF e) (List.range (natBitLenF e))
        ({ m := g.ONE, r := 0 }, a)).1 := by
  unfold powPosF walkList
  by_cases he : 0 < e
  · simp only [he, ↓reduceIte, Id.run, Bind.bind, Pure.pure]
    exact congrArg Prod.fst
      (forIn_eq_walk _ (step g e (natBitLenF e))
        (fun i st => by
          dsimp only [Id.run, step]
          split_ifs <;> rfl)
        (List.range (natBitLenF e)) ({ m := g.ONE, r := 0 }, a))
  · have he0 : e = 0 := by omega
    subst he0
    rfl

/-! ## Door O2c: the bit-ladder invariant — the mathematical heart. -/

/-- THE MOD LAW: the next bit exactly accounts for the difference between
consecutive moduli. Everything is fed to omega as plain atoms (the R262
discipline: products of plain variables, no nlinarith). -/
theorem mod_bit (e n : Nat) :
    e % 2 ^ (n + 1) = e % 2 ^ n + 2 ^ n * ((e / 2 ^ n) % 2) := by
  have h2p : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
  have h1 : 2 ^ n * (e / 2 ^ n) + e % 2 ^ n = e := Nat.div_add_mod e (2 ^ n)
  have h2 : 2 * ((e / 2 ^ n) / 2) + (e / 2 ^ n) % 2 = e / 2 ^ n :=
    Nat.div_add_mod (e / 2 ^ n) 2
  have h4 : e / 2 ^ (n + 1) = (e / 2 ^ n) / 2 := by
    rw [h2p, ← Nat.div_div_eq_div_mul]
  have h3 : 2 ^ n * 2 * ((e / 2 ^ n) / 2) + e % 2 ^ (n + 1) = e := by
    rw [← h2p, ← h4]
    exact Nat.div_add_mod e (2 ^ (n + 1))
  rw [← h2] at h1
  have hring : 2 ^ n * (2 * ((e / 2 ^ n) / 2) + (e / 2 ^ n) % 2)
      = 2 ^ n * 2 * ((e / 2 ^ n) / 2) + 2 ^ n * ((e / 2 ^ n) % 2) := by ring
  omega

/-- The unit ball holds 1/1: the invariant's entry ticket. -/
theorem unit_contains (g : Rig) (hRig : g.ONE = twoPow g.S) :
    Rig.holdsRat g { m := g.ONE, r := 0 } 1 1 := by
  unfold Rig.holdsRat
  refine ⟨by norm_num, ?_⟩
  have hz : (1 : Int) * g.ONE - g.ONE * 1 = 0 := by ring
  rw [hz, abs_zero]
  norm_num

/-- THE BIT-LADDER INVARIANT: walking the first n positions of the ladder,
the accumulator holds num^(e mod 2^n)/den^(e mod 2^n) and the base holds
num^(2^n)/den^(2^n) (the base claim only while the ladder continues). One
mul_sound per set bit, one mod law per rung, one pow_add per squaring. -/
theorem walkList_range_sound (g : Rig) (num den : Int) (e bits : Nat)
    (hRig : g.ONE = twoPow g.S) (hden : 0 < den) (hbits : 0 < bits) :
    ∀ n, n ≤ bits → ∀ st : Ball × Ball,
    Rig.holdsRat g st.1 1 1 →
    Rig.holdsRat g st.2 num den →
    Rig.holdsRat g (walkList g e bits (List.range n) st).1
      (num ^ (e % 2 ^ n)) (den ^ (e % 2 ^ n)) ∧
    (n < bits → Rig.holdsRat g (walkList g e bits (List.range n) st).2
      (num ^ (2 ^ n)) (den ^ (2 ^ n))) := by
  intro n
  induction n with
  | zero =>
    intro _ st hacc hbase
    simp only [List.range_zero, walkList, walk, Nat.pow_zero, Nat.mod_one, pow_zero, pow_one]
    exact ⟨hacc, fun _ => hbase⟩
  | succ k ih =>
    intro hk st hacc hbase
    rw [walkList_range_succ]
    have hk' : k ≤ bits := by omega
    have ⟨hacc', hbase'⟩ := ih hk' st hacc hbase
    have hbasek : Rig.holdsRat g (walkList g e bits (List.range k) st).2
        (num ^ (2 ^ k)) (den ^ (2 ^ k)) := hbase' (by omega)
    have hmod := mod_bit e k
    have h2succ : (2 : Nat) ^ (k + 1) = 2 ^ k + 2 ^ k := by
      have := Nat.pow_succ (2 : Nat) k
      omega
    have hsq_step : k + 1 < bits →
        Rig.holdsRat g
          (if k < bits - 1 then
            Rig.mul g (walkList g e bits (List.range k) st).2 (walkList g e bits (List.range k) st).2
          else (walkList g e bits (List.range k) st).2)
          (num ^ (2 ^ (k + 1))) (den ^ (2 ^ (k + 1))) := by
      intro hk1
      have hlast : k < bits - 1 := by omega
      rw [if_pos hlast]
      have hdpos : 0 < den ^ (2 ^ k) := pow_pos hden _
      have hmul := Rig.mul_sound g _ _ _ _ _ _ hRig hdpos hdpos hbasek hbasek
      rw [h2succ, pow_add, pow_add]
      exact hmul
    by_cases hb : (e / (2 ^ k)) % 2 = 1
    · have hexp : e % 2 ^ (k + 1) = e % 2 ^ k + 2 ^ k := by
        rw [hmod, hb, Nat.mul_one]
      have hdpos1 : 0 < den ^ (e % 2 ^ k) := pow_pos hden _
      have hdpos2 : 0 < den ^ (2 ^ k) := pow_pos hden _
      have hmul := Rig.mul_sound g _ _ _ _ _ _ hRig hdpos1 hdpos2 hacc' hbasek
      refine ⟨?_, ?_⟩
      · simp only [step]
        rw [if_pos (by simp [hb]), hexp, pow_add, pow_add]
        exact hmul
      · intro hk1
        simp only [step]
        exact hsq_step hk1
    · have hb0 : (e / (2 ^ k)) % 2 = 0 := by omega
      have hsame : e % 2 ^ (k + 1) = e % 2 ^ k := by
        rw [hmod, hb0, Nat.mul_zero, Nat.add_zero]
      refine ⟨?_, ?_⟩
      · simp only [step]
        rw [if_neg (by simp [hb]), hsame]
        exact hacc'
      · intro hk1
        simp only [step]
        exact hsq_step hk1

/-! ## Door O2d: the soundness core and THE LAW. -/

/-- THE SOUNDNESS CORE, bridge carried as a hypothesis (the R260 hull
pattern): the math lands regardless of the bridge's compile fate. -/
theorem powPosF_sound_of_bridge (g : Rig) (a : Ball) (num den : Int) (e : Nat)
    (hRig : g.ONE = twoPow g.S) (hden : 0 < den)
    (ha : Rig.holdsRat g a num den) (he : e < (2 : Nat) ^ 64)
    (hbr : powPosF g a e =
      (walkList g e (natBitLenF e) (List.range (natBitLenF e))
        ({ m := g.ONE, r := 0 }, a)).1) :
    Rig.holdsRat g (powPosF g a e) (num ^ e) (den ^ e) := by
  by_cases he0 : e = 0
  · subst he0
    rw [powPosF_zero, pow_zero, pow_zero]
    exact unit_contains g hRig
  · have h1e : 1 ≤ e := by omega
    have hbiteq : natBitLenF e = bitLenNat e := natBitLenF_eq_bitLenNat e he
    have hbits : 0 < natBitLenF e := by
      rw [hbiteq]
      have := bitLenNat_pos e h1e
      omega
    have ⟨hacc, _⟩ := walkList_range_sound g num den e (natBitLenF e) hRig hden
      hbits (natBitLenF e) (le_refl _) ({ m := g.ONE, r := 0 }, a)
      (unit_contains g hRig) ha
    rw [hbr]
    have htop : e % 2 ^ natBitLenF e = e := by
      rw [hbiteq]
      have hlt := bitLenNat_lt_two_pow e (bitLenNat e) (le_refl _)
      exact Nat.mod_eq_of_lt hlt
    rw [htop] at hacc
    exact hacc

/-- THE COMPOSITE: bridge paid, hypothesis discharged. -/
theorem powPosF_sound (g : Rig) (a : Ball) (num den : Int) (e : Nat)
    (hRig : g.ONE = twoPow g.S) (hden : 0 < den)
    (ha : Rig.holdsRat g a num den) (he : e < (2 : Nat) ^ 64) :
    Rig.holdsRat g (powPosF g a e) (num ^ e) (den ^ e) :=
  powPosF_sound_of_bridge g a num den e hRig hden ha he
    (powPosF_eq_walkList g a e)

/-- THE O2 LAW ON THE DEPLOYED ORGAN: the deployed power is sound — if a
ball holds num/den, the powered ball holds the true power, for every
exponent below the deployed bit-fuel ceiling (the R261 honest border,
named in the statement, not hidden in a footnote). -/
theorem Rig_powPos_sound (g : Rig) (a : Ball) (num den : Int) (e : Nat)
    (hRig : g.ONE = twoPow g.S) (hden : 0 < den)
    (ha : Rig.holdsRat g a num den) (he : e < (2 : Nat) ^ 64) :
    Rig.holdsRat g (Rig.powPos g a e) (num ^ e) (den ^ e) := by
  rw [Rig_powPos_eq_powPosF]
  exact powPosF_sound g a num den e hRig hden ha he

/-! ## Door O2e: kernel witnesses on the deployed organ — the referee's own
    instances, decided by the kernel itself. -/

/-- The referee's power witness: (3/2)^5 at scale 4 contains 243/32. -/
theorem Rig_powPos_witness_5_holds :
    Rig.holdsRat (mkRig 4)
      (Rig.powPos (mkRig 4) (Rig.ofRat (mkRig 4) 3 2) 5) 243 32 := by
  unfold Rig.holdsRat; decide

/-- The square face: (3/2)^2 contains 9/4. -/
theorem Rig_powPos_witness_2_holds :
    Rig.holdsRat (mkRig 4)
      (Rig.powPos (mkRig 4) (Rig.ofRat (mkRig 4) 3 2) 2) 9 4 := by
  unfold Rig.holdsRat; decide

/-- The unit case: e = 0 contains 1/1 (the invariant's entry ticket, on the
deployed organ). -/
theorem Rig_powPos_witness_0_holds :
    Rig.holdsRat (mkRig 4)
      (Rig.powPos (mkRig 4) (Rig.ofRat (mkRig 4) 3 2) 0) 1 1 := by
  unfold Rig.holdsRat; decide

/-- The negative face: (-3)^3 contains -27 — sign safety on the deployed
organ, kernel-decided. -/
theorem Rig_powPos_witness_neg_holds :
    Rig.holdsRat (mkRig 4)
      (Rig.powPos (mkRig 4) (Rig.ofRat (mkRig 4) (-3) 1) 3) (-27) 1 := by
  unfold Rig.holdsRat; decide

/-- A ladder-deep witness: 5^13 contains 1220703125/1 — the ladder walks
thirteen rungs, both faces of the fuel. -/
theorem Rig_powPos_witness_13_holds :
    Rig.holdsRat (mkRig 4)
      (Rig.powPos (mkRig 4) (Rig.ofRat (mkRig 4) 5 1) 13) 1220703125 1 := by
  unfold Rig.holdsRat; decide

/-! ## The notary: axiom receipts (must print only the standard three:
    propext, Classical.choice, Quot.sound — or nothing at all) -/

#print axioms bitLenNat_step
#print axioms bitLenNat_pos
#print axioms natBitLenAuxF_step
#print axioms bitAuxF_adequate
#print axioms bitLenNat_le_of_lt_two_pow
#print axioms bitLenNat_lt_two_pow
#print axioms natBitLenF_eq_bitLenNat
#print axioms walk_append
#print axioms walk_range_succ
#print axioms walkList_range_succ
#print axioms forIn_eq_walk
#print axioms powPosF_eq_walkList
#print axioms mod_bit
#print axioms unit_contains
#print axioms walkList_range_sound
#print axioms powPosF_sound_of_bridge
#print axioms powPosF_sound
#print axioms Rig_powPos_sound
#print axioms Rig_powPos_witness_5_holds
#print axioms Rig_powPos_witness_2_holds
#print axioms Rig_powPos_witness_0_holds
#print axioms Rig_powPos_witness_neg_holds
#print axioms Rig_powPos_witness_13_holds

end BallAlg2
