import Mathlib
import YangMills.DualBook.SectorCoset
import YangMills.DualBook.FormalSelfDual

-- The 2,601-tooth delta decide and the 96-point function-equality decides are the
-- same depth class as R285's 51 x 96-bit checks, which needed this on Monty.
set_option maxRecDepth 100000

/-!
# R286 — the concrete T6 binding: the closed-surface code meets the sector capstone

THE RULING. R283 proved the sector-coset Poisson identity in the abstract: for any code
`C : Finset (Fin 96 → ZMod 2)` with `2 ^ 51` elements containing zero and closed under
pointwise addition, any class map `phi` into `Fin 6 → ZMod 2` and any twist lift `that`
paired to it, the class-c sector sum equals `2 ^ 45` times the Walsh-c sum over the
twisted dual cosets. Since R74 that identity has been certified for the CONCRETE L=2
instance in machine receipts (640 exact checks, worst deviation 0) but never bound in
Lean — the bridge's load-bearing stone stayed on paper. This module binds it: the
hypotheses become theorems over spliced data, and the identity falls out as a
kernel-certified corollary.

THE CONSTRUCTION.
* `famR`: the full RREF basis of the certified closed-surface generators `famA` (R285).
  `famA` as spliced is NOT triangularly ordered in either direction (refuted by machine
  before authoring), so the guaranteed-re-basis law applies: `famR` carries 51 distinct
  pivots with the delta-tooth `gR j (piv i) = if i = j then 1 else 0` (2,601 kernel
  decide checks), and the mutual membership certificates `histF` (each `famA` generator
  as a combination of `famR`) and `histR` (each `famR` basis vector as a combination of
  `famA`) bind the two bases span-for-span.
* `C_A := Finset.image combR Finset.univ`: the code as a LEGAL Finset of `2 ^ 51`
  elements — no enumeration, the image of the coefficient space under the combination
  map. Closure under addition is sum-linearity; the cardinality is injectivity, and
  injectivity is the delta-tooth: any nonzero coefficient function survives at the pivot
  of any of its support elements.
* `phi`: the corner-plane class map of the certified instance, as six 96-bit mask-dots
  (the R74 rig's `lamEval`, embedding machine-verified bit-exact on sampled code words).
* `that`: the lift as the corner combinations themselves — the algebraic adjoint of
  `phi` under the dot pairing, so the pairing hypothesis `hPair` is a bilinearity
  identity, definitional, with zero data teeth. (The raw coordinate tori were REFUTED as
  lifts by the machine referee — 74 of 306 generator teeth fail — before a line of Lean
  was written.)
* The six coordinate tori are certified INSIDE Lean as generators of the family itself
  (`toriIdx`), and the Poincare pairing identity — each torus pairing as the standard
  basis against the corner functionals — is 36 kernel decide teeth (the R74 receipt's
  own `T6_pairing` tooth, now a theorem).

THE CAPSTONE. `r286_t6_concrete` applies `r283_sector_coset_finite_volume` to the
concrete quintuple: for every class `c`, every `p q : ℤ`, the concrete sector Poisson
identity holds by proof, not by receipt.

THE COAT. `r286_code_iff` identifies the image finset with R285's `SpanMem RA` span —
the code the identity runs on is exactly the code R285 proved formally self-dual, not
literally (distinct from its mirror).

NAMED DEBT (honest, held): the O6 alpha-border (R277+ era, untouched); the DP-table
binding (the rig's factorized sector books as the weight-grouping of the Lean sums — the
M3-class enumeration-to-tables bridge, unchanged); the B-side binding (the same machinery
on the mirror code, another window if wanted); the coset-distinctness corollary (the 64
shifted dual cosets pairwise distinct — receipt-side, provable from the teeth here in a
follow-up); uniformity in L; and the Clay crossing is NEVER claimed by this module.
-/

namespace T6Concrete

open Finset
open StarSelfDual
open FormalSelfDual

/-! ## Section A — the spliced data (machine-extracted, never hand-typed) -/

/-- The full RREF basis of the certified closed-surface family `famA` (51 generators,
pivot-sorted ascending). Machine-spliced from the R286 preflight, which derived it from
the Monty-green R285 module (the certified data source) by GF(2) elimination. -/
def famR : List ℕ :=
[
  19645045739673630429724801, 39290091479347254413803650, 77371257067022288842391684, 154742514134044571229749384, 302231472918059024433296, 604462945836111606366368,
  3221225664, 4952516030971722105657245952, 9903520904578853245103931904, 19807041809157705115802551296, 39614083618315410231605102592, 755578682295826702684160,
  687194808320, 21209395843497633576035352576, 42089963844460272904652849152, 164413921267571890504073216, 149533590290432, 19645045739727229487677440,
  39290091479400857783500800, 77371257067233392981966848, 154742514134255679731400704, 302231472918881779056640, 604462945836938924392448, 4952516030971810345755082752,
  9903520904579028625787977728, 19807041809157793368785289216, 39614083618315586737570578432, 755578682296170300047360, 21209395843497652267731910656, 42089963844460310288045965312,
  164413921267646657290305536, 891271654930852610048, 896982500733335109632, 3547558609973684469760, 3553342357795135029248, 67553994410557440,
  3774160602924551503872, 3775385582023196278784, 14699749183737298944, 1567973246265311887360, 3135946492530623774720, 14953057069452379302939066368,
  15048869163023321534679744512, 59518157072188258665008988160, 59615192258678264134860013568, 1133367955888714851287040, 63319907653955432283585380352, 63340459392888880979555385344,
  246620867201384351640059904, 26306225834814330841606389760, 52612451669628661683212779520
]

/-- The pivot bit of each `famR` basis vector (ascending, distinct). -/
def pivList : List ℕ :=
[
  0, 1, 2, 3, 4, 5,
  6, 8, 9, 10, 11, 12,
  13, 16, 17, 18, 19, 24,
  25, 26, 27, 28, 29, 32,
  33, 34, 35, 36, 40, 41,
  42, 48, 49, 50, 51, 52,
  56, 57, 58, 64, 65, 72,
  73, 74, 75, 76, 80, 81,
  82, 88, 89
]

/-- The six corner-plane functional words (the class map `phi` as 96-bit masks):
the R74 rig's `cornerGapMasks` embedded on the Ga block and `cornerIntraMasks`
embedded on both the p0 and p1 blocks, under the certified packing
Ga [0,24) | Gb [24,48) | p0 [48,72) | p1 [72,96). -/
def cornerM : List ℕ :=
[
  85, 13056, 983040, 80280234993858572713984, 6044629458361116063170560, 928455084804267427302998016
]

/-- The indices of the six coordinate tori inside `famA`: the certified weight-4
generators that the R74 rig's own tori reproduce bit-exactly. -/
def toriIdx : List ℕ :=
[
  0, 5, 13, 17, 20, 25
]

/-- `histF i`: the coefficient mask expressing the i-th `famA` generator as a
combination of the `famR` basis. -/
def histF : List ℕ :=
[
  393219, 1572876, 6291504, 64, 25821573, 41943680,
  76153989, 136321104, 134219776, 136317008, 807559185, 1484826752,
  411642052, 268443648, 270671889, 411052160, 411576516, 32212254720,
  34359738368, 521838526464, 206158430208, 246960619520, 2029372047360, 352187318272,
  36507222016, 549755813888, 558345748480, 2201170739589, 4402341478794, 8804682958341,
  17607218431498, 35218731833424, 6176, 80, 34359738400, 70437463678993,
  140874927333410, 281749854715972, 521838624776, 17, 206158430242, 68,
  246960619528, 563499709278336, 1126829767348480, 41472, 352187401216, 2176,
  36507226368, 549755814400, 558345749504
]

/-- `histR j`: the coefficient mask expressing the j-th `famR` basis vector as a
combination of the `famA` generators. -/
def histR : List ℕ :=
[
  558345748488, 1116692807680, 2199023255560, 4398048608256, 8589934600, 17180131328,
  8, 140758963454592, 281474993488512, 562949986975744, 1125899973951488, 21475099264,
  640, 602807286173696, 1196268726587392, 4672927109120, 69632, 558345773824,
  1116692833033, 2199023353856, 4398048706570, 8589935360, 17180132108, 140758963495808,
  281474993569936, 562949987016992, 1125899974033984, 21475099520, 602807286181888, 1196268726604800,
  4672927143936, 17039360, 19922944, 100663296, 104202240, 262144,
  111673344, 112721920, 2621440, 33554432, 96468992, 424991443124224,
  427714586607616, 1691607766138880, 1694365672013824, 32212254720, 1799660016500736, 1800244132052992,
  7009386627072, 747667906887680, 1495335813775360
]

theorem famR_length : famR.length = 51 := by rfl
theorem pivList_length : pivList.length = 51 := by rfl
theorem cornerM_length : cornerM.length = 6 := by rfl
theorem toriIdx_length : toriIdx.length = 6 := by rfl
theorem histF_length : histF.length = 51 := by rfl
theorem histR_length : histR.length = 51 := by rfl

/-! ## Section B — the code as a Finset image -/

/-- The RREF basis as indexed words. -/
def gR (i : Fin 51) : Fin 96 → ZMod 2 := word (famR.getD i.val 0)

/-- The original certified family as indexed words. -/
def gA (i : Fin 51) : Fin 96 → ZMod 2 := word (famA.getD i.val 0)

/-- The combination map over the RREF basis. -/
def combR (c : Fin 51 → ZMod 2) : Fin 96 → ZMod 2 :=
  fun j => ∑ i, c i * gR i j

/-- The combination map over the certified family. -/
def combA (c : Fin 51 → ZMod 2) : Fin 96 → ZMod 2 :=
  fun j => ∑ i, c i * gA i j

/-- The closed-surface code as a legal Finset: the image of the whole coefficient
space under `combR`. -/
def C_A : Finset (Fin 96 → ZMod 2) := Finset.image combR Finset.univ

/-! ## Section C — the kernel teeth (Nat-bridged decide-all idiom) -/

/-- Every pivot index is a legal word coordinate (51 teeth). -/
theorem piv_lt_all :
    (List.finRange 51).all (fun i => decide (pivList.getD i.val 0 < 96)) = true := by
  decide

theorem piv_lt (i : Fin 51) : pivList.getD i.val 0 < 96 := by
  have h := List.all_eq_true.mp piv_lt_all i (List.mem_finRange i)
  simpa using h

/-- The pivot of each basis vector, as a word coordinate. -/
def piv : Fin 51 → Fin 96 := fun i => ⟨pivList.getD i.val 0, piv_lt i⟩

/-- Every torus index is in range (6 teeth). -/
theorem toriIdx_lt_all :
    (List.finRange 6).all (fun v => decide (toriIdx.getD v.val 0 < 51)) = true := by
  decide

theorem toriIdx_lt (v : Fin 6) : toriIdx.getD v.val 0 < 51 := by
  have h := List.all_eq_true.mp toriIdx_lt_all v (List.mem_finRange v)
  simpa using h

lemma b2_eq_natCast (n : ℕ) : b2 n = (n : ZMod 2) := by
  simp [b2, show (2 : ZMod 2) = 0 from rfl]

lemma b2_eq_testBit (n : ℕ) : b2 n = if n.testBit 0 then 1 else 0 := by
  rw [b2_eq_natCast, ← ZMod.natCast_mod, Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

lemma b2_shiftRight_xor (a b k : ℕ) :
    b2 ((a ^^^ b) >>> k) = b2 (a >>> k) + b2 (b >>> k) := by
  rw [b2_eq_testBit, b2_eq_testBit, b2_eq_testBit,
      Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_shiftRight,
      Nat.testBit_xor]
  cases a.testBit (k + 0) <;> cases b.testBit (k + 0) <;> decide

/-- Pure Nat XOR combination of a mask list. -/
def xorComb (l : List ℕ) (mask : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => xorComb l mask k ^^^ (if (mask >>> k) % 2 = 1 then l.getD k 0 else 0)

lemma comb_eq_word_xorComb (l : List ℕ) (mask : ℕ) :
    (fun j : Fin 96 => ∑ i : Fin 51, b2 (mask >>> i.val) * word (l.getD i.val 0) j)
      = word (xorComb l mask 51) := by
  funext j
  have h : ∀ k : ℕ,
      (∑ i ∈ Finset.range k, b2 (mask >>> i) * b2 (l.getD i 0 >>> j.val))
        = b2 (xorComb l mask k >>> j.val) := by
    intro k
    induction k with
    | zero => simp [xorComb, b2]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, xorComb, b2_shiftRight_xor]
      congr 1
      rcases Nat.mod_two_eq_zero_or_one (mask >>> k) with hm | hm <;> simp [hm, b2_eq_natCast, ← ZMod.natCast_mod]
  simp only [word]
  rw [Fin.sum_univ_eq_sum_range (fun i => b2 (mask >>> i) * b2 (l.getD i 0 >>> j.val)) 51]
  exact h 51

/-- THE DELTA-TOOTH: the RREF basis in pivot coordinates is the identity matrix
(2,601 kernel checks). -/
theorem famR_rref_all :
    (List.finRange 51).all (fun i =>
      (List.finRange 51).all (fun j =>
        decide ((famR.getD j.val 0 >>> pivList.getD i.val 0) % 2 = if i = j then 1 else 0))) = true := by
  decide

theorem famR_rref (i j : Fin 51) : gR j (piv i) = if i = j then 1 else 0 := by
  have h := List.all_eq_true.mp famR_rref_all i (List.mem_finRange i)
  have h2 := List.all_eq_true.mp h j (List.mem_finRange j)
  have hnat : (famR.getD j.val 0 >>> pivList.getD i.val 0) % 2 = if i = j then 1 else 0 := by
    simpa using h2
  simp only [gR, word, piv, b2_eq_natCast]
  rw [← ZMod.natCast_mod, hnat]
  split_ifs <;> rfl

/-- The membership certificates: each certified generator is a combination of the basis
(51 kernel checks, each a 51-term xor). -/
theorem histF_all :
    (List.finRange 51).all (fun i =>
      decide (xorComb famR (histF.getD i.val 0) 51 = famA.getD i.val 0)) = true := by
  decide

theorem histF_tooth (i : Fin 51) :
    combR (fun k => b2 ((histF.getD i.val 0) >>> k.val)) = gA i := by
  have h := List.all_eq_true.mp histF_all i (List.mem_finRange i)
  have hnat : xorComb famR (histF.getD i.val 0) 51 = famA.getD i.val 0 := by
    simpa using h
  change (fun j : Fin 96 => ∑ k : Fin 51, b2 (histF.getD i.val 0 >>> k.val) * word (famR.getD k.val 0) j)
    = word (famA.getD i.val 0)
  rw [comb_eq_word_xorComb, hnat]

/-- The converse certificates: each basis vector is a combination of the certified
generators (51 kernel checks). -/
theorem histR_all :
    (List.finRange 51).all (fun j =>
      decide (xorComb famA (histR.getD j.val 0) 51 = famR.getD j.val 0)) = true := by
  decide

theorem histR_tooth (j : Fin 51) :
    combA (fun k => b2 ((histR.getD j.val 0) >>> k.val)) = gR j := by
  have h := List.all_eq_true.mp histR_all j (List.mem_finRange j)
  have hnat : xorComb famA (histR.getD j.val 0) 51 = famR.getD j.val 0 := by
    simpa using h
  change (fun i : Fin 96 => ∑ k : Fin 51, b2 (histR.getD j.val 0 >>> k.val) * word (famA.getD k.val 0) i)
    = word (famR.getD j.val 0)
  rw [comb_eq_word_xorComb, hnat]

/-! ## Section D — the four hypotheses as theorems -/

theorem combR_add (c₁ c₂ : Fin 51 → ZMod 2) :
    combR (c₁ + c₂) = combR c₁ + combR c₂ := by
  funext j
  simp only [combR, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem combR_zero : combR 0 = 0 := by
  funext j
  simp [combR]

theorem hC0 : 0 ∈ C_A :=
  Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, combR_zero⟩

theorem hCadd : ∀ a ∈ C_A, ∀ b ∈ C_A, a + b ∈ C_A := by
  intro a ha b hb
  obtain ⟨ca, -, hca⟩ := Finset.mem_image.mp ha
  obtain ⟨cb, -, hcb⟩ := Finset.mem_image.mp hb
  exact Finset.mem_image.mpr ⟨ca + cb, Finset.mem_univ _, by rw [combR_add, hca, hcb]⟩

/-- The injectivity core: at the pivot of any support element, the combination reads
the coefficient — every other term is the delta-tooth's zero. -/
theorem combR_at_piv (c : Fin 51 → ZMod 2) (i : Fin 51) :
    combR c (piv i) = c i * gR i (piv i) := by
  have h₀ : ∀ j ∈ (Finset.univ : Finset (Fin 51)), j ≠ i → c j * gR j (piv i) = 0 := by
    intro j _hj hji
    have hr := famR_rref i j
    rw [if_neg hji.symm] at hr
    rw [hr, mul_zero]
  have hsum := Finset.sum_eq_single
    (s := (Finset.univ : Finset (Fin 51)))
    (f := fun j => c j * gR j (piv i)) (a := i) h₀
    (fun hmem => absurd (Finset.mem_univ i) hmem)
  rw [← hsum]
  rfl

theorem combR_inj : ∀ c : Fin 51 → ZMod 2, combR c = 0 → c = 0 := by
  intro c hc
  funext i
  have h1 := congrFun hc (piv i)
  rw [combR_at_piv c i, famR_rref i i, if_pos rfl] at h1
  simpa using h1

theorem combR_inj_on :
    Set.InjOn combR (Finset.univ : Finset (Fin 51 → ZMod 2)) := by
  intro a _ha b _hb hab
  have habb : combR (a + b) = 0 := by
    rw [combR_add, hab]
    funext j
    exact SectorCoset.zmod2_add_self (combR b j)
  have hab0 := combR_inj (a + b) habb
  funext i
  have h1 : a i + b i = 0 := by
    have h2 := congrFun hab0 i
    simpa [Pi.add_apply] using h2
  calc a i = a i + 0 := by ring
    _ = a i + (b i + b i) := by rw [SectorCoset.zmod2_add_self (b i)]
    _ = (a i + b i) + b i := by ring
    _ = 0 + b i := by rw [h1]
    _ = b i := by ring

theorem card_univ_51 :
    (Finset.univ : Finset (Fin 51 → ZMod 2)).card = 2 ^ 51 := by
  have h2 : Fintype.card (ZMod 2) = 2 := by decide
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, h2]

theorem hcard : C_A.card = 2 ^ 51 := by
  have hCA : C_A = Finset.image combR (Finset.univ : Finset (Fin 51 → ZMod 2)) := rfl
  rw [hCA, Finset.card_image_of_injOn combR_inj_on, card_univ_51]

/-! ## Section E — the class map, the lift, and the definitional pairing -/

/-- The corner functional words. -/
def cW (v : Fin 6) : Fin 96 → ZMod 2 := word (cornerM.getD v.val 0)

/-- The class map: the corner-plane functionals as mask-dots (the rig's `lamEval`,
embedding machine-verified bit-exact on the code). -/
def phi (S : Fin 96 → ZMod 2) : Fin 6 → ZMod 2 :=
  fun v => SectorCoset.dot S (cW v)

/-- The twist lift: the corner combinations — the algebraic adjoint of `phi`. -/
def that (mu : Fin 6 → ZMod 2) : Fin 96 → ZMod 2 :=
  fun j => ∑ v, mu v * cW v j

/-- The pairing identity: definitional, zero data teeth — the lift is the adjoint. -/
theorem hPair_core (S : Fin 96 → ZMod 2) (mu : Fin 6 → ZMod 2) :
    SectorCoset.dot S (that mu) = SectorCoset.dot (phi S) mu := by
  simp only [SectorCoset.dot, that, phi]
  calc ∑ j, S j * ∑ v, mu v * cW v j
      = ∑ j, ∑ v, S j * (mu v * cW v j) := by
        refine Finset.sum_congr rfl (fun j _ => Finset.mul_sum _ _ _)
    _ = ∑ v, ∑ j, S j * (mu v * cW v j) := Finset.sum_comm
    _ = ∑ v, ∑ j, (S j * cW v j) * mu v := by
        refine Finset.sum_congr rfl (fun v _ =>
          Finset.sum_congr rfl (fun j _ => by ring))
    _ = ∑ v, (∑ j, S j * cW v j) * mu v := by
        refine Finset.sum_congr rfl (fun v _ => (Finset.sum_mul _ _ _).symm)
    _ = ∑ v, (fun v => SectorCoset.dot S (cW v)) v * mu v := rfl

theorem hPair : ∀ mu, ∀ S ∈ C_A,
    SectorCoset.sgn (SectorCoset.dot S (that mu)) =
    SectorCoset.sgn (SectorCoset.dot (phi S) mu) := by
  intro mu S _
  exact congrArg SectorCoset.sgn (hPair_core S mu)

/-! ## Section F — the certified instance teeth -/

/-- The six coordinate tori as words: generators of the certified family itself. -/
def toriW (v : Fin 6) : Fin 96 → ZMod 2 := gA ⟨toriIdx.getD v.val 0, toriIdx_lt v⟩

/-- THE POINCARE PAIRING IDENTITY, BOUND: each coordinate torus pairs as the standard
basis against the corner functionals (36 kernel checks — the R74 receipt's `T6_pairing`
tooth, now a theorem). -/
theorem pairing_all :
    (List.finRange 6).all (fun u =>
      (List.finRange 6).all (fun v =>
        decide (dotNat (famA.getD (toriIdx.getD v.val 0) 0) (cornerM.getD u.val 0) 96 % 2
          = if u = v then 1 else 0))) = true := by
  decide

theorem pairing_tooth (u v : Fin 6) :
    SectorCoset.dot (toriW v) (cW u) = if u = v then 1 else 0 := by
  have h := List.all_eq_true.mp pairing_all u (List.mem_finRange u)
  have h2 := List.all_eq_true.mp h v (List.mem_finRange v)
  have hnat : dotNat (famA.getD (toriIdx.getD v.val 0) 0) (cornerM.getD u.val 0) 96 % 2
      = if u = v then 1 else 0 := by
    simpa using h2
  change StarSelfDual.dot (word (famA.getD (toriIdx.getD v.val 0) 0)) (word (cornerM.getD u.val 0))
    = if u = v then 1 else 0
  rw [dot_word_eq_dotNat]
  have hmod : (dotNat (famA.getD (toriIdx.getD v.val 0) 0) (cornerM.getD u.val 0) 96 : ZMod 2)
      = ((dotNat (famA.getD (toriIdx.getD v.val 0) 0) (cornerM.getD u.val 0) 96 % 2 : ℕ) : ZMod 2) := by
    rw [ZMod.natCast_mod]
  rw [hmod, hnat]
  split_ifs <;> rfl

/-- The standard class of each torus. -/
theorem tori_class (v : Fin 6) :
    phi (toriW v) = fun u => if u = v then 1 else 0 := by
  funext u
  exact pairing_tooth u v

/-- Every certified generator is in the code (51 membership teeth via `histF`). -/
theorem famA_mem_C (i : Fin 51) : gA i ∈ C_A :=
  Finset.mem_image.mpr
    ⟨fun k => b2 ((histF.getD i.val 0) >>> k.val), Finset.mem_univ _, histF_tooth i⟩

/-- The tori are closed surfaces: members of the code (the R74 `T6_tori` tooth). -/
theorem tori_mem (v : Fin 6) : toriW v ∈ C_A := famA_mem_C _

/-! ## Section G — the capstone -/

/-- THE LOAD-BEARING STONE, BOUND: the concrete T6 sector Poisson identity, by proof.
For every twist class `c` and every integer pair `p q`, the class-c sector sum of the
concrete closed-surface code equals `2 ^ 45` times the Walsh-c sum over the twisted
dual cosets. -/
theorem r286_t6_concrete (c : Fin 6 → ZMod 2) (p q : ℤ) :
    (2 ^ 45 : ℤ) * ∑ mu, SectorCoset.sgn (SectorCoset.dot c mu) *
        ∑ F ∈ SectorCoset.shiftOf (that mu) (SectorCoset.perpOf C_A), SectorCoset.mono p q F
      = ∑ S ∈ C_A.filter (fun S => phi S = c),
          (q + p) ^ (96 - SectorCoset.wt S) * (q - p) ^ (SectorCoset.wt S) :=
  SectorCoset.r283_sector_coset_finite_volume C_A hC0 hCadd hcard phi that hPair c p q

/-! ## Section H — the coat: the image finset IS R285's span -/

/-- List indices in range are members (hand-rolled, zero name bets). -/
theorem getD_mem {l : List ℕ} {i : ℕ} (h : i < l.length) : l.getD i 0 ∈ l := by
  induction l generalizing i with
  | nil => exact absurd h (by simp)
  | cons b t ih =>
    cases i with
    | zero => exact List.mem_cons.mpr (Or.inl rfl)
    | succ k =>
      have hk : k < t.length := Nat.lt_of_succ_lt_succ h
      exact List.mem_cons_of_mem _ (ih hk)

/-- Membership gives a bounded index (hand-rolled, zero name bets). -/
theorem mem_iff_getD {l : List ℕ} {a : ℕ} (h : a ∈ l) :
    ∃ k, k < l.length ∧ l.getD k 0 = a := by
  induction l with
  | nil => exact absurd h (by simp)
  | cons b t ih =>
    rcases List.mem_cons.mp h with hb | ht
    · exact ⟨0, by simp, hb.symm⟩
    · obtain ⟨k, hk, hka⟩ := ih ht
      exact ⟨k + 1, Nat.succ_lt_succ hk, hka⟩

/-- Spans are closed under finite sums. -/
theorem span_sum (s : Finset (Fin 51)) (F : Fin 51 → (Fin 96 → ZMod 2))
    (h : ∀ i ∈ s, SpanMem RA (F i)) : SpanMem RA (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact SpanMem.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact SpanMem.xadd (h a (Finset.mem_insert_self a s))
      (ih (fun x hx => h x (Finset.mem_insert_of_mem hx)))

/-- The support of a coefficient function. -/
def supp51 (c : Fin 51 → ZMod 2) : Finset (Fin 51) :=
  Finset.univ.filter (fun i => c i = 1)

/-- A combination collapses to its support sum. -/
theorem sum_supp (c : Fin 51 → ZMod 2) (F : Fin 51 → (Fin 96 → ZMod 2)) :
    ∑ i, c i • F i = ∑ i ∈ supp51 c, F i := by
  have hdef : supp51 c =
      (Finset.univ : Finset (Fin 51)).filter (fun i => c i = 1) := rfl
  rw [hdef, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases h : c i = 1
  · simp [h, one_smul]
  · have hc0 : c i = 0 := (SectorCoset.zmod2_cases (c i)).resolve_right h
    simp [hc0, zero_smul]

theorem combR_eq_funsum (c : Fin 51 → ZMod 2) : combR c = ∑ i, c i • gR i := by
  funext j
  simp only [combR, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem combR_eq_sum (c : Fin 51 → ZMod 2) : combR c = ∑ i ∈ supp51 c, gR i := by
  rw [combR_eq_funsum, sum_supp]

theorem combA_eq_funsum (c : Fin 51 → ZMod 2) : combA c = ∑ i, c i • gA i := by
  funext j
  simp only [combA, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem combA_eq_sum (c : Fin 51 → ZMod 2) : combA c = ∑ i ∈ supp51 c, gA i := by
  rw [combA_eq_funsum, sum_supp]

/-- Each certified generator is in R285's span (trivially — it is a generator). -/
theorem gA_mem_span (i : Fin 51) : SpanMem RA (gA i) :=
  SpanMem.gen (List.mem_map_of_mem (getD_mem (by rw [famA_length]; exact i.isLt)))

/-- Each basis vector is in R285's span (51 converse-certificate teeth, closed under
sums). -/
theorem gR_mem_span (j : Fin 51) : SpanMem RA (gR j) := by
  rw [← histR_tooth j, combA_eq_sum]
  exact span_sum _ _ (fun i _ => gA_mem_span i)

/-- The code contains R285's span. -/
theorem spanmem_to_mem {v : Fin 96 → ZMod 2} (h : SpanMem RA v) : v ∈ C_A := by
  induction h with
  | zero => exact hC0
  | @gen r hr =>
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hr
    obtain ⟨k, hk, hkm⟩ := mem_iff_getD hm
    rw [famA_length] at hk
    rw [← hkm]
    exact famA_mem_C ⟨k, hk⟩
  | @xadd v w _ _ ihv ihw => exact hCadd v ihv w ihw

/-- R285's span contains the code. -/
theorem mem_to_spanmem {v : Fin 96 → ZMod 2} (h : v ∈ C_A) : SpanMem RA v := by
  obtain ⟨c, -, hcv⟩ := Finset.mem_image.mp h
  rw [← hcv, combR_eq_sum]
  exact span_sum _ _ (fun i _ => gR_mem_span i)

/-- THE COAT: the image finset is exactly R285's `SpanMem RA` span — the code the
identity runs on is the code R285 proved formally self-dual, not literally. -/
theorem r286_code_iff {v : Fin 96 → ZMod 2} : v ∈ C_A ↔ SpanMem RA v :=
  ⟨mem_to_spanmem, spanmem_to_mem⟩

#print axioms r286_t6_concrete
#print axioms r286_code_iff
#print axioms pairing_tooth
#print axioms hcard

end T6Concrete
