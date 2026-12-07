import Mathlib
import YangMills.DualBook.StarSelfDual
import YangMills.DualBook.SectorCoset
import YangMills.DualBook.FormalSelfDual
import YangMills.DualBook.T6Concrete
import YangMills.DualBook.CosetDistinct

-- The 2,601-tooth delta decide, the 408 lift teeth and the 96-point function-equality
-- decides are the same depth class as R285/R286's green teeth, which needed this on Monty.
set_option maxRecDepth 100000

/-!
# R288 — the B-side binding: the mirror code meets the sector capstone, honestly

THE RULING. R286 bound the concrete T6 sector Poisson identity on the closed-surface code
`C_A` and named the follow-up stones: the coset-distinctness corollary (R287, done) and the
B-side binding — the same machinery on the mirror code. This module is that binding, and
it had to be RE-RULED mid-window by its own preflight, exactly as the refute-before-author
law demands:

THE REFUTATION. The plan assumed the B-side mirror of R287: six B-side tori of the standard
corner classes, witness against every nonzero class, 64 distinct dual cosets. The machine
refuted it before a line of Lean was written: the class map `phi` restricted to `C_B` has
image of dimension 3, not 6. NO standard corner class is solvable on the cube-even code.
The kernel `W = {nu | that nu ∈ perpOf C_B}` is an 8-element subspace of F_2^6 — the
64 shifted dual cosets COLLIDE along it. The mirror of `r287_dual_cosets_distinct` is FALSE
on the B-side, and this module proves the TRUE structure instead.

THE HONEST GEOMETRY. The six corner words are themselves generators of the cube-even
family (`cornerIdx` — the receipt's `cornersCubeEven` note, now a theorem), so every
twist lift `that mu` lands INSIDE the mirror code. The class pairing on `C_B` therefore
carries a 3-dimensional radical: the image of `phi` is the 8-element group spanned by
the three torus classes `torClassB` (a famB2-combination basis, `toriHistB`), and the
lift kernel `W8` is its orthogonal. The capstone pair of this module:

* `r288_kernel_iff` — `that nu ∈ perpOf C_B ↔ nu ∈ W8`: the lift lands in the dual of
  the mirror code EXACTLY on the 8-element kernel. Forward by the three tori (the failed
  parity check IS the certificate, the raw-row law); backward by 408 kernel decide teeth.
* `r288_coset_structure` — two classes give the same shifted dual coset IFF their
  difference lies in `W8`. The class-to-coset map factors through the 8-element quotient
  F_2^6 / W: eight distinct dual cosets, each carried by eight classes of the 64-sum.
  On the A-side (R287) the same statement holds with `W8` a singleton — the honest
  B-side analogue, one law covering both books.

THE MAIN CAPSTONE. `r288_t6_concrete_B` binds the abstract sector-coset Poisson identity
(`r283_sector_coset_finite_volume`) to the cube-even code `C_B := Finset.image combB2
Finset.univ`: `2 ^ 51` elements, containing zero, closed under pointwise addition, paired
to the SAME corner class machinery (`phi`, `that`, `hPair_core` — the adjoint pairing is
S-universal, no code assumption). The identity needs no surjectivity of the class map; the
64-sum runs over the classes with their honest 8-fold multiplicity. The dual book of the
L=2 star now rests on proof, not receipt.

THE COAT. `r288_code_iff` identifies the image finset with R285's `SpanMem RB` span — the
code the identity runs on is exactly the code R285 proved formally self-dual (against
`RA`, by the raw constraint row `wB`), not literally. And `r288_wB_mem_perpB` places that
very row inside `perpOf C_B` — the R285 witness is a member of the B-dual, binding the two
modules.

Data provenance: every mask below is spliced by script from the R288 preflight
(`r288_preflight2.json`), which derived it from the Monty-green R285/R286 modules by exact
GF(2) elimination (true Gauss-Jordan: the v1 preflight's REF-only bug was caught by its
own delta tooth before any splice). No hand-typed digits; the kernel re-checks every tooth
on the literals. The packing is gap0 bits 0-23, gap1 bits 24-47, plate0 bits 48-71,
plate1 bits 72-95.

NAMED DEBT (honest, held): the O6 alpha-border (R277+ era, untouched); the DP-table
binding (the M3-class enumeration-to-tables bridge); the 8-fold multiplicity REGROUPING
of the 64-class sum into the 8 quotient classes (the counting corollary of
`r288_coset_structure`, a bookkeeping window); uniformity in L. The Clay crossing is
NEVER claimed by this module.
-/

namespace CubeEven

open Finset
open SectorCoset
open T6Concrete
open FormalSelfDual
open CosetDistinct

/-! ## Section A — the spliced data (machine-extracted, never hand-typed) -/

/-- The full RREF basis of the certified cube-even family `famB` (51 generators,
pivot-sorted ascending). Machine-spliced from the R288 preflight, which derived it from
the Monty-green R285 module (the certified data source) by exact GF(2) elimination. -/
def famB2 : List ℕ :=
[
  20575350765900473359663105, 41150701531726091210719234, 82230567566358708771356676, 164461135132418264346394632, 20929528252116338714083344, 41859056504156535711072288,
  82584745052574578420744256, 165169490104848713141715072, 5261259334062539910852641024, 10522504501025180954168132096, 21045037336249259968021136384, 42090018004100723816672528384,
  5261471840554269173736280064, 10522717007516910217051774976, 21045887362216175920044064768, 42090868030067640868207099904, 1551051826565584624310878208, 3098476875672296773795315712,
  1561932158942105291767152640, 3109357208048835033437831168, 24816829225049353988974051328, 49575630010756748380725051392, 24990914543073684668274442240, 49749715328781360535005298688,
  37429180366848, 2852126720, 149576732377088, 38071395418112, 150223997370368, 225137890689024,
  876173328384, 225331164217344, 16492674416640, 263882790666240, 10687514067695053655913791488, 165027828946787157768404992,
  42090587196873016861163257856, 642241879950868581711872, 10687584903196518825242656768, 165169499949717496426135552, 42090870538878877538478718976, 3105730615705941433257033728,
  12089258916722232126341120, 3109357393380958102894936064, 49691689851295062932112539648, 193428142667555714021457920, 49749718294095329646318977024, 928455084804267427302998016,
  3713820339217069709211992064, 14855281356868278836847968256, 59421125427473115347391873024
]

/-- The pivot bit of each `famB2` basis vector (ascending, distinct). -/
def pivListB : List ℕ :=
[
  0, 1, 2, 3, 4, 5,
  6, 7, 8, 9, 10, 11,
  12, 13, 14, 15, 16, 17,
  18, 19, 20, 21, 22, 23,
  24, 25, 26, 28, 30, 32,
  34, 36, 40, 44, 48, 49,
  50, 51, 52, 53, 54, 56,
  57, 58, 60, 61, 62, 64,
  66, 68, 70
]

/-- The famB indices of the six corner words: the corners are cube-even generators
themselves (the receipt's `cornersCubeEven` note). -/
def cornerIdx : List ℕ :=
[
  0, 2, 5, 34, 38, 44
]

/-- `histFB i`: the coefficient mask expressing the i-th `famB` generator as a
combination of the `famB2` basis. -/
def histFB : List ℕ :=
[
  85, 170, 13056, 21811, 39219, 983040,
  1115395, 2230787, 4457740, 8849932, 486539264, 33554432,
  2684354560, 3942645760, 2868903936, 4294967296, 14545846272, 50331648,
  1677721600, 4362076160, 878857687296, 1460439875601, 432214642978, 15397458083840,
  19877125423105, 39754250846210, 79250803654660, 15569256775688, 428813829865472, 6597069897728,
  703739518255360, 51539608064, 1273445992170496, 6803228329984, 292057776128, 294742135040,
  292208771089, 294775689506, 10995116277760, 10999411572736, 16777217, 33554434,
  10995183386628, 10999411572744, 140737488355328, 4295032832, 140737488486400, 536871168,
  140737488355840, 5368775680, 140737488488448
]

/-- `histRB j`: the coefficient mask expressing the j-th `famB2` basis vector as a
combination of the `famB` generators. -/
def histRB : List ℕ :=
[
  1099511760896, 2199023257600, 4672924975104, 9345848836096, 1185411125248, 2370821947392,
  4758824343553, 9517647529986, 140737489199104, 299067162755072, 598134325534720, 1196268651020288,
  140789028810752, 299118702366724, 598340483948552, 1196474809466896, 35184372121600, 87960930222080,
  36009005809664, 88785563975712, 706985977577536, 1410673418567808, 716881581572352, 1420569023611392,
  133120, 2048, 557056, 151552, 580608, 843776,
  24576, 847872, 32768, 983040, 308552744828928, 9483434590208,
  1196415220973568, 137443147776, 308569924698112, 9517795377152, 1196483942547456, 88511231295488,
  549764202496, 88786109202432, 1417281376616448, 10995284049920, 1420579961831424, 17592186044416,
  105553921572864, 422215686291456, 1688862745165824
]

/-- The 8-element lift kernel, as class masks: `nuOf m` for `m ∈ w8masks` spans exactly
the classes whose corner-combination lift lands in the B-dual. -/
def w8masks : List ℕ :=
[
  0, 11, 21, 30, 38, 45,
  51, 56
]

/-- The 3-element image basis: the classes of the three B-side tori. -/
def torClassMasks : List ℕ :=
[
  7, 25, 42
]

/-- `toriHistB k`: the famB2-coefficient mask of the k-th B-side torus (a code word of
class `torClassB k`). -/
def toriHistB : List ℕ :=
[
  65793, 1, 256
]

theorem famB2_length : famB2.length = 51 := by rfl
theorem pivListB_length : pivListB.length = 51 := by rfl
theorem cornerIdx_length : cornerIdx.length = 6 := by rfl
theorem histFB_length : histFB.length = 51 := by rfl
theorem histRB_length : histRB.length = 51 := by rfl
theorem w8masks_length : w8masks.length = 8 := by rfl
theorem torClassMasks_length : torClassMasks.length = 3 := by rfl
theorem toriHistB_length : toriHistB.length = 3 := by rfl

/-! ## Section B — the words, the code as a Finset image, the class helpers -/

/-- The RREF basis as indexed words. -/
def gB2 (i : Fin 51) : Fin 96 → ZMod 2 := word (famB2.getD i.val 0)

/-- The original certified family as indexed words. -/
def gBo (i : Fin 51) : Fin 96 → ZMod 2 := word (famB.getD i.val 0)

/-- The combination map over the RREF basis. -/
def combB2 (c : Fin 51 → ZMod 2) : Fin 96 → ZMod 2 :=
  fun j => ∑ i, c i * gB2 i j

/-- The combination map over the certified family. -/
def combBo (c : Fin 51 → ZMod 2) : Fin 96 → ZMod 2 :=
  fun j => ∑ i, c i * gBo i j

/-- The cube-even code as a legal Finset: the image of the whole coefficient
space under `combB2`. -/
def C_B : Finset (Fin 96 → ZMod 2) := Finset.image combB2 Finset.univ

/-- A class mask read as a class function. -/
def nuOf (m : ℕ) : Fin 6 → ZMod 2 := fun v => b2 (m >>> v.val)

/-- The lift kernel as a Finset: the image of the 8 kernel masks. -/
def W8 : Finset (Fin 6 → ZMod 2) :=
  Finset.image (fun k : Fin 8 => nuOf (w8masks.getD k.val 0)) Finset.univ

/-- The k-th B-side torus: a code word (a famB2 combination). -/
def toriB (k : Fin 3) : Fin 96 → ZMod 2 :=
  combB2 (fun i => b2 ((toriHistB.getD k.val 0) >>> i.val))

/-- The class of the k-th B-side torus. -/
def torClassB (k : Fin 3) : Fin 6 → ZMod 2 :=
  nuOf (torClassMasks.getD k.val 0)

/-! ## Section C — the kernel teeth (the decide-all idiom, Monty-proven since R285) -/

private lemma two_eq_zero_zmod2 : (2 : ZMod 2) = 0 := by decide

private lemma zmod2_eq_zero_of_mod_two_eq_zero {m : ℕ} (hm : m % 2 = 0) : (m : ZMod 2) = 0 := by
  rw [ZMod.natCast_eq_zero_iff]
  exact Nat.dvd_of_mod_eq_zero hm

private lemma zmod2_eq_of_mod_two_eq {a b : ℕ} (hab : a % 2 = b % 2) :
    (a : ZMod 2) = (b : ZMod 2) := by
  have hda : (a : ZMod 2) = ((a % 2 : ℕ) : ZMod 2) := by
    conv_lhs => rw [← Nat.div_add_mod a 2]
    simp [Nat.cast_add, Nat.cast_mul, two_eq_zero_zmod2]
  have hdb : (b : ZMod 2) = ((b % 2 : ℕ) : ZMod 2) := by
    conv_lhs => rw [← Nat.div_add_mod b 2]
    simp [Nat.cast_add, Nat.cast_mul, two_eq_zero_zmod2]
  rw [hda, hdb, hab]

private lemma b2_eq_natCast (n : ℕ) : b2 n = ((n % 2 : ℕ) : ZMod 2) := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have hn : (n : ZMod 2) = 0 := zmod2_eq_zero_of_mod_two_eq_zero h
    simp only [b2, h, hn, two_eq_zero_zmod2]
    simp
  · have hn : (n : ZMod 2) = 1 := zmod2_eq_of_mod_two_eq (by omega : n % 2 = 1 % 2)
    simp only [b2, h, hn, two_eq_zero_zmod2]
    simp

private lemma sum_fin_eq_list_sum {n : ℕ} (f : Fin n → ℕ) :
    (∑ i : Fin n, (f i : ZMod 2)) = (((List.finRange n).map f).sum : ZMod 2) := by
  rw [← Nat.cast_sum]
  rfl

private lemma bit_eq_testBit_toNat (n j : ℕ) : (n >>> j) % 2 = (n.testBit j).toNat := by
  simp only [Nat.testBit]
  rcases Nat.mod_two_eq_zero_or_one (n >>> j) with h | h <;> simp [h]

private lemma testBit_xor_zmod2 (a b j : ℕ) :
    ((((a ^^^ b) >>> j) % 2 : ℕ) : ZMod 2) =
    (((a >>> j) % 2 : ℕ) : ZMod 2) + (((b >>> j) % 2 : ℕ) : ZMod 2) := by
  rw [bit_eq_testBit_toNat, bit_eq_testBit_toNat, bit_eq_testBit_toNat, Nat.testBit_xor]
  cases a.testBit j <;> cases b.testBit j <;> decide

private lemma foldl_xor_bit {α : Type*} (l : List α) (f : α → ℕ) (init j : ℕ) :
    ((((l.foldl (fun acc x => acc ^^^ f x) init) >>> j) % 2 : ℕ) : ZMod 2) =
    (((init >>> j) % 2 : ℕ) : ZMod 2) + ((l.map (fun x => (f x >>> j) % 2)).sum : ZMod 2) := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, Nat.cast_add]
    rw [ih, testBit_xor_zmod2]
    ring

private def natXorComb (mask : ℕ) (fam : List ℕ) : ℕ :=
  (List.finRange 51).foldl (fun acc k => acc ^^^ (if (mask >>> k.val) % 2 = 1 then fam.getD k.val 0 else 0)) 0

private def natThatMask (m : ℕ) : ℕ :=
  (List.finRange 6).foldl (fun acc v => acc ^^^ (if (m >>> v.val) % 2 = 1 then cornerM.getD v.val 0 else 0)) 0

private lemma mul_bit_eq_ite (c x j : ℕ) :
    ((c % 2) * ((x >>> j) % 2)) = (((if c % 2 = 1 then x else 0) >>> j) % 2) := by
  rcases Nat.mod_two_eq_zero_or_one c with h | h <;> simp [h]

private lemma combB2_eq_natXorComb (mask : ℕ) (j : Fin 96) :
    combB2 (fun k => b2 (mask >>> k.val)) j = (((natXorComb mask famB2 >>> j.val) % 2 : ℕ) : ZMod 2) := by
  have h1 : combB2 (fun k => b2 (mask >>> k.val)) j =
      ∑ k : Fin 51, (((((if (mask >>> k.val) % 2 = 1 then famB2.getD k.val 0 else 0) >>> j.val) % 2) : ℕ) : ZMod 2) := by
    refine Finset.sum_congr rfl (fun k _ => ?_)
    dsimp only [gB2, word]
    rw [b2_eq_natCast, b2_eq_natCast, ← Nat.cast_mul, mul_bit_eq_ite]
  rw [h1, sum_fin_eq_list_sum, natXorComb, foldl_xor_bit]
  simp only [Nat.zero_shiftRight, Nat.zero_mod, Nat.cast_zero, zero_add]

private lemma combBo_eq_natXorComb (mask : ℕ) (j : Fin 96) :
    combBo (fun k => b2 (mask >>> k.val)) j = (((natXorComb mask famB >>> j.val) % 2 : ℕ) : ZMod 2) := by
  have h1 : combBo (fun k => b2 (mask >>> k.val)) j =
      ∑ k : Fin 51, (((((if (mask >>> k.val) % 2 = 1 then famB.getD k.val 0 else 0) >>> j.val) % 2) : ℕ) : ZMod 2) := by
    refine Finset.sum_congr rfl (fun k _ => ?_)
    dsimp only [gBo, word]
    rw [b2_eq_natCast, b2_eq_natCast, ← Nat.cast_mul, mul_bit_eq_ite]
  rw [h1, sum_fin_eq_list_sum, natXorComb, foldl_xor_bit]
  simp only [Nat.zero_shiftRight, Nat.zero_mod, Nat.cast_zero, zero_add]

private lemma that_nuOf_eq_natThatMask (m : ℕ) (j : Fin 96) :
    that (nuOf m) j = (((natThatMask m >>> j.val) % 2 : ℕ) : ZMod 2) := by
  have h1 : that (nuOf m) j =
      ∑ v : Fin 6, (((((if (m >>> v.val) % 2 = 1 then cornerM.getD v.val 0 else 0) >>> j.val) % 2) : ℕ) : ZMod 2) := by
    refine Finset.sum_congr rfl (fun v _ => ?_)
    dsimp only [nuOf, cW, word]
    rw [b2_eq_natCast, b2_eq_natCast, ← Nat.cast_mul, mul_bit_eq_ite]
  rw [h1, sum_fin_eq_list_sum, natThatMask, foldl_xor_bit]
  simp only [Nat.zero_shiftRight, Nat.zero_mod, Nat.cast_zero, zero_add]

private def natDot96 (a b : ℕ) : ℕ :=
  ((List.finRange 96).map (fun j => ((a >>> j.val) % 2) * ((b >>> j.val) % 2))).sum % 2

/-- Every pivot index is a legal word coordinate (51 teeth). -/
theorem pivListB_lt_all :
    (List.finRange 51).all (fun i => decide (pivListB.getD i.val 0 < 96)) = true := by
  decide

theorem pivListB_lt (i : Fin 51) : pivListB.getD i.val 0 < 96 := by
  have h := List.all_eq_true.mp pivListB_lt_all i (List.mem_finRange i)
  simpa using h

/-- The pivot of each basis vector, as a word coordinate. -/
def pivB : Fin 51 → Fin 96 := fun i => ⟨pivListB.getD i.val 0, pivListB_lt i⟩

/-- THE DELTA-TOOTH: the RREF basis in pivot coordinates is the identity matrix
(2,601 kernel checks). -/
theorem famB2_rref_all :
    (List.finRange 51).all (fun i =>
      (List.finRange 51).all (fun j =>
        decide (((famB2.getD j.val 0 >>> pivListB.getD i.val 0) % 2) = if i = j then 1 else 0))) = true := by
  decide

theorem famB2_rref (i j : Fin 51) : gB2 j (pivB i) = if i = j then 1 else 0 := by
  have h := List.all_eq_true.mp famB2_rref_all i (List.mem_finRange i)
  have h2 := List.all_eq_true.mp h j (List.mem_finRange j)
  have hnat : (famB2.getD j.val 0 >>> pivListB.getD i.val 0) % 2 = if i = j then 1 else 0 := by
    simpa using h2
  have hb : gB2 j (pivB i) = (((famB2.getD j.val 0 >>> pivListB.getD i.val 0) % 2 : ℕ) : ZMod 2) :=
    b2_eq_natCast _
  rw [hb, hnat]
  by_cases hij : i = j <;> simp [hij]

/-- The membership certificates: each certified generator is a combination of the basis
(51 kernel checks via Nat.xor). -/
theorem histFB_all :
    (List.finRange 51).all (fun i =>
      decide (natXorComb (histFB.getD i.val 0) famB2 = famB.getD i.val 0)) = true := by
  decide

theorem histFB_tooth (i : Fin 51) :
    combB2 (fun k => b2 ((histFB.getD i.val 0) >>> k.val)) = gBo i := by
  funext j
  have h := List.all_eq_true.mp histFB_all i (List.mem_finRange i)
  have hnat : natXorComb (histFB.getD i.val 0) famB2 = famB.getD i.val 0 := by simpa using h
  rw [combB2_eq_natXorComb, hnat]
  exact (b2_eq_natCast _).symm

/-- The converse certificates: each basis vector is a combination of the certified
generators (51 kernel checks via Nat.xor). -/
theorem histRB_all :
    (List.finRange 51).all (fun j =>
      decide (natXorComb (histRB.getD j.val 0) famB = famB2.getD j.val 0)) = true := by
  decide

theorem histRB_tooth (j : Fin 51) :
    combBo (fun k => b2 ((histRB.getD j.val 0) >>> k.val)) = gB2 j := by
  funext x
  have h := List.all_eq_true.mp histRB_all j (List.mem_finRange j)
  have hnat : natXorComb (histRB.getD j.val 0) famB = famB2.getD j.val 0 := by simpa using h
  rw [combBo_eq_natXorComb, hnat]
  exact (b2_eq_natCast _).symm

/-- Every corner index is in range (6 teeth). -/
theorem cornerIdx_lt_all :
    (List.finRange 6).all (fun v => decide (cornerIdx.getD v.val 0 < 51)) = true := by
  decide

theorem cornerIdx_lt (v : Fin 6) : cornerIdx.getD v.val 0 < 51 := by
  have h := List.all_eq_true.mp cornerIdx_lt_all v (List.mem_finRange v)
  simpa using h

/-- THE CORNERS-ARE-CUBE-EVEN TOOTH: each corner word is a famB generator (6 teeth). -/
theorem corner_eq_all :
    (List.finRange 6).all (fun v =>
      decide (famB.getD (cornerIdx.getD v.val 0) 0 = cornerM.getD v.val 0)) = true := by
  decide

theorem corner_eq (v : Fin 6) :
    famB.getD (cornerIdx.getD v.val 0) 0 = cornerM.getD v.val 0 := by
  have h := List.all_eq_true.mp corner_eq_all v (List.mem_finRange v)
  simpa using h

/-- THE 408 LIFT TEETH: every kernel lift pairs zero against all 51 certified generators
(8 x 51 kernel checks — the backward direction of the kernel iff). -/
theorem w8_lift_all :
    (List.finRange 8).all (fun k =>
      let tm := natThatMask (w8masks.getD k.val 0)
      (List.finRange 51).all (fun i =>
        decide (natDot96 (famB.getD i.val 0) tm = 0))) = true := by
  decide

theorem w8_lift_tooth (k : Fin 8) (i : Fin 51) :
    SectorCoset.dot (gBo i) (that (nuOf (w8masks.getD k.val 0))) = 0 := by
  have h := List.all_eq_true.mp w8_lift_all k (List.mem_finRange k)
  have h2 := List.all_eq_true.mp h i (List.mem_finRange i)
  have hnat : natDot96 (famB.getD i.val 0) (natThatMask (w8masks.getD k.val 0)) = 0 := by
    simpa using h2
  have hdot : SectorCoset.dot (gBo i) (that (nuOf (w8masks.getD k.val 0))) =
      ∑ j : Fin 96, (((((famB.getD i.val 0 >>> j.val) % 2) * ((natThatMask (w8masks.getD k.val 0) >>> j.val) % 2)) : ℕ) : ZMod 2) := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    dsimp only [gBo, word]
    rw [b2_eq_natCast, that_nuOf_eq_natThatMask, Nat.cast_mul]
  rw [hdot, sum_fin_eq_list_sum]
  exact zmod2_eq_zero_of_mod_two_eq_zero hnat

/-- THE TORI-CLASS TEETH: each B-side torus carries exactly its basis class
(3 kernel checks). -/
theorem toriB_class_all :
    (List.finRange 3).all (fun k =>
      (List.finRange 6).all (fun v =>
        decide (natDot96 (natXorComb (toriHistB.getD k.val 0) famB2) (cornerM.getD v.val 0) =
          (torClassMasks.getD k.val 0 >>> v.val) % 2))) = true := by
  decide

private lemma phi_eq_of_natDot96 (w : Fin 96 → ZMod 2) (a : ℕ) (v : Fin 6) (r : ℕ)
    (hw : ∀ j : Fin 96, w j = (((a >>> j.val) % 2 : ℕ) : ZMod 2))
    (hnat : natDot96 a (cornerM.getD v.val 0) = r % 2) :
    phi w v = ((r % 2 : ℕ) : ZMod 2) := by
  have hphi : phi w v =
      ∑ j : Fin 96, (((((a >>> j.val) % 2) * ((cornerM.getD v.val 0 >>> j.val) % 2)) : ℕ) : ZMod 2) := by
    dsimp only [phi, SectorCoset.dot]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hw j]
    dsimp only [cW, word]
    rw [b2_eq_natCast, Nat.cast_mul]
  rw [hphi, sum_fin_eq_list_sum]
  dsimp only [natDot96] at hnat
  exact zmod2_eq_of_mod_two_eq (by rw [hnat, Nat.mod_mod])

theorem toriB_class (k : Fin 3) : phi (toriB k) = torClassB k := by
  funext v
  have h := List.all_eq_true.mp toriB_class_all k (List.mem_finRange k)
  have h2 := List.all_eq_true.mp h v (List.mem_finRange v)
  have hnat : natDot96 (natXorComb (toriHistB.getD k.val 0) famB2) (cornerM.getD v.val 0) =
      (torClassMasks.getD k.val 0 >>> v.val) % 2 := of_decide_eq_true h2
  rw [phi_eq_of_natDot96 (toriB k) (natXorComb (toriHistB.getD k.val 0) famB2) v
    (torClassMasks.getD k.val 0 >>> v.val) (fun j => combB2_eq_natXorComb _ j) hnat]
  exact (b2_eq_natCast _).symm

/-! ## Section D — the four hypotheses as theorems -/

theorem combB2_add (c₁ c₂ : Fin 51 → ZMod 2) :
    combB2 (c₁ + c₂) = combB2 c₁ + combB2 c₂ := by
  funext j
  simp only [combB2, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem combB2_zero : combB2 0 = 0 := by
  funext j
  simp [combB2]

theorem hC0_B : 0 ∈ C_B :=
  Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, combB2_zero⟩

theorem hCadd_B : ∀ a ∈ C_B, ∀ b ∈ C_B, a + b ∈ C_B := by
  intro a ha b hb
  obtain ⟨ca, -, hca⟩ := Finset.mem_image.mp ha
  obtain ⟨cb, -, hcb⟩ := Finset.mem_image.mp hb
  exact Finset.mem_image.mpr ⟨ca + cb, Finset.mem_univ _, by rw [combB2_add, hca, hcb]⟩

/-- The injectivity core: at the pivot of any support element, the combination reads
the coefficient — every other term is the delta-tooth's zero. -/
theorem combB2_at_piv (c : Fin 51 → ZMod 2) (i : Fin 51) :
    combB2 c (pivB i) = c i * gB2 i (pivB i) := by
  have h₀ : ∀ j ∈ (Finset.univ : Finset (Fin 51)), j ≠ i → c j * gB2 j (pivB i) = 0 := by
    intro j _hj hji
    have hr := famB2_rref i j
    simp [hji.symm] at hr
    rw [hr, mul_zero]
  have hsum := Finset.sum_eq_single
    (s := (Finset.univ : Finset (Fin 51)))
    (f := fun j => c j * gB2 j (pivB i)) (a := i) h₀
    (fun hmem => absurd (Finset.mem_univ i) hmem)
  rw [← hsum]
  rfl

theorem combB2_inj : ∀ c : Fin 51 → ZMod 2, combB2 c = 0 → c = 0 := by
  intro c hc
  funext i
  have h1 := congrFun hc (pivB i)
  simp [combB2_at_piv c i, famB2_rref i i] at h1
  simpa using h1

theorem combB2_inj_on :
    Set.InjOn combB2 (Finset.univ : Finset (Fin 51 → ZMod 2)) := by
  intro a _ha b _hb hab
  have habb : combB2 (a + b) = 0 := by
    rw [combB2_add, hab]
    funext j
    exact SectorCoset.zmod2_add_self (combB2 b j)
  have hab0 := combB2_inj (a + b) habb
  funext i
  have h1 : a i + b i = 0 := by
    have h2 := congrFun hab0 i
    simpa [Pi.add_apply] using h2
  calc a i = a i + 0 := by ring
    _ = a i + (b i + b i) := by rw [SectorCoset.zmod2_add_self (b i)]
    _ = (a i + b i) + b i := by ring
    _ = 0 + b i := by rw [h1]
    _ = b i := by ring

theorem hcard_B : C_B.card = 2 ^ 51 := by
  have hCB : C_B = Finset.image combB2 (Finset.univ : Finset (Fin 51 → ZMod 2)) := rfl
  rw [hCB, Finset.card_image_of_injOn combB2_inj_on, card_univ_51]

/-! ## Section E — the shared class machinery, the definitional pairing -/

/-- The pairing identity on the mirror code: definitional, zero data teeth — the lift
is the adjoint of the class map (S-universal, R286's `hPair_core` reused as-is). -/
theorem hPair_B : ∀ mu, ∀ S ∈ C_B,
    SectorCoset.sgn (SectorCoset.dot S (that mu)) =
    SectorCoset.sgn (SectorCoset.dot (phi S) mu) := by
  intro mu S _
  exact congrArg SectorCoset.sgn (hPair_core S mu)

/-! ## Section F — the main capstone: the B-book sector Poisson identity, by proof -/

/-- THE B-SIDE BINDING, the load-bearing stone: the concrete T6 sector Poisson identity
on the cube-even code. For every twist class `c` and every integer pair `p q`, the
class-c sector sum of the mirror code equals `2 ^ 45` times the Walsh-c sum over the
twisted dual cosets — the identity the R74 receipts certified numerically for the
B-book (r74_bookB), now derived from first principles. -/
theorem r288_t6_concrete_B (c : Fin 6 → ZMod 2) (p q : ℤ) :
    (2 ^ 45 : ℤ) * ∑ mu, SectorCoset.sgn (SectorCoset.dot c mu) *
        ∑ F ∈ SectorCoset.shiftOf (that mu) (SectorCoset.perpOf C_B), SectorCoset.mono p q F
      = ∑ S ∈ C_B.filter (fun S => phi S = c),
          (q + p) ^ (96 - SectorCoset.wt S) * (q - p) ^ (SectorCoset.wt S) :=
  SectorCoset.r283_sector_coset_finite_volume C_B hC0_B hCadd_B hcard_B phi that hPair_B c p q

/-! ## Section G — membership and the coat: the image finset IS R285's span -/

/-- Every certified generator is in the code (51 membership teeth via `histFB`). -/
theorem famBo_mem_C (i : Fin 51) : gBo i ∈ C_B :=
  Finset.mem_image.mpr
    ⟨fun k => b2 ((histFB.getD i.val 0) >>> k.val), Finset.mem_univ _, histFB_tooth i⟩

/-- Every RB member is an indexed generator (the bridge for perpOf membership checks). -/
theorem gBo_of_mem_RB {r : Fin 96 → ZMod 2} (hr : r ∈ RB) : ∃ i : Fin 51, r = gBo i := by
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hr
  obtain ⟨k, hk, hkm⟩ := mem_iff_getD hm
  rw [famB_length] at hk
  refine ⟨⟨k, hk⟩, ?_⟩
  show word m = word (famB.getD k 0)
  rw [hkm]

/-- Each certified generator is in R285's span (trivially — it is a generator). -/
theorem gBo_mem_span (i : Fin 51) : StarSelfDual.SpanMem RB (gBo i) :=
  StarSelfDual.SpanMem.gen (List.mem_map_of_mem (getD_mem (by rw [famB_length]; exact i.isLt)))

/-- Spans are closed under finite sums (the RB version). -/
theorem span_sum_B (s : Finset (Fin 51)) (F : Fin 51 → (Fin 96 → ZMod 2))
    (h : ∀ i ∈ s, StarSelfDual.SpanMem RB (F i)) :
    StarSelfDual.SpanMem RB (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact StarSelfDual.SpanMem.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact StarSelfDual.SpanMem.xadd (h a (Finset.mem_insert_self a s))
      (ih (fun x hx => h x (Finset.mem_insert_of_mem hx)))

theorem combB2_eq_funsum (c : Fin 51 → ZMod 2) : combB2 c = ∑ i, c i • gB2 i := by
  funext j
  simp only [combB2, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem combB2_eq_sum (c : Fin 51 → ZMod 2) : combB2 c = ∑ i ∈ supp51 c, gB2 i := by
  rw [combB2_eq_funsum, sum_supp]

theorem combBo_eq_funsum (c : Fin 51 → ZMod 2) : combBo c = ∑ i, c i • gBo i := by
  funext j
  simp only [combBo, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem combBo_eq_sum (c : Fin 51 → ZMod 2) : combBo c = ∑ i ∈ supp51 c, gBo i := by
  rw [combBo_eq_funsum, sum_supp]

/-- Each basis vector is in R285's span (51 converse-certificate teeth, closed under
sums). -/
theorem gB2_mem_span (j : Fin 51) : StarSelfDual.SpanMem RB (gB2 j) := by
  rw [← histRB_tooth j, combBo_eq_sum]
  exact span_sum_B _ _ (fun i _ => gBo_mem_span i)

/-- The code contains R285's span. -/
theorem spanmem_to_mem_B {v : Fin 96 → ZMod 2} (h : StarSelfDual.SpanMem RB v) : v ∈ C_B := by
  induction h with
  | zero => exact hC0_B
  | @gen r hr =>
    obtain ⟨i, rfl⟩ := gBo_of_mem_RB hr
    exact famBo_mem_C i
  | @xadd v w _ _ ihv ihw => exact hCadd_B v ihv w ihw

/-- R285's span contains the code. -/
theorem mem_to_spanmem_B {v : Fin 96 → ZMod 2} (h : v ∈ C_B) : StarSelfDual.SpanMem RB v := by
  obtain ⟨c, -, hcv⟩ := Finset.mem_image.mp h
  rw [← hcv, combB2_eq_sum]
  exact span_sum_B _ _ (fun i _ => gB2_mem_span i)

/-- THE COAT: the image finset is exactly R285's `SpanMem RB` span — the code the
identity runs on is the code R285 proved formally self-dual against RA, not literally. -/
theorem r288_code_iff {v : Fin 96 → ZMod 2} : v ∈ C_B ↔ StarSelfDual.SpanMem RB v :=
  ⟨mem_to_spanmem_B, spanmem_to_mem_B⟩

/-! ## Section H — the dual of the mirror code -/

/-- Membership in the dual of the mirror code, generator form: the coat reduces the
2^45-element dual to 51 parity checks. -/
private lemma mem_perpOf_of_forall {n : ℕ} (C : Finset (Fin n → ZMod 2)) (v : Fin n → ZMod 2)
    (h : ∀ S ∈ C, SectorCoset.dot S v = 0) : v ∈ perpOf C :=
  mem_perpOf.mpr h

theorem r288_perpOf_iff {v : Fin 96 → ZMod 2} :
    v ∈ perpOf C_B ↔ ∀ r ∈ RB, SectorCoset.dot r v = 0 := by
  constructor
  · intro hv r hr
    obtain ⟨i, rfl⟩ := gBo_of_mem_RB hr
    exact (mem_perpOf.mp hv) (gBo i) (famBo_mem_C i)
  · intro hv
    exact mem_perpOf_of_forall C_B v (fun S hS =>
      StarSelfDual.dot_eq_zero_of_span RB v hv ((r288_code_iff).mp hS))

/-- The R285 witness row is a member of the B-dual: the raw constraint row that
separates the two codes lives in `perpOf C_B`, binding this module to R285. -/
theorem r288_wB_mem_perpB : word wB ∈ perpOf C_B :=
  (r288_perpOf_iff).mpr wB_orth_RB

/-! ## Section I — the geometry: the corners live in the mirror code -/

/-- THE CORNERS-ARE-CUBE-EVEN THEOREM: each corner word is a member of the mirror code
(the receipt's `T6_tori` note `cornersCubeEven`, now a theorem). -/
theorem corner_mem (v : Fin 6) : cW v ∈ C_B := by
  have h := famBo_mem_C (⟨cornerIdx.getD v.val 0, cornerIdx_lt v⟩ : Fin 51)
  have hg : gBo (⟨cornerIdx.getD v.val 0, cornerIdx_lt v⟩ : Fin 51) = cW v := by
    show word (famB.getD (cornerIdx.getD v.val 0) 0) = word (cornerM.getD v.val 0)
    rw [corner_eq v]
  rw [hg] at h
  exact h

/-- The support of a class function. -/
def supp6 (mu : Fin 6 → ZMod 2) : Finset (Fin 6) :=
  Finset.univ.filter (fun v => mu v = 1)

/-- A combination collapses to its support sum (the Fin 6 version of R286's law). -/
theorem sum_supp6 (mu : Fin 6 → ZMod 2) (F : Fin 6 → (Fin 96 → ZMod 2)) :
    ∑ v, mu v • F v = ∑ v ∈ supp6 mu, F v := by
  have hdef : supp6 mu =
      (Finset.univ : Finset (Fin 6)).filter (fun v => mu v = 1) := rfl
  rw [hdef, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  by_cases h : mu v = 1
  · simp [h, one_smul]
  · have hc0 : mu v = 0 := (SectorCoset.zmod2_cases (mu v)).resolve_right h
    simp [hc0]

/-- The lift as a support sum of corner words. -/
theorem that_eq_funsum (mu : Fin 6 → ZMod 2) :
    that mu = ∑ v, mu v • cW v := by
  funext j
  simp only [that, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem that_eq_sum (mu : Fin 6 → ZMod 2) :
    that mu = ∑ v ∈ supp6 mu, cW v := by
  rw [that_eq_funsum, sum_supp6]

/-- The code is closed under finite sums. -/
theorem code_sum (s : Finset (Fin 6)) (F : Fin 6 → (Fin 96 → ZMod 2))
    (h : ∀ v ∈ s, F v ∈ C_B) : ∑ v ∈ s, F v ∈ C_B := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact hC0_B
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hCadd_B _ (h a (Finset.mem_insert_self a s)) _
      (ih (fun x hx => h x (Finset.mem_insert_of_mem hx)))

/-- EVERY TWIST LIFT LANDS IN THE MIRROR CODE: the lifts are corner combinations, the
corners are generators, the code is closed. This is why the class pairing on `C_B`
carries the radical that collapses the 64 cosets to 8. -/
theorem r288_that_mem (mu : Fin 6 → ZMod 2) : that mu ∈ C_B := by
  rw [that_eq_sum]
  exact code_sum _ _ (fun v _ => corner_mem v)

/-! ## Section J — the honest class kernel: the lift lands in the dual exactly on W8 -/

/-- The tori are cube-even: members of the code. -/
theorem toriB_mem (k : Fin 3) : toriB k ∈ C_B :=
  Finset.mem_image.mpr
    ⟨fun i => b2 ((toriHistB.getD k.val 0) >>> i.val), Finset.mem_univ _, rfl⟩

/-- THE 64-FACT, kernel-decided: a class orthogonal to all three torus classes is one of
the 8 kernel classes. Together with the tori-class teeth this identifies the class image
exactly: `W8` is the orthogonal of the torus-class span. -/
private def maskOf6 (nu : Fin 6 → ZMod 2) : ℕ :=
  ∑ v : Fin 6, (nu v).val * 2 ^ v.val

private lemma maskOf6_lt (nu : Fin 6 → ZMod 2) : maskOf6 nu < 64 := by
  have hle : ∀ v : Fin 6, (nu v).val * 2 ^ v.val ≤ 2 ^ v.val := fun v => by
    have h2 : (nu v).val ≤ 1 := Nat.le_of_lt_succ (ZMod.val_lt (nu v))
    simpa using Nat.mul_le_mul_right (2 ^ v.val) h2
  calc maskOf6 nu ≤ ∑ v : Fin 6, 2 ^ v.val := Finset.sum_le_sum (fun v _ => hle v)
    _ < 64 := by decide

private lemma nuOf_maskOf6 (nu : Fin 6 → ZMod 2) : nuOf (maskOf6 nu) = nu := by
  funext v
  have hbit : (maskOf6 nu >>> v.val) % 2 = (nu v).val := by
    have h1 : ∀ a b c d e f : Fin 2,
        (((a.val * 1 + b.val * 2 + c.val * 4 + d.val * 8 + e.val * 16 + f.val * 32) >>> v.val) % 2) =
        match v with
        | ⟨0, _⟩ => a.val | ⟨1, _⟩ => b.val | ⟨2, _⟩ => c.val
        | ⟨3, _⟩ => d.val | ⟨4, _⟩ => e.val | ⟨5, _⟩ => f.val := by
      fin_cases v <;> decide
    have hsum : maskOf6 nu = (nu 0).val * 1 + (nu 1).val * 2 + (nu 2).val * 4 +
        (nu 3).val * 8 + (nu 4).val * 16 + (nu 5).val * 32 := by
      simp [maskOf6, Fin.sum_univ_six]
    rw [hsum]
    have hspec := h1 ⟨(nu 0).val, ZMod.val_lt _⟩ ⟨(nu 1).val, ZMod.val_lt _⟩
      ⟨(nu 2).val, ZMod.val_lt _⟩ ⟨(nu 3).val, ZMod.val_lt _⟩
      ⟨(nu 4).val, ZMod.val_lt _⟩ ⟨(nu 5).val, ZMod.val_lt _⟩
    fin_cases v <;> exact hspec
  simp only [nuOf, b2_eq_natCast, hbit, ZMod.natCast_zmod_val]

private theorem r288_zero_pair_nat_all :
    (List.finRange 64).all (fun m =>
      !((List.finRange 3).all (fun k =>
        decide ((((List.finRange 6).map (fun v =>
          ((torClassMasks.getD k.val 0 >>> v.val) % 2) * ((m.val >>> v.val) % 2))).sum % 2) = 0))) ||
      (List.finRange 8).any (fun j => decide (w8masks.getD j.val 0 = m.val))) = true := by
  decide

theorem r288_zero_pair_to_mem :
    ∀ nu : Fin 6 → ZMod 2, (∀ k : Fin 3, SectorCoset.dot (torClassB k) nu = 0) → nu ∈ W8 := by
  intro nu hnu
  let m : Fin 64 := ⟨maskOf6 nu, maskOf6_lt nu⟩
  have hm := List.all_eq_true.mp r288_zero_pair_nat_all m (List.mem_finRange m)
  have hall : (List.finRange 3).all (fun k =>
      decide ((((List.finRange 6).map (fun v =>
        ((torClassMasks.getD k.val 0 >>> v.val) % 2) * ((m.val >>> v.val) % 2))).sum % 2) = 0)) = true := by
    rw [List.all_eq_true]
    intro k _
    have hk := hnu k
    rw [← nuOf_maskOf6 nu] at hk
    simp only [SectorCoset.dot, torClassB, nuOf, b2_eq_natCast] at hk
    have hs := sum_fin_eq_list_sum (fun v : Fin 6 =>
      ((torClassMasks.getD k.val 0 >>> v.val) % 2) * ((m.val >>> v.val) % 2))
    have hs' : (∑ v : Fin 6, (((torClassMasks.getD k.val 0 >>> v.val) % 2 : ℕ) : ZMod 2) *
        (((m.val >>> v.val) % 2 : ℕ) : ZMod 2)) =
        (((List.finRange 6).map (fun v =>
          ((torClassMasks.getD k.val 0 >>> v.val) % 2) * ((m.val >>> v.val) % 2))).sum : ZMod 2) := by
      simpa [Nat.cast_mul] using hs
    rw [hs', ZMod.natCast_eq_zero_iff] at hk
    have h0 : ((List.finRange 6).map (fun v =>
        ((torClassMasks.getD k.val 0 >>> v.val) % 2) * ((m.val >>> v.val) % 2))).sum % 2 = 0 :=
      Nat.mod_eq_zero_of_dvd hk
    simpa using h0
  rw [hall] at hm
  simp only [Bool.not_true, Bool.false_or, List.any_eq_true, decide_eq_true_eq] at hm
  obtain ⟨j, _, hj⟩ := hm
  refine Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩
  rw [hj]
  exact nuOf_maskOf6 nu

/-- Every kernel lift is a member of the dual (the 408 teeth, gathered). -/
theorem r288_W8_lifts (k : Fin 8) :
    that (nuOf (w8masks.getD k.val 0)) ∈ perpOf C_B := by
  refine (r288_perpOf_iff).mpr (fun r hr => ?_)
  obtain ⟨i, rfl⟩ := gBo_of_mem_RB hr
  exact w8_lift_tooth k i

/-- THE HONEST KERNEL IFF — the B-side counterpart of R287's witness theorem, with the
collision made law: the twist lift lands in the dual of the mirror code EXACTLY on the
8-element kernel. Forward: the failed parity check against a torus IS the certificate
(the raw-row law). Backward: the 408 lift teeth. -/
theorem r288_kernel_iff (nu : Fin 6 → ZMod 2) :
    that nu ∈ perpOf C_B ↔ nu ∈ W8 := by
  constructor
  · intro hperp
    refine r288_zero_pair_to_mem nu (fun k => ?_)
    have hS := (mem_perpOf.mp hperp) (toriB k) (toriB_mem k)
    rw [hPair_core, toriB_class] at hS
    exact hS
  · intro hW
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hW
    exact r288_W8_lifts k

/-! ## Section K — the coset structure: 8 distinct dual cosets, 8-fold multiplicity -/

private lemma shiftOf_eq_of_add_mem_perpOf {n : ℕ} (C : Finset (Fin n → ZMod 2))
    (a b : Fin n → ZMod 2) (hk : a + b ∈ perpOf C) :
    shiftOf a (perpOf C) = shiftOf b (perpOf C) := by
  ext F
  simp only [mem_shiftOf]
  constructor
  · intro hF
    have h2 := perpOf_add C _ _ hF hk
    have heq : (F + a) + (a + b) = F + b := by
      funext j
      have hb : a j + a j = 0 := SectorCoset.zmod2_add_self _
      simp only [Pi.add_apply]
      calc F j + a j + (a j + b j)
          = (F j + b j) + (a j + a j) := by ring
        _ = (F j + b j) + 0 := by rw [hb]
        _ = F j + b j := by ring
    rw [heq] at h2
    exact h2
  · intro hF
    have h2 := perpOf_add C _ _ hF hk
    have heq : (F + b) + (a + b) = F + a := by
      funext j
      have hb : b j + b j = 0 := SectorCoset.zmod2_add_self _
      simp only [Pi.add_apply]
      calc F j + b j + (a j + b j)
          = (F j + a j) + (b j + b j) := by ring
        _ = (F j + a j) + 0 := by rw [hb]
        _ = F j + a j := by ring
    rw [heq] at h2
    exact h2

private lemma add_mem_perpOf_of_shiftOf_eq {n : ℕ} (C : Finset (Fin n → ZMod 2))
    (a b : Fin n → ZMod 2) (h : shiftOf a (perpOf C) = shiftOf b (perpOf C)) :
    a + b ∈ perpOf C := by
  have hself : a ∈ shiftOf a (perpOf C) := by
    rw [mem_shiftOf]
    have htt : a + a = 0 := by funext j; exact SectorCoset.zmod2_add_self _
    rw [htt]
    exact mem_perpOf.mpr (fun S _ => by simp [SectorCoset.dot])
  rw [h] at hself
  exact (mem_shiftOf _ _ _).mp hself

private lemma shiftOf_inter_empty_of_add_not_mem_perpOf {n : ℕ} (C : Finset (Fin n → ZMod 2))
    (a b : Fin n → ZMod 2) (h : a + b ∉ perpOf C) :
    shiftOf a (perpOf C) ∩ shiftOf b (perpOf C) = ∅ := by
  by_contra hne
  rcases Finset.eq_empty_or_nonempty (shiftOf a (perpOf C) ∩ shiftOf b (perpOf C)) with hE | hNE
  · exact hne hE
  · obtain ⟨F, hF⟩ := hNE
    have hFm := Finset.mem_inter.mp hF
    have hF1 := (mem_shiftOf _ _ _).mp hFm.1
    have hF2 := (mem_shiftOf _ _ _).mp hFm.2
    have hboth := perpOf_add C _ _ hF1 hF2
    have heq : (F + a) + (F + b) = a + b := by
      funext j
      have hff : F j + F j = 0 := SectorCoset.zmod2_add_self (F j)
      simp only [Pi.add_apply]
      calc F j + a j + (F j + b j)
          = (F j + F j) + (a j + b j) := by ring
        _ = 0 + (a j + b j) := by rw [hff]
        _ = a j + b j := by ring
    rw [heq] at hboth
    exact h hboth

/-- COSets COLLIDE on the kernel: classes differing by a kernel element shift the dual
to the same coset. -/
theorem r288_cosets_eq (mu nu : Fin 6 → ZMod 2) (h : mu + nu ∈ W8) :
    shiftOf (that mu) (perpOf C_B) = shiftOf (that nu) (perpOf C_B) := by
  have hk : that mu + that nu ∈ perpOf C_B := by
    have hker := (r288_kernel_iff (mu + nu)).mpr h
    rwa [that_add] at hker
  exact shiftOf_eq_of_add_mem_perpOf C_B (that mu) (that nu) hk

/-- COSets separate off the kernel: equal cosets force the class difference into the
kernel — the honest converse. -/
theorem r288_cosets_ne (mu nu : Fin 6 → ZMod 2)
    (h : shiftOf (that mu) (perpOf C_B) = shiftOf (that nu) (perpOf C_B)) :
    mu + nu ∈ W8 := by
  have hmem := add_mem_perpOf_of_shiftOf_eq C_B (that mu) (that nu) h
  rw [← that_add] at hmem
  exact (r288_kernel_iff _).mp hmem

/-- THE HONEST B-SIDE COSET LAW: two classes give the same shifted dual coset IFF their
difference lies in the kernel `W8`. The class-to-coset map factors through the
8-element quotient F_2^6 / W8: eight distinct dual cosets, each carried by eight of the
64 classes in the sector sum. R287's A-side distinctness is the same law with a trivial
kernel — one law, both books. -/
theorem r288_coset_structure (mu nu : Fin 6 → ZMod 2) :
    shiftOf (that mu) (perpOf C_B) = shiftOf (that nu) (perpOf C_B) ↔ mu + nu ∈ W8 :=
  ⟨r288_cosets_ne mu nu, r288_cosets_eq mu nu⟩

/-- COSets off the kernel are disjoint: the honest partial mirror of R287's full
distinctness — full on the A-side (trivial kernel), kernel-relative here. -/
theorem r288_cosets_disjoint (mu nu : Fin 6 → ZMod 2) (h : mu + nu ∉ W8) :
    shiftOf (that mu) (perpOf C_B) ∩ shiftOf (that nu) (perpOf C_B) = ∅ := by
  refine shiftOf_inter_empty_of_add_not_mem_perpOf C_B (that mu) (that nu) (fun hmem => ?_)
  rw [← that_add] at hmem
  exact h ((r288_kernel_iff _).mp hmem)

#print axioms r288_t6_concrete_B
#print axioms r288_kernel_iff
#print axioms r288_coset_structure
#print axioms r288_code_iff
#print axioms r288_that_mem
#print axioms r288_wB_mem_perpB
#print axioms r288_cosets_disjoint

end CubeEven
