/-
R295 — THE SQUAREFREE INSTANTIATION (the Phase 2 squarefree-annihilator instantiation)
====================================================================================================

YangMills/DualBook/SquarefreeBooks.lean — namespace SquarefreeBooks — baseline cd87a91
(R294, 110/110 green, notary 24/24 clean) — +1 import to FullComposite expecting 111/111.

THE STONE (one idea). R294 built the spectral machinery hypothesis-form and its preflight
found the fact that changes Phase 2: at integer x0 the Ly = 3 charpoly annihilators have
REPEATED ROOTS (gcd(p, p') degree 6 at x0 = 1, degree 2 at x0 = 2, 3), so the distinct-root
hypothesis is witnessed by the SQUAREFREE PART q = p / gcd(p, p') — integral, q(S) = 0 exact,
distinct roots, closed form fitting the exact DP books to 1e-10..1e-13. R295 instantiates
the machinery on that data, in its most irreducible form:

  (A) THE DATA (machine-spliced from the vaulted r294_state.json, W0 byte-equality gated,
      hand transcription banned): the x0 = 1 book — all four legs byte-identical
      (pp/p10/p01/p11, preflight P3) — and the EIGHT degree-6 squarefree legs at
      x0 ∈ {2, 3}: per leg the six q-coefficients and the sixteen exact DP book values.
  (B) THE x0 = 1 SPECTRAL COLLAPSE, unconditional. qX1 = Y(Y - 8); the root equation at
      λ = 8 is a kernel decide; the geometric witness 8 * 8 ^ k is annihilated
      (`geom_annihilated`); and R294's uniqueness law (`annihilated_ext`) pins EVERY
      qX1-annihilated sequence that agrees with the data's first two values to the pure
      exponential `8 * 8 ^ k` (`r295_x1_collapse` — over ℤ, and over ℂ). THE DATA TOOTH
      then decides all sixteen DP book values against the law (`r295_x1_data`): the
      doubled-root degeneracy collapses the whole leg to ONE geometric voice. This is the
      only leg family where every hypothesis of the spectral machinery is machine-checkable,
      and here they are all discharged.
  (C) THE EIGHT SQUAREFREE LEGS. Per leg, the q-recurrence tooth: the DP books satisfy the
      squarefree recurrence on the whole certified window (kernel decide, milliseconds —
      the preflight's recQOk claim, now a Lean theorem), and the hypothesis-form closed-form
      instance: any ℂ-sequence annihilated by q with a distinct-root splitting has the
      spectral form (`r294_closed_form` applied at the data's own annihilator). The
      irrational roots ride the preflight's numeric certification as NAMED HYPOTHESES —
      never computed in Lean (the R283/R292/R294 house law).
  (D) THE SEQUENCE-LEVEL CONTRACTION INSTANCE: the dominance foundation at the sequence
      level, hypothesis-form (the `r294_contraction` application, mirroring
      `r294_book_contraction`'s Monty-green body).

HONEST BORDERS (named debts, receipted in SquarefreeBooks_R295_receipt.txt).
1. The count identification (the torus configuration-count seam) was INVESTIGATED this
   window and HELD, honestly: no precise theorem statement exists anywhere in the record
   (R286 certified the six coordinate tori as generators; R287 landed the coset
   injectivity capstone; the counting half awaits its precise statement) — authoring it
   now would be a vague theorem (the R285 REFUTE-BEFORE-AUTHOR law). The debt stays
   named and sharpened: the identification binds ENUMERATIONS to the COSET BOOK.
2. The 2^45-scale count equality and uniformity-in-L remain the standing Phase 2 targets;
   the Jordan-block accounting at the doubled roots is the uniformity statement's named
   complication, unchanged from R294.

HOUSE RULES. 0 errors, 0 warnings, 0 sorry, standard axioms
[propext, Classical.choice, Quot.sound] only. Kernel decides confined to the data teeth
(each a handful of integer identities on ≤ 155-bit numbers, milliseconds — no heavy
decide anywhere). Pure applications of the R294 laws throughout. Import: the R294 module
(which carries TransferLadder, which carries Mathlib); nothing else.
-/

import YangMills.DualBook.CompanionSpectrum

set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

namespace SquarefreeBooks

open CompanionSpectrum

/-! ## Section A — the certified data (machine-spliced, W0-gated) -/

/-- The x0 = 1 squarefree annihilator: `Y ^ 2 - 8 * Y = Y * (Y - 8)` (the all-ones
spectrum {8, 0 × 7}, degree-6 gcd with the charpoly, R294's discovery), as the
coefficient vector `c 0 = 0, c 1 = -8` — the leading 1 at degree 2 is implicit in
`Annihilated`. -/
def qX1 : ℕ → ℤ := fun i => if i = 1 then -8 else 0

/-- The x0 = 1 DP book, SHARED by all four legs (pp/p10/p01/p11 byte-identical,
machine-certified in the preflight P3): sixteen exact values, `k = 0..15`. -/
def x1Book : List ℤ := [8, 64, 512, 4096, 32768, 262144, 2097152, 16777216, 134217728, 1073741824, 8589934592, 68719476736, 549755813888, 4398046511104, 35184372088832, 281474976710656]

/-- The pp@x2 squarefree annihilator q = p / gcd(p, p') — pp (ty=0 wall, X-closed both),
    x0 = 2: degree 6, monic, integral, gcd(q, q') = 1 (preflight P5). The six
    coefficients `c 0..c 5`; the leading 1 at degree 6 is implicit. -/
def qPPx2 : List ℤ := [-5038848, -933120, 686880, 1008, -3615, -50]

/-- The pp@x2 DP book: sixteen exact values, `k = 0..15`. -/
def booksPPx2 : List ℤ := [26, 11170, 619298, 67287682, 5580839906, 514054835650, 45394822609442, 4076839474991362, 363658630924048994, 32527400927329590850, 2906213543064392238242, 259775313168016402568578, 23216183074096758950410466, 2074984906122966915938449090, 185449858033793123298502768418, 16574602704287057044963856990722]

/-- The pp@x3 squarefree annihilator q = p / gcd(p, p') — pp (ty=0 wall, X-closed both),
    x0 = 3: degree 6, monic, integral, gcd(q, q') = 1 (preflight P5). The six
    coefficients `c 0..c 5`; the leading 1 at degree 6 is implicit. -/
def qPPx3 : List ℤ := [-880602513408, -7644119040, 2707292160, 5326848, -154880, -200]

/-- The pp@x3 DP book: sixteen exact values, `k = 0..15`. -/
def booksPPx3 : List ℤ := [56, 453440, 64045568, 66575470592, 20724023853056, 12894730983833600, 5264170997705080832, 2760226032070984466432, 1243131060796458977460224, 613395820589875958330163200, 286377167910781284115401408512, 138235064855988521614104653201408, 65393858600933279348467494557843456, 31314422528683676387569523888519905280, 14885205060611287498535309108606840864768, 7107162180205585295408394915945849250906112]

/-- The p10@x2 squarefree annihilator q = p / gcd(p, p') — p10 (ty=0 wall, X-open),
    x0 = 2: degree 6, monic, integral, gcd(q, q') = 1 (preflight P5). The six
    coefficients `c 0..c 5`; the leading 1 at degree 6 is implicit. -/
def qP10x2 : List ℤ := [-5038848, -933120, 686880, 1008, -3615, -50]

/-- The p10@x2 DP book: sixteen exact values, `k = 0..15`. -/
def booksP10x2 : List ℤ := [208, 5408, 815536, 60407360, 5825433808, 505301678432, 45709055544304, 4065541943073920, 364065091558162192, 32512772569550342048, 2906740092687054424624, 259756358583389230750400, 23216865418874618532662608, 2074960342052805232430118368, 185450742334553633806915774576, 16574570869556913273108540995840]

/-- The p10@x3 squarefree annihilator q = p / gcd(p, p') — p10 (ty=0 wall, X-open),
    x0 = 3: degree 6, monic, integral, gcd(q, q') = 1 (preflight P5). The six
    coefficients `c 0..c 5`; the leading 1 at degree 6 is implicit. -/
def qP10x3 : List ℤ := [-880602513408, -7644119040, 2707292160, 5326848, -154880, -200]

/-- The p10@x3 DP book: sixteen exact values, `k = 0..15`. -/
def booksP10x3 : List ℤ := [1512, 84672, 164519424, 38393671680, 28738876833792, 10600143338078208, 5923165225516793856, 2570684898825165864960, 1297685283628571707834368, 597688741025860760320868352, 290900194728891746048494534656, 136932515718661044621346760294400, 65768981609637700552073499799191552, 31206388605610570364572537477442568192, 14916318627607526341605316893313779892224, 7098201500279777093898797452507332760043520]

/-- The p01@x2 squarefree annihilator q = p / gcd(p, p') — p01 (ty=1 wall, X-open),
    x0 = 2: degree 6, monic, integral, gcd(q, q') = 1 (preflight P5). The six
    coefficients `c 0..c 5`; the leading 1 at degree 6 is implicit. -/
def qP01x2 : List ℤ := [-20155392, -4665600, 1561680, 2016, -6360, -40]

/-- The p01@x2 DP book: sixteen exact values, `k = 0..15`. -/
def booksP01x2 : List ℤ := [28, 14680, 815536, 117700192, 9856393408, 1118551254400, 105986877762304, 11153881409439232, 1103149846623112192, 113152549243010406400, 11359548554263518490624, 1154906448961693999587328, 116546279928007481757319168, 11812818956305986915388456960, 1194228986358379651987072024576, 120915416156612465542726100058112]

/-- The p01@x3 squarefree annihilator q = p / gcd(p, p') — p01 (ty=1 wall, X-open),
    x0 = 3: degree 6, monic, integral, gcd(q, q') = 1 (preflight P5). The six
    coefficients `c 0..c 5`; the leading 1 at degree 6 is implicit. -/
def qP01x3 : List ℤ := [-7925422620672, -114661785600, 6423183360, 15980544, -587520, -120]

/-- The p01@x3 DP book: sixteen exact values, `k = 0..15`. -/
def booksP01x3 : List ℤ := [72, 1200960, 164519424, 691134861312, 160825361006592, 415083159886233600, 132334920645639929856, 252768868081732128079872, 100495961907882653141434368, 155809259595540103389039820800, 72899971998374863279626865606656, 97077955376660131273755881958801408, 51374157214768490931750924831877496832, 61047892901523632308552423328196769873920, 35508145411480467986395498681997953779892224, 38692892694639141717097491284923029245229268992]

/-- The p11@x2 squarefree annihilator q = p / gcd(p, p') — p11 (ty=1 wall, X-closed both),
    x0 = 2: degree 6, monic, integral, gcd(q, q') = 1 (preflight P5). The six
    coefficients `c 0..c 5`; the leading 1 at degree 6 is implicit. -/
def qP11x2 : List ℤ := [-20155392, -4665600, 1561680, 2016, -6360, -40]

/-- The p11@x2 DP book: sixteen exact values, `k = 0..15`. -/
def booksP11x2 : List ℤ := [224, 6272, 1261952, 92072960, 11365881344, 1028925421568, 111321415374848, 10836134357073920, 1122080403579232256, 112024638851009380352, 11426752484218620182528, 1150902233655576893849600, 116784863744489488744054784, 11798603369686690286093729792, 1195075996605229509065435512832, 120864948566752469367258758512640]

/-- The p11@x3 squarefree annihilator q = p / gcd(p, p') — p11 (ty=1 wall, X-closed both),
    x0 = 3: degree 6, monic, integral, gcd(q, q') = 1 (preflight P5). The six
    coefficients `c 0..c 5`; the leading 1 at degree 6 is implicit. -/
def qP11x3 : List ℤ := [-7925422620672, -114661785600, 6423183360, 15980544, -587520, -120]

/-- The p11@x3 DP book: sixteen exact values, `k = 0..15`. -/
def booksP11x3 : List ℤ := [1944, 139968, 899154432, 168095969280, 534586138066944, 147864965858721792, 323393600923524661248, 116162376276464589864960, 198169386551147558942539776, 85972905071723785930143694848, 122832863515808382883022480867328, 61376010746124223479593026820505600, 76900995580322942407446239572125548544, 42796240681511554190878790574041399820288, 48558050142811559445307167041585383559135232, 29362229834963916848779690125032983909179064320]

/-! ## Section B — the x0 = 1 spectral collapse (unconditional) -/

/-- The root equation at λ = 8: `8 ^ 2 - 8 * 8 = 0` (kernel decide, milliseconds). -/
theorem x1_root_eight :
    (8 : ℤ) ^ 2 + ∑ i ∈ Finset.range 2, qX1 i * (8 : ℤ) ^ i = 0 := by
  decide

/-- The zero root of qX1: `Y * (Y - 8)` vanishes at 0 as well (kernel decide) —
both roots of the x0 = 1 squarefree annihilator are certified in-module. -/
theorem x1_root_zero :
    (0 : ℤ) ^ 2 + ∑ i ∈ Finset.range 2, qX1 i * (0 : ℤ) ^ i = 0 := by
  decide

/-- The root equation at λ = 8 over ℂ (the sharp closed form's witness). -/
theorem x1_root_eight_complex :
    (8 : ℂ) ^ 2 + ∑ i ∈ Finset.range 2, ((qX1 i : ℤ) : ℂ) * (8 : ℂ) ^ i = 0 := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num [qX1]

/-- THE COLLAPSE, over ℤ: any integer sequence annihilated by qX1 that agrees with the
data's first two values equals the pure exponential `8 * 8 ^ k` at EVERY k — the
geometric atom plus R294's uniqueness law, nothing else. -/
theorem r295_x1_collapse (f : ℕ → ℤ) (hf : Annihilated qX1 2 f)
    (h0 : f 0 = 8) (h1 : f 1 = 64) : ∀ k, f k = 8 * (8 : ℤ) ^ k := by
  have hg : Annihilated qX1 2 (fun k => (8 : ℤ) * (8 : ℤ) ^ k) :=
    geom_annihilated qX1 2 8 8 x1_root_eight
  refine annihilated_ext qX1 2 f _ hf hg (fun j hj => ?_)
  obtain hj' : j = 0 ∨ j = 1 := by omega
  rcases hj' with rfl | rfl
  · rw [h0]; norm_num
  · rw [h1]; norm_num

/-- THE COLLAPSE, over ℂ: the same law transports to the complex books — the x0 = 1
leg's spectral closed form, UNCONDITIONAL (the only leg family where this is so). -/
theorem r295_x1_collapse_complex (f : ℕ → ℂ)
    (hf : Annihilated (fun i => ((qX1 i : ℤ) : ℂ)) 2 f)
    (h0 : f 0 = 8) (h1 : f 1 = 64) : ∀ k, f k = 8 * (8 : ℂ) ^ k := by
  have hg : Annihilated (fun i => ((qX1 i : ℤ) : ℂ)) 2 (fun k => (8 : ℂ) * (8 : ℂ) ^ k) :=
    geom_annihilated _ 2 8 8 x1_root_eight_complex
  refine annihilated_ext _ 2 f _ hf hg (fun j hj => ?_)
  obtain hj' : j = 0 ∨ j = 1 := by omega
  rcases hj' with rfl | rfl
  · rw [h0]; norm_num
  · rw [h1]; norm_num

/-- THE DATA TOOTH: all sixteen DP book values of the shared x0 = 1 leg equal the pure
exponential `8 * 8 ^ k` (kernel decide: sixteen integer identities, milliseconds) — the
data IS the collapse. -/
theorem r295_x1_data :
    (List.range 16).all (fun k => decide (x1Book.getD k 0 = 8 * (8 : ℤ) ^ k)) = true := by
  decide

/-! ## Section C — the eight squarefree legs (the recurrence teeth + the instances) -/

/-- THE pp@x2 RECURRENCE TOOTH: the DP book satisfies the squarefree
    q-recurrence on the whole certified window — ten integer identities on exact
    data, kernel decide, milliseconds (the preflight's recQOk claim, now a theorem). -/
theorem r295_PPx2_recQ :
    (List.range 10).all (fun k =>
      decide (booksPPx2.getD (k + 6) 0
        + (qPPx2.getD 0 0) * (booksPPx2.getD (k + 0) 0)
        + (qPPx2.getD 1 0) * (booksPPx2.getD (k + 1) 0)
        + (qPPx2.getD 2 0) * (booksPPx2.getD (k + 2) 0)
        + (qPPx2.getD 3 0) * (booksPPx2.getD (k + 3) 0)
        + (qPPx2.getD 4 0) * (booksPPx2.getD (k + 4) 0)
        + (qPPx2.getD 5 0) * (booksPPx2.getD (k + 5) 0)
        = 0)) = true := by
  decide

/-- THE pp@x3 RECURRENCE TOOTH: the DP book satisfies the squarefree
    q-recurrence on the whole certified window — ten integer identities on exact
    data, kernel decide, milliseconds (the preflight's recQOk claim, now a theorem). -/
theorem r295_PPx3_recQ :
    (List.range 10).all (fun k =>
      decide (booksPPx3.getD (k + 6) 0
        + (qPPx3.getD 0 0) * (booksPPx3.getD (k + 0) 0)
        + (qPPx3.getD 1 0) * (booksPPx3.getD (k + 1) 0)
        + (qPPx3.getD 2 0) * (booksPPx3.getD (k + 2) 0)
        + (qPPx3.getD 3 0) * (booksPPx3.getD (k + 3) 0)
        + (qPPx3.getD 4 0) * (booksPPx3.getD (k + 4) 0)
        + (qPPx3.getD 5 0) * (booksPPx3.getD (k + 5) 0)
        = 0)) = true := by
  decide

/-- THE p10@x2 RECURRENCE TOOTH: the DP book satisfies the squarefree
    q-recurrence on the whole certified window — ten integer identities on exact
    data, kernel decide, milliseconds (the preflight's recQOk claim, now a theorem). -/
theorem r295_P10x2_recQ :
    (List.range 10).all (fun k =>
      decide (booksP10x2.getD (k + 6) 0
        + (qP10x2.getD 0 0) * (booksP10x2.getD (k + 0) 0)
        + (qP10x2.getD 1 0) * (booksP10x2.getD (k + 1) 0)
        + (qP10x2.getD 2 0) * (booksP10x2.getD (k + 2) 0)
        + (qP10x2.getD 3 0) * (booksP10x2.getD (k + 3) 0)
        + (qP10x2.getD 4 0) * (booksP10x2.getD (k + 4) 0)
        + (qP10x2.getD 5 0) * (booksP10x2.getD (k + 5) 0)
        = 0)) = true := by
  decide

/-- THE p10@x3 RECURRENCE TOOTH: the DP book satisfies the squarefree
    q-recurrence on the whole certified window — ten integer identities on exact
    data, kernel decide, milliseconds (the preflight's recQOk claim, now a theorem). -/
theorem r295_P10x3_recQ :
    (List.range 10).all (fun k =>
      decide (booksP10x3.getD (k + 6) 0
        + (qP10x3.getD 0 0) * (booksP10x3.getD (k + 0) 0)
        + (qP10x3.getD 1 0) * (booksP10x3.getD (k + 1) 0)
        + (qP10x3.getD 2 0) * (booksP10x3.getD (k + 2) 0)
        + (qP10x3.getD 3 0) * (booksP10x3.getD (k + 3) 0)
        + (qP10x3.getD 4 0) * (booksP10x3.getD (k + 4) 0)
        + (qP10x3.getD 5 0) * (booksP10x3.getD (k + 5) 0)
        = 0)) = true := by
  decide

/-- THE p01@x2 RECURRENCE TOOTH: the DP book satisfies the squarefree
    q-recurrence on the whole certified window — ten integer identities on exact
    data, kernel decide, milliseconds (the preflight's recQOk claim, now a theorem). -/
theorem r295_P01x2_recQ :
    (List.range 10).all (fun k =>
      decide (booksP01x2.getD (k + 6) 0
        + (qP01x2.getD 0 0) * (booksP01x2.getD (k + 0) 0)
        + (qP01x2.getD 1 0) * (booksP01x2.getD (k + 1) 0)
        + (qP01x2.getD 2 0) * (booksP01x2.getD (k + 2) 0)
        + (qP01x2.getD 3 0) * (booksP01x2.getD (k + 3) 0)
        + (qP01x2.getD 4 0) * (booksP01x2.getD (k + 4) 0)
        + (qP01x2.getD 5 0) * (booksP01x2.getD (k + 5) 0)
        = 0)) = true := by
  decide

/-- THE p01@x3 RECURRENCE TOOTH: the DP book satisfies the squarefree
    q-recurrence on the whole certified window — ten integer identities on exact
    data, kernel decide, milliseconds (the preflight's recQOk claim, now a theorem). -/
theorem r295_P01x3_recQ :
    (List.range 10).all (fun k =>
      decide (booksP01x3.getD (k + 6) 0
        + (qP01x3.getD 0 0) * (booksP01x3.getD (k + 0) 0)
        + (qP01x3.getD 1 0) * (booksP01x3.getD (k + 1) 0)
        + (qP01x3.getD 2 0) * (booksP01x3.getD (k + 2) 0)
        + (qP01x3.getD 3 0) * (booksP01x3.getD (k + 3) 0)
        + (qP01x3.getD 4 0) * (booksP01x3.getD (k + 4) 0)
        + (qP01x3.getD 5 0) * (booksP01x3.getD (k + 5) 0)
        = 0)) = true := by
  decide

/-- THE p11@x2 RECURRENCE TOOTH: the DP book satisfies the squarefree
    q-recurrence on the whole certified window — ten integer identities on exact
    data, kernel decide, milliseconds (the preflight's recQOk claim, now a theorem). -/
theorem r295_P11x2_recQ :
    (List.range 10).all (fun k =>
      decide (booksP11x2.getD (k + 6) 0
        + (qP11x2.getD 0 0) * (booksP11x2.getD (k + 0) 0)
        + (qP11x2.getD 1 0) * (booksP11x2.getD (k + 1) 0)
        + (qP11x2.getD 2 0) * (booksP11x2.getD (k + 2) 0)
        + (qP11x2.getD 3 0) * (booksP11x2.getD (k + 3) 0)
        + (qP11x2.getD 4 0) * (booksP11x2.getD (k + 4) 0)
        + (qP11x2.getD 5 0) * (booksP11x2.getD (k + 5) 0)
        = 0)) = true := by
  decide

/-- THE p11@x3 RECURRENCE TOOTH: the DP book satisfies the squarefree
    q-recurrence on the whole certified window — ten integer identities on exact
    data, kernel decide, milliseconds (the preflight's recQOk claim, now a theorem). -/
theorem r295_P11x3_recQ :
    (List.range 10).all (fun k =>
      decide (booksP11x3.getD (k + 6) 0
        + (qP11x3.getD 0 0) * (booksP11x3.getD (k + 0) 0)
        + (qP11x3.getD 1 0) * (booksP11x3.getD (k + 1) 0)
        + (qP11x3.getD 2 0) * (booksP11x3.getD (k + 2) 0)
        + (qP11x3.getD 3 0) * (booksP11x3.getD (k + 3) 0)
        + (qP11x3.getD 4 0) * (booksP11x3.getD (k + 4) 0)
        + (qP11x3.getD 5 0) * (booksP11x3.getD (k + 5) 0)
        = 0)) = true := by
  decide

/-- The pp@x2 closed-form instance: any ℂ-sequence annihilated by the
    squarefree q with a distinct-root splitting has the spectral form — the R294 closed
    form applied at the data's own annihilator (roots and distinctness as named
    hypotheses, certified numerically in the preflight; never computed in Lean). -/
theorem r295_PPx2_closed (f : ℕ → ℂ)
    (hf : Annihilated (fun i => ((qPPx2.getD i 0 : ℤ) : ℂ)) 6 f) (v : Fin 6 → ℂ)
    (hroots : ∀ i : Fin 6, v i ^ 6
      + ∑ j ∈ Finset.range 6, ((qPPx2.getD j 0 : ℤ) : ℂ) * v i ^ j = 0)
    (hdist : ∀ i j : Fin 6, i ≠ j → v i ≠ v j) :
    ∃ a : Fin 6 → ℂ, ∀ k, f k = ∑ i, a i * v i ^ k :=
  r294_closed_form _ v hroots hdist f hf

/-- The pp@x3 closed-form instance: any ℂ-sequence annihilated by the
    squarefree q with a distinct-root splitting has the spectral form — the R294 closed
    form applied at the data's own annihilator (roots and distinctness as named
    hypotheses, certified numerically in the preflight; never computed in Lean). -/
theorem r295_PPx3_closed (f : ℕ → ℂ)
    (hf : Annihilated (fun i => ((qPPx3.getD i 0 : ℤ) : ℂ)) 6 f) (v : Fin 6 → ℂ)
    (hroots : ∀ i : Fin 6, v i ^ 6
      + ∑ j ∈ Finset.range 6, ((qPPx3.getD j 0 : ℤ) : ℂ) * v i ^ j = 0)
    (hdist : ∀ i j : Fin 6, i ≠ j → v i ≠ v j) :
    ∃ a : Fin 6 → ℂ, ∀ k, f k = ∑ i, a i * v i ^ k :=
  r294_closed_form _ v hroots hdist f hf

/-- The p10@x2 closed-form instance: any ℂ-sequence annihilated by the
    squarefree q with a distinct-root splitting has the spectral form — the R294 closed
    form applied at the data's own annihilator (roots and distinctness as named
    hypotheses, certified numerically in the preflight; never computed in Lean). -/
theorem r295_P10x2_closed (f : ℕ → ℂ)
    (hf : Annihilated (fun i => ((qP10x2.getD i 0 : ℤ) : ℂ)) 6 f) (v : Fin 6 → ℂ)
    (hroots : ∀ i : Fin 6, v i ^ 6
      + ∑ j ∈ Finset.range 6, ((qP10x2.getD j 0 : ℤ) : ℂ) * v i ^ j = 0)
    (hdist : ∀ i j : Fin 6, i ≠ j → v i ≠ v j) :
    ∃ a : Fin 6 → ℂ, ∀ k, f k = ∑ i, a i * v i ^ k :=
  r294_closed_form _ v hroots hdist f hf

/-- The p10@x3 closed-form instance: any ℂ-sequence annihilated by the
    squarefree q with a distinct-root splitting has the spectral form — the R294 closed
    form applied at the data's own annihilator (roots and distinctness as named
    hypotheses, certified numerically in the preflight; never computed in Lean). -/
theorem r295_P10x3_closed (f : ℕ → ℂ)
    (hf : Annihilated (fun i => ((qP10x3.getD i 0 : ℤ) : ℂ)) 6 f) (v : Fin 6 → ℂ)
    (hroots : ∀ i : Fin 6, v i ^ 6
      + ∑ j ∈ Finset.range 6, ((qP10x3.getD j 0 : ℤ) : ℂ) * v i ^ j = 0)
    (hdist : ∀ i j : Fin 6, i ≠ j → v i ≠ v j) :
    ∃ a : Fin 6 → ℂ, ∀ k, f k = ∑ i, a i * v i ^ k :=
  r294_closed_form _ v hroots hdist f hf

/-- The p01@x2 closed-form instance: any ℂ-sequence annihilated by the
    squarefree q with a distinct-root splitting has the spectral form — the R294 closed
    form applied at the data's own annihilator (roots and distinctness as named
    hypotheses, certified numerically in the preflight; never computed in Lean). -/
theorem r295_P01x2_closed (f : ℕ → ℂ)
    (hf : Annihilated (fun i => ((qP01x2.getD i 0 : ℤ) : ℂ)) 6 f) (v : Fin 6 → ℂ)
    (hroots : ∀ i : Fin 6, v i ^ 6
      + ∑ j ∈ Finset.range 6, ((qP01x2.getD j 0 : ℤ) : ℂ) * v i ^ j = 0)
    (hdist : ∀ i j : Fin 6, i ≠ j → v i ≠ v j) :
    ∃ a : Fin 6 → ℂ, ∀ k, f k = ∑ i, a i * v i ^ k :=
  r294_closed_form _ v hroots hdist f hf

/-- The p01@x3 closed-form instance: any ℂ-sequence annihilated by the
    squarefree q with a distinct-root splitting has the spectral form — the R294 closed
    form applied at the data's own annihilator (roots and distinctness as named
    hypotheses, certified numerically in the preflight; never computed in Lean). -/
theorem r295_P01x3_closed (f : ℕ → ℂ)
    (hf : Annihilated (fun i => ((qP01x3.getD i 0 : ℤ) : ℂ)) 6 f) (v : Fin 6 → ℂ)
    (hroots : ∀ i : Fin 6, v i ^ 6
      + ∑ j ∈ Finset.range 6, ((qP01x3.getD j 0 : ℤ) : ℂ) * v i ^ j = 0)
    (hdist : ∀ i j : Fin 6, i ≠ j → v i ≠ v j) :
    ∃ a : Fin 6 → ℂ, ∀ k, f k = ∑ i, a i * v i ^ k :=
  r294_closed_form _ v hroots hdist f hf

/-- The p11@x2 closed-form instance: any ℂ-sequence annihilated by the
    squarefree q with a distinct-root splitting has the spectral form — the R294 closed
    form applied at the data's own annihilator (roots and distinctness as named
    hypotheses, certified numerically in the preflight; never computed in Lean). -/
theorem r295_P11x2_closed (f : ℕ → ℂ)
    (hf : Annihilated (fun i => ((qP11x2.getD i 0 : ℤ) : ℂ)) 6 f) (v : Fin 6 → ℂ)
    (hroots : ∀ i : Fin 6, v i ^ 6
      + ∑ j ∈ Finset.range 6, ((qP11x2.getD j 0 : ℤ) : ℂ) * v i ^ j = 0)
    (hdist : ∀ i j : Fin 6, i ≠ j → v i ≠ v j) :
    ∃ a : Fin 6 → ℂ, ∀ k, f k = ∑ i, a i * v i ^ k :=
  r294_closed_form _ v hroots hdist f hf

/-- The p11@x3 closed-form instance: any ℂ-sequence annihilated by the
    squarefree q with a distinct-root splitting has the spectral form — the R294 closed
    form applied at the data's own annihilator (roots and distinctness as named
    hypotheses, certified numerically in the preflight; never computed in Lean). -/
theorem r295_P11x3_closed (f : ℕ → ℂ)
    (hf : Annihilated (fun i => ((qP11x3.getD i 0 : ℤ) : ℂ)) 6 f) (v : Fin 6 → ℂ)
    (hroots : ∀ i : Fin 6, v i ^ 6
      + ∑ j ∈ Finset.range 6, ((qP11x3.getD j 0 : ℤ) : ℂ) * v i ^ j = 0)
    (hdist : ∀ i j : Fin 6, i ≠ j → v i ≠ v j) :
    ∃ a : Fin 6 → ℂ, ∀ k, f k = ∑ i, a i * v i ^ k :=
  r294_closed_form _ v hroots hdist f hf

/-! ## Section D — the sequence-level contraction instance -/

/-- THE DOMINANCE FOUNDATION AT THE SEQUENCE LEVEL: an annihilated ℂ-sequence whose
    closed-form roots are bounded by `ρ` grows at most as `A * ρ ^ k` (hypothesis-form,
    the `r294_contraction` application mirroring `r294_book_contraction`'s
    Monty-green body) — the object the per-scale Phase 2 machinery consumes. -/
theorem r295_seq_contraction {d : ℕ} (c : ℕ → ℂ) (f : ℕ → ℂ)
    (hf : Annihilated c d f) (v : Fin d → ℂ)
    (hroots : ∀ i : Fin d, v i ^ d + ∑ j ∈ Finset.range d, c j * v i ^ j = 0)
    (hdist : ∀ i j : Fin d, i ≠ j → v i ≠ v j) (ρ : ℝ)
    (hρ : ∀ i : Fin d, ‖v i‖ ≤ ρ) :
    ∃ A : ℝ, ∀ k, ‖f k‖ ≤ A * ρ ^ k := by
  obtain ⟨a, ha⟩ := r294_closed_form c v hroots hdist f hf
  refine ⟨∑ i : Fin d, ‖a i‖, fun k => ?_⟩
  rw [ha k]
  exact r294_contraction a v (Finset.univ) ρ (fun i _ => hρ i) k


/-!
### The notary (axiom audit) — 23 public theorems, every one audited in-module.
Expected: [propext, Classical.choice, Quot.sound] only.
-/

#print axioms x1_root_eight
#print axioms x1_root_zero
#print axioms x1_root_eight_complex
#print axioms r295_x1_collapse
#print axioms r295_x1_collapse_complex
#print axioms r295_x1_data
#print axioms r295_PPx2_recQ
#print axioms r295_PPx3_recQ
#print axioms r295_P10x2_recQ
#print axioms r295_P10x3_recQ
#print axioms r295_P01x2_recQ
#print axioms r295_P01x3_recQ
#print axioms r295_P11x2_recQ
#print axioms r295_P11x3_recQ
#print axioms r295_PPx2_closed
#print axioms r295_PPx3_closed
#print axioms r295_P10x2_closed
#print axioms r295_P10x3_closed
#print axioms r295_P01x2_closed
#print axioms r295_P01x3_closed
#print axioms r295_P11x2_closed
#print axioms r295_P11x3_closed
#print axioms r295_seq_contraction

end SquarefreeBooks
