/-
YangMills.DualBook.BallAlgebra19 — R277, THE MACHINE ROWS (Gen, window of 2026-12-06).

PROVENANCE
  Built on the C99 engine pin 24d05e80ad0353e01fbb5fe7c06d3bc1 at OPERATIVE_PIN,
  authored at the egress fence (codeload 000, elan 000, one probe each,
  ONE-PROBE EXIT per THE EGRESS-FENCE LAW): author-and-bank, compile owed to
  Monty (the R250/R251/R274/R275/R276 pattern). R276's receipt (Gemini,
  43ed01c, 18,476 jobs, 0 errors, 0 sorry) is the green layer this module
  imports: YangMills.DualBook.BallAlgebra18.

THE RUNG THIS MODULE CLOSES
  R274/R275 closed the analysis, not the machine. The deployed log front door
  (Rig_log_front_real, authored R276, deployed green at 43ed01c) still carries
  EIGHT machine-row hypotheses — hguard_lo/hi, hzzguard_lo/hi, hremm_lo/hi,
  hzz2, hrem2 — because nobody had yet derived them from the ball algebra
  itself. R277 derives all eight. The capstone below (Rig_log_front_prime) is
  Rig_log_front_real's shape with the eight rows GONE: the honest inventory
  is hRig, hpos, hx, the two fuel rows, and ONE scale row, 8 ≤ g.S. The
  measured floor (r277_preflight.js, BigInt-exact, 8,537-point grid):
  hguard S=1, hzzguard S=4, hremm S=0, hzz2 S=3, hrem2 S=0; the proven row
  8 ≤ g.S carries four bits of margin over the binding measured floor.

THE FOUR INSTRUMENTS (each a new reusable stone)
  1. THE MIDPOINT LAWS: mul of nonneg-midpoint balls keeps a nonneg midpoint
     (the product floor loses nothing below zero), and div of a
     nonneg-midpoint ball by a strictly-positive-guarded ball keeps a
     nonneg midpoint (case x1 ≥ 0: the tight low corner and the high
     ceiling corner are both nonneg; case x1 < 0: the same-denominator
     pairing (F+1+C)·y1 > (x1+x2)·ONE ≥ 0, and the truncation tdiv2 cannot
     dip below zero).
  2. THE WALK LAW: the term component of the generic 80-step Taylor walk
     never lets its midpoint go negative — one induction over
     walk_range_succ rides the mul law.
  3. THE GUARD LAW: any z with 0 ≤ z.m, 3·z.m ≤ ONE+9, 0 ≤ z.r,
     6·z.r ≤ ONE+36 keeps 1 − z² strictly positive at scale 6 ≤ S. The
     lnPosZ corner analysis supplies exactly those bounds (lo ≥ −4,
     hi ≤ (ONE+9)/3 through the 3x ≤ y+6 corner certificate).
  4. THE ADDRESS LAW: both arms of lnPosM carry ONE ≤ m₀ ≤ 2·ONE−1, r₀ ≤ 1
     — the two-sided envelope of R276 made Int-side, per arm.

NOTARY
  #print axioms on every public theorem below. Expected debt:
  [propext, Classical.choice, Quot.sound] and nothing else.
-/

import Mathlib
import YangMills.DualBook.BallAlgebra18

set_option maxHeartbeats 1000000

namespace BallAlg2

/-! ## Section A — the private twoPow cast re-lemmas (B18's copies,
restated here because B18's are private). -/

private theorem twoPow_posR' (k : Nat) :
    (0 : ℝ) < ((twoPow k : ℝ)) := by
  exact_mod_cast twoPow_pos k

/-! ## Section B — the division spec suite: the sign and monotonicity laws
every corner argument below rides. All are consequences of the deployed
floorDiv_pos_spec / ceilDiv_pos_spec (R251-green, root namespace). -/

theorem r277_floorDiv_zero (b : Int) (hb : 0 < b) : floorDiv 0 b = 0 := by
  have h := floorDiv_pos_spec 0 b hb
  rcases lt_trichotomy (floorDiv 0 b) 0 with hlt | heq | hgt
  · nlinarith [h.2, hb]
  · exact heq
  · nlinarith [h.1, hb]

theorem r277_floorDiv_nonneg (a b : Int) (hb : 0 < b) (ha : 0 ≤ a) :
    0 ≤ floorDiv a b := by
  have h := floorDiv_pos_spec a b hb
  by_contra hC
  push_neg at hC
  have h1 : (floorDiv a b + 1) * b ≤ 0 := by nlinarith [hC, hb]
  nlinarith [h.2, h1, ha]

theorem r277_ceilDiv_nonneg (a b : Int) (hb : 0 < b) (ha : 0 ≤ a) :
    0 ≤ ceilDiv a b := by
  have h := ceilDiv_pos_spec a b hb
  by_contra hC
  push_neg at hC
  have h1 : ceilDiv a b * b ≤ -b := by nlinarith [hC, hb]
  exact absurd (h.1.trans h1) (by omega)

theorem r277_floorDiv_mono_num (a a' b : Int) (hb : 0 < b) (h : a ≤ a') :
    floorDiv a b ≤ floorDiv a' b := by
  have h1 := (floorDiv_pos_spec a b hb).1
  have h2 := (floorDiv_pos_spec a' b hb).2
  by_contra hC
  push_neg at hC
  have h3 : (floorDiv a' b + 1) * b ≤ floorDiv a b * b := by nlinarith [hC, hb]
  nlinarith [h1, h2, h3, h]

theorem r277_ceilDiv_mono_num (a a' b : Int) (hb : 0 < b) (h : a ≤ a') :
    ceilDiv a b ≤ ceilDiv a' b := by
  have h1 := r277_floorDiv_mono_num (-a') (-a) b hb (by omega)
  unfold ceilDiv
  omega

theorem r277_floorDiv_anti_den (a b b' : Int) (ha : 0 ≤ a)
    (hb : 0 < b) (hbb : b ≤ b') :
    floorDiv a b' ≤ floorDiv a b := by
  have hb' : 0 < b' := lt_of_lt_of_le hb hbb
  have h1 := (floorDiv_pos_spec a b hb).2
  have h2 := (floorDiv_pos_spec a b' hb').1
  have hf : 0 ≤ floorDiv a b := r277_floorDiv_nonneg a b hb ha
  by_contra hC
  push_neg at hC
  have h3 : (floorDiv a b + 1) * b' ≤ floorDiv a b' * b' := by
    nlinarith [hC, hb']
  have h4 : floorDiv a b * b ≤ floorDiv a b * b' := by nlinarith [hf, hbb]
  nlinarith [h1, h2, h3, h4]

theorem r277_floorDiv_mono_den_nonpos (a b b' : Int) (ha : a ≤ 0)
    (hb : 0 < b) (hbb : b ≤ b') :
    floorDiv a b ≤ floorDiv a b' := by
  have hb' : 0 < b' := lt_of_lt_of_le hb hbb
  by_cases hf' : floorDiv a b' ≤ -1
  · by_contra hC
    push_neg at hC
    have h1 := (floorDiv_pos_spec a b hb).1
    have h2 := (floorDiv_pos_spec a b' hb').2
    have h3 : (floorDiv a b' + 1) * b ≤ floorDiv a b * b := by nlinarith [hC, hb]
    have h4 : (floorDiv a b' + 1) * b' ≤ (floorDiv a b' + 1) * b := by
      nlinarith [hf', hbb]
    nlinarith [h1, h2, h3, h4]
  · have h5 := (floorDiv_pos_spec a b' hb').1
    have h6 : 0 ≤ floorDiv a b' * b' := by nlinarith [hf', hb']
    have h7 : 0 ≤ a := le_trans h6 h5
    have ha0 : a = 0 := by omega
    rw [ha0]
    rw [r277_floorDiv_zero b hb, r277_floorDiv_zero b' hb']

theorem r277_tdiv2_nonneg (x : Int) (hx : 0 ≤ x) : 0 ≤ tdiv2 x := by
  have h := (tdiv2_bounds x).1
  omega

/-! ## Section C — the ball shapes, made explicit. -/

theorem r277_add_m (g : Rig) (a b : Ball) : (Rig.add g a b).m = a.m + b.m := rfl
theorem r277_add_r (g : Rig) (a b : Ball) : (Rig.add g a b).r = a.r + b.r + 1 := rfl
theorem r277_sub_m (g : Rig) (a b : Ball) : (Rig.sub g a b).m = a.m - b.m := rfl
theorem r277_sub_r (g : Rig) (a b : Ball) : (Rig.sub g a b).r = a.r + b.r + 1 := rfl
theorem r277_ofInt_m (g : Rig) (n : Int) : (Rig.ofInt g n).m = n * g.ONE := rfl
theorem r277_ofInt_r (g : Rig) (n : Int) : (Rig.ofInt g n).r = 0 := rfl

theorem r277_mul_m (g : Rig) (a b : Ball) (hRig : g.ONE = twoPow g.S) :
    (Rig.mul g a b).m = floorDiv (a.m * b.m) g.ONE := by
  have h1 : (Rig.mul g a b).m = shrI (a.m * b.m) g.S := rfl
  rw [h1]
  unfold shrI
  rw [hRig]

theorem r277_mul_r (g : Rig) (a b : Ball) :
    (Rig.mul g a b).r
      = ceilDiv (a.r * (iabs b.m + b.r) + b.r * (iabs a.m + a.r) + a.r * b.r)
          g.ONE + 2 := rfl

theorem r277_mul_r_pos (g : Rig) (a b : Ball) (hRig : g.ONE = twoPow g.S)
    (ha : 0 ≤ a.r) (hb : 0 ≤ b.r) :
    2 ≤ (Rig.mul g a b).r := by
  have hOne : (0 : Int) < g.ONE := by rw [hRig]; exact twoPow_pos g.S
  rw [r277_mul_r]
  rw [iabs_eq_abs, iabs_eq_abs]
  have hW : 0 ≤ a.r * (|b.m| + b.r) + b.r * (|a.m| + a.r) + a.r * b.r := by
    have h1 := abs_nonneg (b.m)
    have h2 := abs_nonneg (a.m)
    nlinarith [h1, h2, ha, hb]
  have h3 := r277_ceilDiv_nonneg _ _ hOne hW
  omega

theorem r277_mul_mid_nonneg (g : Rig) (a b : Ball)
    (hRig : g.ONE = twoPow g.S) (ha : 0 ≤ a.m) (hb : 0 ≤ b.m) :
    0 ≤ (Rig.mul g a b).m := by
  have hOne : (0 : Int) < g.ONE := by rw [hRig]; exact twoPow_pos g.S
  rw [r277_mul_m g a b hRig]
  exact r277_floorDiv_nonneg (a.m * b.m) g.ONE hOne (by nlinarith [ha, hb])

/-! ## Section D — THE DIVISION INSTRUMENT: a nonneg-midpoint numerator over
a strictly-positive-guarded denominator keeps a nonneg-midpoint quotient. -/

theorem r277_divLo_ge (g : Rig) (a b : Ball) (B : Int)
    (h1 : B ≤ cornerF g (a.m - a.r) (b.m - b.r))
    (h2 : B ≤ cornerF g (a.m - a.r) (b.m + b.r))
    (h3 : B ≤ cornerF g (a.m + a.r) (b.m - b.r))
    (h4 : B ≤ cornerF g (a.m + a.r) (b.m + b.r)) :
    B ≤ divLo g a b := by
  unfold divLo updMin
  split_ifs <;> omega

theorem r277_divHi_le (g : Rig) (a b : Ball) (B : Int)
    (h1 : cornerC g (a.m - a.r) (b.m - b.r) ≤ B)
    (h2 : cornerC g (a.m - a.r) (b.m + b.r) ≤ B)
    (h3 : cornerC g (a.m + a.r) (b.m - b.r) ≤ B)
    (h4 : cornerC g (a.m + a.r) (b.m + b.r) ≤ B) :
    divHi g a b ≤ B := by
  unfold divHi updMax
  split_ifs <;> omega

theorem r277_cornerF_mono_num (g : Rig) (u u' y : Int)
    (hOne : 0 < g.ONE) (hy : 0 < y) (h : u ≤ u') :
    cornerF g u y ≤ cornerF g u' y := by
  unfold cornerF
  exact r277_floorDiv_mono_num (u * g.ONE) (u' * g.ONE) y hy
    (by nlinarith [h, hOne])

theorem r277_cornerF_le_cornerC (g : Rig) (u y : Int) (hy : 0 < y) :
    cornerF g u y ≤ cornerC g u y := by
  have hf := (floorDiv_pos_spec (u * g.ONE) y hy).1
  have hc := (ceilDiv_pos_spec (u * g.ONE) y hy).1
  unfold cornerF cornerC
  nlinarith [hf, hc, hy]

theorem r277_divCore_mid_nonneg (g : Rig) (a b : Ball)
    (hRig : g.ONE = twoPow g.S)
    (ham : 0 ≤ a.m) (har : 0 ≤ a.r) (hbr : 0 ≤ b.r)
    (hguard : 0 < b.m - b.r) :
    0 ≤ (Rig.divCore g a b).m := by
  have hOne : (0 : Int) < g.ONE := by rw [hRig]; exact twoPow_pos g.S
  rw [divCore_bridge g a b]
  show 0 ≤ tdiv2 (divLo g a b + divHi g a b)
  by_cases hx1 : 0 ≤ a.m - a.r
  · -- Case x1 ≥ 0: the tight low corner f(x1, y2) and the high ceiling
    -- corner c(x2, y1) are both nonneg, so both hulls are nonneg.
    have hF0 : 0 ≤ cornerF g (a.m - a.r) (b.m + b.r) := by
      unfold cornerF
      exact r277_floorDiv_nonneg _ _ (by omega) (by nlinarith [hx1, hOne])
    have hC0 : 0 ≤ cornerC g (a.m + a.r) (b.m - b.r) := by
      unfold cornerC
      exact r277_ceilDiv_nonneg _ _ (by omega) (by nlinarith [har, hOne])
    have h1 : cornerF g (a.m - a.r) (b.m + b.r) ≤ divLo g a b := by
      refine r277_divLo_ge g a b (cornerF g (a.m - a.r) (b.m + b.r)) ?_ ?_ ?_ ?_
      · exact r277_floorDiv_anti_den ((a.m - a.r) * g.ONE) (b.m - b.r)
          (b.m + b.r) (by nlinarith [hx1, hOne]) (by omega) (by omega)
      · exact le_rfl
      · exact le_trans
          (r277_floorDiv_anti_den ((a.m - a.r) * g.ONE) (b.m - b.r) (b.m + b.r)
            (by nlinarith [hx1, hOne]) (by omega) (by omega))
          (r277_cornerF_mono_num g (a.m - a.r) (a.m + a.r) (b.m - b.r)
            hOne (by omega) (by omega))
      · exact r277_cornerF_mono_num g (a.m - a.r) (a.m + a.r) (b.m + b.r)
          hOne (by omega) (by omega)
    have h2 : cornerC g (a.m + a.r) (b.m - b.r) ≤ divHi g a b :=
      divHi_ge_C21 g a b
    have hsum : 0 ≤ divLo g a b + divHi g a b := by omega
    exact r277_tdiv2_nonneg _ hsum
  · -- Case x1 < 0: lo rides the same-denominator pairing
    -- (F+1+C)·y1 > (x1+x2)·ONE ≥ 0, so F + C ≥ 0.
    have hFspec := (floorDiv_pos_spec ((a.m - a.r) * g.ONE) (b.m - b.r)
      (by omega)).2
    have hCspec := (ceilDiv_pos_spec ((a.m + a.r) * g.ONE) (b.m - b.r)
      (by omega)).1
    have hpair : (cornerF g (a.m - a.r) (b.m - b.r) + 1
        + cornerC g (a.m + a.r) (b.m - b.r)) * (b.m - b.r)
        > (a.m - a.r + (a.m + a.r)) * g.ONE := by
      unfold cornerF cornerC
      nlinarith [hFspec, hCspec]
    have hsum0 : 0 < cornerF g (a.m - a.r) (b.m - b.r) + 1
        + cornerC g (a.m + a.r) (b.m - b.r) := by
      by_contra hC
      push_neg at hC
      have h1 : (cornerF g (a.m - a.r) (b.m - b.r) + 1
          + cornerC g (a.m + a.r) (b.m - b.r)) * (b.m - b.r) ≤ 0 := by
        nlinarith [hC]
      have h2 : (a.m - a.r + (a.m + a.r)) * g.ONE ≥ 0 := by
        nlinarith [ham, hOne]
      nlinarith [hpair, h1, h2]
    have h1 : cornerF g (a.m - a.r) (b.m - b.r) ≤ divLo g a b := by
      refine r277_divLo_ge g a b (cornerF g (a.m - a.r) (b.m - b.r)) ?_ ?_ ?_ ?_
      · exact le_rfl
      · exact r277_floorDiv_mono_den_nonpos ((a.m - a.r) * g.ONE) (b.m - b.r)
          (b.m + b.r) (by nlinarith [hx1, hOne]) (by omega) (by omega)
      · exact r277_cornerF_mono_num g (a.m - a.r) (a.m + a.r) (b.m - b.r)
          hOne (by omega) (by omega)
      · exact le_trans
          (r277_floorDiv_mono_den_nonpos ((a.m - a.r) * g.ONE) (b.m - b.r) (b.m + b.r)
            (by nlinarith [hx1, hOne]) (by omega) (by omega))
          (r277_cornerF_mono_num g (a.m - a.r) (a.m + a.r) (b.m + b.r)
            hOne (by omega) (by omega))
    have h2 : cornerC g (a.m + a.r) (b.m - b.r) ≤ divHi g a b :=
      divHi_ge_C21 g a b
    have hsum : 0 ≤ divLo g a b + divHi g a b := by omega
    exact r277_tdiv2_nonneg _ hsum

theorem r277_div_mid_nonneg (g : Rig) (a b : Ball)
    (hRig : g.ONE = twoPow g.S)
    (ham : 0 ≤ a.m) (har : 0 ≤ a.r) (hbr : 0 ≤ b.r)
    (hguard : b.m > b.r) :
    0 ≤ (Rig.div g a b).m := by
  rw [Rig.div_eq_divCore_of_pos g a b hguard]
  exact r277_divCore_mid_nonneg g a b hRig ham har hbr (by omega)

theorem r277_div_r_nonneg (g : Rig) (a b : Ball)
    (hRig : g.ONE = twoPow g.S) (hbr : 0 ≤ b.r)
    (hguard : b.m > b.r) :
    0 ≤ (Rig.div g a b).r := by
  have hy1 : 0 < b.m - b.r := by omega
  have hy2 : 0 < b.m + b.r := by omega
  rw [Rig.div_eq_divCore_of_pos g a b hguard, divCore_bridge g a b]
  change 0 ≤ tdiv2 (divHi g a b - divLo g a b) + 2
  have h1 : divLo g a b ≤ cornerF g (a.m + a.r) (b.m + b.r) :=
    divLo_le_F22 g a b
  have h2 : cornerC g (a.m + a.r) (b.m + b.r) ≤ divHi g a b :=
    divHi_ge_C22 g a b
  have h3 : cornerF g (a.m + a.r) (b.m + b.r)
      ≤ cornerC g (a.m + a.r) (b.m + b.r) :=
    r277_cornerF_le_cornerC g (a.m + a.r) (b.m + b.r) (by omega)
  have h4 : 0 ≤ divHi g a b - divLo g a b := by omega
  have h5 := r277_tdiv2_nonneg _ h4
  omega

/-! ## Section E — THE WALK LAW: the term component's midpoint never goes
negative when it starts nonneg and the ratio ball's midpoint is nonneg. -/

theorem r277_genStep_term (g : Rig) (q : Ball) (Dv : Nat → Int)
    (alt : Nat → Bool) (k : Nat) (st : Ball × Ball) :
    (genStep g q Dv alt k st).1 = Rig.mul g st.1 q := rfl

theorem r277_walk_term_mid_nonneg (g : Rig) (q : Ball) (Dv : Nat → Int)
    (alt : Nat → Bool) (st : Ball × Ball)
    (hRig : g.ONE = twoPow g.S)
    (hq : 0 ≤ q.m) (hst : 0 ≤ st.1.m) (n : Nat) :
    0 ≤ (walk (genStep g q Dv alt) (List.range n) st).1.m := by
  induction n with
  | zero => exact hst
  | succ n ih =>
    rw [walk_range_succ, r277_genStep_term]
    exact r277_mul_mid_nonneg g
      (walk (genStep g q Dv alt) (List.range n) st).1 q hRig ih hq

/-- The walk law's radius twin: the term component's RADIUS also never
goes negative — one induction over walk_range_succ rides the mul radius
law, exactly as the midpoint twin does. -/

theorem r277_walk_term_r_nonneg (g : Rig) (q : Ball) (Dv : Nat → Int)
    (alt : Nat → Bool) (st : Ball × Ball)
    (hRig : g.ONE = twoPow g.S)
    (hqr : 0 ≤ q.r) (hstr : 0 ≤ st.1.r) (n : Nat) :
    0 ≤ (walk (genStep g q Dv alt) (List.range n) st).1.r := by
  induction n with
  | zero => exact hstr
  | succ n ih =>
    rw [walk_range_succ, r277_genStep_term]
    have h2 := r277_mul_r_pos g
      (walk (genStep g q Dv alt) (List.range n) st).1 q hRig ih hqr
    omega

/-! ## Section F — THE ADDRESS: the two-sided envelope, Int-side, and the
two arms of the normalization mantissa. -/

private theorem r277_env_int (v : Int) (hv : (0 : Int) < v)
    (hfuel : v.natAbs < 2 ^ 63) :
    twoPow (bitLenI v - 1) ≤ v ∧ v < twoPow (bitLenI v) ∧ 1 ≤ bitLenI v := by
  obtain ⟨hL, hU, hbl1⟩ := natBitLen_two v hv hfuel
  have hP1 : (0 : ℝ) < ((twoPow (bitLenI v - 1) : Int) : ℝ) := twoPow_posR' _
  have hP2 : (0 : ℝ) < ((twoPow (bitLenI v : Nat) : Int) : ℝ) := twoPow_posR' _
  have i1 : ((twoPow (bitLenI v - 1) : Int) : ℝ) ≤ ((v : ℝ)) := by
    exact_mod_cast hL
  have i2 : ((v : ℝ)) < ((twoPow (bitLenI v : Nat) : Int) : ℝ) := by
    exact_mod_cast hU
  exact ⟨by exact_mod_cast i1, by exact_mod_cast i2, hbl1⟩

theorem r277_lnPosM_bounds (g : Rig) (v : Int)
    (hRig : g.ONE = twoPow g.S) (hv : (0 : Int) < v)
    (hfuel : v.natAbs < 2 ^ 63) :
    (lnPosM g v).r ≤ 1 ∧ g.ONE ≤ (lnPosM g v).m
      ∧ (lnPosM g v).m ≤ 2 * g.ONE - 1 := by
  obtain ⟨hL, hU, hbl1⟩ := r277_env_int v hv hfuel
  have hOne : (0 : Int) < g.ONE := by rw [hRig]; exact twoPow_pos g.S
  simp only [lnPosM]
  split
  · -- ARM 1 (0 ≤ sh): m₀ = v · 2^sh, r₀ = 0
    rename_i hsh
    have hto := Int.toNat_of_nonneg hsh
    have hSk : (bitLenI v - 1)
        + ((g.S : Int) - ((bitLenI v : Int) - 1)).toNat = g.S := by
      push_cast
      omega
    have hmul : twoPow (bitLenI v - 1)
        * twoPow ((g.S : Int) - ((bitLenI v : Int) - 1)).toNat
        = twoPow g.S := by
      have hE : twoPow g.S
          = twoPow ((bitLenI v - 1)
            + ((g.S : Int) - ((bitLenI v : Int) - 1)).toNat) :=
        congrArg twoPow hSk.symm
      rw [hE, twoPow_add]
    have hp : (0 : Int)
        < twoPow ((g.S : Int) - ((bitLenI v : Int) - 1)).toNat :=
      twoPow_pos _
    refine ⟨?_, ?_, ?_⟩
    · show (0 : Int) ≤ 1
      omega
    · show g.ONE ≤ v * twoPow ((g.S : Int) - ((bitLenI v : Int) - 1)).toNat
      rw [hRig, ← hmul]
      nlinarith [hL, hp]
    · show v * twoPow ((g.S : Int) - ((bitLenI v : Int) - 1)).toNat
        ≤ 2 * g.ONE - 1
      have h2 : twoPow (bitLenI v) = 2 * twoPow (bitLenI v - 1) := by
        have hE : twoPow (bitLenI v)
            = twoPow ((bitLenI v - 1) + 1) := congrArg twoPow (by omega)
        rw [hE, twoPow_add, show twoPow 1 = 2 from rfl]
        ring
      rw [hRig]
      nlinarith [hU, h2, hp, hmul]
  · -- ARM 2 (sh < 0): m₀ = shrI v k, r₀ = 1, k + S = bl − 1
    rename_i hsh
    have hto := Int.toNat_of_nonneg (by omega : (0 : Int)
      ≤ -((g.S : Int) - ((bitLenI v : Int) - 1)))
    have hkS : (-((g.S : Int) - ((bitLenI v : Int) - 1))).toNat + g.S
        = bitLenI v - 1 := by
      push_cast
      omega
    have htp : twoPow (bitLenI v - 1)
        = twoPow (-((g.S : Int) - ((bitLenI v : Int) - 1))).toNat * g.ONE := by
      have hE : twoPow (bitLenI v - 1)
          = twoPow ((-((g.S : Int) - ((bitLenI v : Int) - 1))).toNat + g.S) :=
        congrArg twoPow hkS.symm
      rw [hE, twoPow_add, hRig]
    have h2 : twoPow (bitLenI v) = 2 * twoPow (bitLenI v - 1) := by
      have hE : twoPow (bitLenI v)
          = twoPow ((bitLenI v - 1) + 1) := congrArg twoPow (by omega)
      rw [hE, twoPow_add, show twoPow 1 = 2 from rfl]
      ring
    have hfd := floorDiv_pos_spec v
      (twoPow (-((g.S : Int) - ((bitLenI v : Int) - 1))).toNat)
      (twoPow_pos _)
    refine ⟨?_, ?_, ?_⟩
    · show (1 : Int) ≤ 1
      omega
    · show g.ONE ≤ shrI v
        (-((g.S : Int) - ((bitLenI v : Int) - 1))).toNat
      rw [shrI, hRig]
      have hmono := r277_floorDiv_mono_num (twoPow (bitLenI v - 1)) v
        (twoPow (-((g.S : Int) - ((bitLenI v : Int) - 1))).toNat)
        (twoPow_pos _) hL
      have hexact : floorDiv (twoPow (bitLenI v - 1))
          (twoPow (-((g.S : Int) - ((bitLenI v : Int) - 1))).toNat)
          = twoPow g.S := by
        rw [htp]
        have hp : (0 : Int)
            < twoPow (-((g.S : Int) - ((bitLenI v : Int) - 1))).toNat :=
          twoPow_pos _
        have hsp := floorDiv_pos_spec
          (twoPow (-((g.S : Int) - ((bitLenI v : Int) - 1))).toNat * g.ONE)
          (twoPow (-((g.S : Int) - ((bitLenI v : Int) - 1))).toNat) hp
        nlinarith [hsp, hp]
      exact le_trans hexact.symm.le hmono
    · show shrI v (-((g.S : Int) - ((bitLenI v : Int) - 1))).toNat
        ≤ 2 * g.ONE - 1
      rw [shrI, hRig]
      have hp : (0 : Int)
          < twoPow (-((g.S : Int) - ((bitLenI v : Int) - 1))).toNat :=
        twoPow_pos _
      have hu : v < twoPow (-((g.S : Int) - ((bitLenI v : Int) - 1))).toNat
          * (2 * twoPow g.S) := by
        have hu' : v < twoPow (bitLenI v) := hU
        rw [h2, htp] at hu'
        nlinarith [hu', hp]
      nlinarith [hfd.1, hu, hp]

/-! ## Section G — THE EIGHT MACHINE ROWS. -/

/-- Row 1: the lnPosM+1 guard ball is strictly positive at every endpoint,
from the mantissa's two-sided certificate alone (needs 1 ≤ S). -/

theorem r277_guard_row (g : Rig) (v : Int)
    (hRig : g.ONE = twoPow g.S) (hv : (0 : Int) < v)
    (hfuel : v.natAbs < 2 ^ 63) (hS : (1 : Nat) ≤ g.S) :
    (Rig.add g (lnPosM g v) (Rig.ofInt g 1)).m
      > (Rig.add g (lnPosM g v) (Rig.ofInt g 1)).r := by
  obtain ⟨hr1, hmlo, hmhi⟩ := r277_lnPosM_bounds g v hRig hv hfuel
  have hOne : (2 : Int) ≤ g.ONE := by
    have h1 : (2 : ℕ) ^ 1 ≤ (2 : ℕ) ^ g.S := Nat.pow_le_pow_right (by omega : 0 < 2) hS
    rw [hRig]; unfold twoPow; exact_mod_cast h1
  rw [r277_add_m, r277_add_r, r277_ofInt_m, r277_ofInt_r]
  omega

/-- The corner certificates the lnPosZ hull analysis rides. -/

theorem r277_floor_ge (g : Rig) (x y : Int)
    (hOne : (0 : Int) < g.ONE) (hOne4 : (4 : Int) ≤ g.ONE)
    (hx : -2 ≤ x) (hy : 2 * g.ONE - 2 ≤ y) :
    -4 ≤ cornerF g x y := by
  have hy0 : 0 < y := by omega
  unfold cornerF
  have hf := (floorDiv_pos_spec (x * g.ONE) y hy0).2
  by_contra hC
  push_neg at hC
  have h1 : x * g.ONE ≥ -2 * g.ONE := by nlinarith [hx, hOne]
  have h2 : floorDiv (x * g.ONE) y * y + y ≤ -4 * y := by nlinarith [hC, hy0]
  have h3 : -4 * y ≤ -8 * g.ONE + 8 := by nlinarith [hy]
  have h4 : x * g.ONE < -8 * g.ONE + 8 := by nlinarith [hf, h2, h3]
  nlinarith [h1, h4, hOne4]

theorem r277_ceil_le (g : Rig) (x y : Int)
    (hOne : (0 : Int) < g.ONE)
    (hx3 : 3 * x ≤ y + 6) (hy1 : g.ONE ≤ y) :
    3 * cornerC g x y ≤ g.ONE + 9 := by
  have hy0 : 0 < y := by omega
  unfold cornerC
  have hc := (ceilDiv_pos_spec (x * g.ONE) y hy0).2
  by_contra hC
  push_neg at hC
  have h1 : (g.ONE + 10) * y ≤ 3 * ceilDiv (x * g.ONE) y * y := by
    nlinarith [hC, hy0]
  have h2 : 3 * ceilDiv (x * g.ONE) y * y < 3 * x * g.ONE + 3 * y := by
    nlinarith [hc]
  have h3 : 3 * x * g.ONE ≤ (y + 6) * g.ONE := by nlinarith [hx3, hOne]
  nlinarith [h1, h2, h3, hy1, hOne]

/-- The lnPosZ ball's corner certificate — 0 ≤ z.m, 3·z.m ≤ ONE+9,
0 ≤ z.r, 6·z.r ≤ ONE+36 (needs 2 ≤ S). -/

theorem r277_z_bounds (g : Rig) (v : Int)
    (hRig : g.ONE = twoPow g.S) (hv : (0 : Int) < v)
    (hfuel : v.natAbs < 2 ^ 63) (hS : (2 : Nat) ≤ g.S) :
    0 ≤ (lnPosZ g v).m ∧ 3 * (lnPosZ g v).m ≤ g.ONE + 9
      ∧ 0 ≤ (lnPosZ g v).r ∧ 6 * (lnPosZ g v).r ≤ g.ONE + 36 := by
  obtain ⟨hr1, hmlo, hmhi⟩ := r277_lnPosM_bounds g v hRig hv hfuel
  have hOne : (0 : Int) < g.ONE := by rw [hRig]; exact twoPow_pos g.S
  have hOne4 : (4 : Int) ≤ g.ONE := by
    have h1 : (2 : ℕ) ^ 2 ≤ (2 : ℕ) ^ g.S := Nat.pow_le_pow_right (by omega : 0 < 2) hS
    rw [hRig]; unfold twoPow; exact_mod_cast h1
  have hr0 : 0 ≤ (lnPosM g v).r := by
    simp only [lnPosM]; split <;> norm_num
  have hguard := r277_guard_row g v hRig hv hfuel (by omega)
  have hz : lnPosZ g v = Rig.divCore g
      (Rig.sub g (lnPosM g v) (Rig.ofInt g 1))
      (Rig.add g (lnPosM g v) (Rig.ofInt g 1)) := by
    unfold lnPosZ
    rw [Rig.div_eq_divCore_of_pos g _ _ hguard]
  -- the four corner coordinates, made explicit
  have exl : (Rig.sub g (lnPosM g v) (Rig.ofInt g 1)).m
      - (Rig.sub g (lnPosM g v) (Rig.ofInt g 1)).r
      = (lnPosM g v).m - g.ONE - ((lnPosM g v).r + 1) := by
    rw [r277_sub_m, r277_sub_r, r277_ofInt_m, r277_ofInt_r]; ring
  have exh : (Rig.sub g (lnPosM g v) (Rig.ofInt g 1)).m
      + (Rig.sub g (lnPosM g v) (Rig.ofInt g 1)).r
      = (lnPosM g v).m - g.ONE + ((lnPosM g v).r + 1) := by
    rw [r277_sub_m, r277_sub_r, r277_ofInt_m, r277_ofInt_r]; ring
  have eyl : (Rig.add g (lnPosM g v) (Rig.ofInt g 1)).m
      - (Rig.add g (lnPosM g v) (Rig.ofInt g 1)).r
      = (lnPosM g v).m + g.ONE - ((lnPosM g v).r + 1) := by
    rw [r277_add_m, r277_add_r, r277_ofInt_m, r277_ofInt_r]; ring
  have eyh : (Rig.add g (lnPosM g v) (Rig.ofInt g 1)).m
      + (Rig.add g (lnPosM g v) (Rig.ofInt g 1)).r
      = (lnPosM g v).m + g.ONE + ((lnPosM g v).r + 1) := by
    rw [r277_add_m, r277_add_r, r277_ofInt_m, r277_ofInt_r]; ring
  -- Row: 0 ≤ z.m by the division instrument
  have hm0 : 0 ≤ (lnPosZ g v).m := by
    rw [hz]
    refine r277_divCore_mid_nonneg g _ _ hRig ?_ ?_ ?_ ?_
    · rw [r277_sub_m, r277_ofInt_m]
      omega
    · rw [r277_sub_r, r277_ofInt_r]
      omega
    · rw [r277_add_r, r277_ofInt_r]
      omega
    · rw [r277_add_m, r277_add_r, r277_ofInt_m, r277_ofInt_r]
      omega
  -- lo ≥ −4
  have hlo4 : -4 ≤ divLo g (Rig.sub g (lnPosM g v) (Rig.ofInt g 1))
      (Rig.add g (lnPosM g v) (Rig.ofInt g 1)) := by
    refine r277_divLo_ge g _ _ (-4) ?_ ?_ ?_ ?_
    · rw [exl, eyl]
      exact r277_floor_ge g _ _ hOne hOne4 (by omega) (by omega)
    · rw [exl, eyh]
      exact r277_floor_ge g _ _ hOne hOne4 (by omega) (by omega)
    · rw [exh, eyl]
      exact r277_floor_ge g _ _ hOne hOne4 (by omega) (by omega)
    · rw [exh, eyh]
      exact r277_floor_ge g _ _ hOne hOne4 (by omega) (by omega)
  -- hi ≤ (ONE+9)/3
  have hB3 : 3 * ((g.ONE + 9) / 3) ≤ g.ONE + 9 := by omega
  have hhiB : divHi g (Rig.sub g (lnPosM g v) (Rig.ofInt g 1))
      (Rig.add g (lnPosM g v) (Rig.ofInt g 1)) ≤ (g.ONE + 9) / 3 := by
    refine r277_divHi_le g _ _ ((g.ONE + 9) / 3) ?_ ?_ ?_ ?_
    · rw [exl, eyl]
      have hc := r277_ceil_le g ((lnPosM g v).m - g.ONE - ((lnPosM g v).r + 1))
        ((lnPosM g v).m + g.ONE - ((lnPosM g v).r + 1)) hOne (by omega) (by omega)
      omega
    · rw [exl, eyh]
      have hc := r277_ceil_le g ((lnPosM g v).m - g.ONE - ((lnPosM g v).r + 1))
        ((lnPosM g v).m + g.ONE + ((lnPosM g v).r + 1)) hOne (by omega) (by omega)
      omega
    · rw [exh, eyl]
      have hc := r277_ceil_le g ((lnPosM g v).m - g.ONE + ((lnPosM g v).r + 1))
        ((lnPosM g v).m + g.ONE - ((lnPosM g v).r + 1)) hOne (by omega) (by omega)
      omega
    · rw [exh, eyh]
      have hc := r277_ceil_le g ((lnPosM g v).m - g.ONE + ((lnPosM g v).r + 1))
        ((lnPosM g v).m + g.ONE + ((lnPosM g v).r + 1)) hOne (by omega) (by omega)
      omega
  -- lo ≤ hi
  have hlohi : divLo g (Rig.sub g (lnPosM g v) (Rig.ofInt g 1))
      (Rig.add g (lnPosM g v) (Rig.ofInt g 1))
      ≤ divHi g (Rig.sub g (lnPosM g v) (Rig.ofInt g 1))
      (Rig.add g (lnPosM g v) (Rig.ofInt g 1)) := by
    have h1 := divLo_le_F22 g (Rig.sub g (lnPosM g v) (Rig.ofInt g 1))
      (Rig.add g (lnPosM g v) (Rig.ofInt g 1))
    have h2 := divHi_ge_C22 g (Rig.sub g (lnPosM g v) (Rig.ofInt g 1))
      (Rig.add g (lnPosM g v) (Rig.ofInt g 1))
    have h3 := r277_cornerF_le_cornerC g
      ((Rig.sub g (lnPosM g v) (Rig.ofInt g 1)).m
        + (Rig.sub g (lnPosM g v) (Rig.ofInt g 1)).r)
      ((Rig.add g (lnPosM g v) (Rig.ofInt g 1)).m
        + (Rig.add g (lnPosM g v) (Rig.ofInt g 1)).r)
      (by rw [eyh]; omega)
    omega
  -- the hull equations
  have hmEq : (lnPosZ g v).m
      = tdiv2 (divLo g (Rig.sub g (lnPosM g v) (Rig.ofInt g 1))
        (Rig.add g (lnPosM g v) (Rig.ofInt g 1))
        + divHi g (Rig.sub g (lnPosM g v) (Rig.ofInt g 1))
        (Rig.add g (lnPosM g v) (Rig.ofInt g 1))) := by
    rw [hz, divCore_bridge]
  have hrEq : (lnPosZ g v).r
      = tdiv2 (divHi g (Rig.sub g (lnPosM g v) (Rig.ofInt g 1))
        (Rig.add g (lnPosM g v) (Rig.ofInt g 1))
        - divLo g (Rig.sub g (lnPosM g v) (Rig.ofInt g 1))
        (Rig.add g (lnPosM g v) (Rig.ofInt g 1))) + 2 := by
    rw [hz, divCore_bridge]
  -- the four bounds
  have hzm : 3 * (lnPosZ g v).m ≤ g.ONE + 9 := by
    have h := (tdiv2_bounds (divLo g (Rig.sub g (lnPosM g v) (Rig.ofInt g 1))
      (Rig.add g (lnPosM g v) (Rig.ofInt g 1))
      + divHi g (Rig.sub g (lnPosM g v) (Rig.ofInt g 1))
      (Rig.add g (lnPosM g v) (Rig.ofInt g 1)))).2
    rw [hmEq]
    omega
  have hzr0 : 0 ≤ (lnPosZ g v).r := by
    have h := (tdiv2_bounds (divHi g (Rig.sub g (lnPosM g v) (Rig.ofInt g 1))
      (Rig.add g (lnPosM g v) (Rig.ofInt g 1))
      - divLo g (Rig.sub g (lnPosM g v) (Rig.ofInt g 1))
      (Rig.add g (lnPosM g v) (Rig.ofInt g 1)))).1
    rw [hrEq]
    omega
  have hzr : 6 * (lnPosZ g v).r ≤ g.ONE + 36 := by
    have h := (tdiv2_bounds (divHi g (Rig.sub g (lnPosM g v) (Rig.ofInt g 1))
      (Rig.add g (lnPosM g v) (Rig.ofInt g 1))
      - divLo g (Rig.sub g (lnPosM g v) (Rig.ofInt g 1))
      (Rig.add g (lnPosM g v) (Rig.ofInt g 1)))).2
    rw [hrEq]
    omega
  exact ⟨hm0, hzm, hzr0, hzr⟩

/-- THE GUARD LAW: any z in the certificate's range keeps 1 − z² strictly
positive at scale 6 ≤ S. -/

theorem r277_zz_guard_of_bounds (g : Rig) (z : Ball)
    (hRig : g.ONE = twoPow g.S) (hS : (6 : Nat) ≤ g.S)
    (hz0 : 0 ≤ z.m) (hzr0 : 0 ≤ z.r)
    (hzm : 3 * z.m ≤ g.ONE + 9) (hzr : 6 * z.r ≤ g.ONE + 36) :
    (Rig.sub g (Rig.ofInt g 1) (Rig.mul g z z)).m
      > (Rig.sub g (Rig.ofInt g 1) (Rig.mul g z z)).r := by
  have hOne : (0 : Int) < g.ONE := by rw [hRig]; exact twoPow_pos g.S
  have hOne64 : (64 : Int) ≤ g.ONE := by
    have h1 : (2 : ℕ) ^ 6 ≤ (2 : ℕ) ^ g.S := Nat.pow_le_pow_right (by omega : 0 < 2) hS
    rw [hRig]; unfold twoPow; exact_mod_cast h1
  have hm2 : (Rig.mul g z z).m = floorDiv (z.m * z.m) g.ONE :=
    r277_mul_m g z z hRig
  have hf2 := floorDiv_pos_spec (z.m * z.m) g.ONE hOne
  have hz2m0 : 0 ≤ (Rig.mul g z z).m := by
    rw [hm2]
    exact r277_floorDiv_nonneg (z.m * z.m) g.ONE hOne (by nlinarith [hz0])
  -- 9·z2m ≤ ONE + 27
  have h9 : 9 * (Rig.mul g z z).m ≤ g.ONE + 27 := by
    have s1 : z.m * z.m * 9 ≤ (g.ONE + 9) * (g.ONE + 9) := by
      nlinarith [hzm, hz0]
    have s2 : (g.ONE + 9) * (g.ONE + 9) ≤ g.ONE * (g.ONE + 27) := by
      nlinarith [hOne64]
    rw [hm2]
    nlinarith [hf2.1, s1, s2, hOne]
  -- 36·c ≤ 7·ONE + 594
  have hW : (Rig.mul g z z).r
      = ceilDiv (2 * z.r * z.m + 3 * z.r * z.r) g.ONE + 2 := by
    rw [r277_mul_r, iabs_eq_abs, abs_of_nonneg hz0]
    congr 2; ring
  have hc2 := ceilDiv_pos_spec (2 * z.r * z.m + 3 * z.r * z.r) g.ONE hOne
  have t1 : 18 * z.r * z.m ≤ (g.ONE + 36) * (g.ONE + 9) := by
    nlinarith [hzr, hzm, hzr0, hz0]
  have t2 : 36 * z.r * z.r ≤ (g.ONE + 36) * (g.ONE + 36) := by
    nlinarith [hzr, hzr0]
  have s3 : 36 * (2 * z.r * z.m + 3 * z.r * z.r)
      ≤ 7 * g.ONE * g.ONE + 396 * g.ONE + 5184 := by
    nlinarith [t1, t2]
  have hc3 : 36 * ceilDiv (2 * z.r * z.m + 3 * z.r * z.r) g.ONE
      ≤ 7 * g.ONE + 594 := by
    nlinarith [hc2.2, s3, hOne64, hOne]
  -- the guard ball's explicit shape
  have hsubm : (Rig.sub g (Rig.ofInt g 1) (Rig.mul g z z)).m
      = g.ONE - (Rig.mul g z z).m := by
    rw [r277_sub_m, r277_ofInt_m]; ring
  have hsubr : (Rig.sub g (Rig.ofInt g 1) (Rig.mul g z z)).r
      = (Rig.mul g z z).r + 1 := by
    rw [r277_sub_r, r277_ofInt_r]
    omega
  rw [hsubm, hsubr, hW]
  omega

/-- Row 2: the lnPos 1 − z² guard at every endpoint. -/

theorem r277_zzguard_row (g : Rig) (v : Int)
    (hRig : g.ONE = twoPow g.S) (hv : (0 : Int) < v)
    (hfuel : v.natAbs < 2 ^ 63) (hS : (8 : Nat) ≤ g.S) :
    (Rig.sub g (Rig.ofInt g 1)
        (Rig.mul g (lnPosZ g v) (lnPosZ g v))).m
      > (Rig.sub g (Rig.ofInt g 1)
        (Rig.mul g (lnPosZ g v) (lnPosZ g v))).r := by
  obtain ⟨hz0, hzm, hzr0, hzr⟩ := r277_z_bounds g v hRig hv hfuel (by omega)
  exact r277_zz_guard_of_bounds g (lnPosZ g v) hRig (by omega) hz0 hzr0 hzm hzr

/-- The ofRat 1/3 ball's explicit certificate (needs 2 ≤ S). -/

theorem r277_ofRat_third (g : Rig) (hRig : g.ONE = twoPow g.S)
    (hS : (2 : Nat) ≤ g.S) :
    1 ≤ (Rig.ofRat g 1 3).m ∧ 3 * (Rig.ofRat g 1 3).m ≤ g.ONE + 3
      ∧ (Rig.ofRat g 1 3).r = 1 := by
  have hOne : (0 : Int) < g.ONE := by rw [hRig]; exact twoPow_pos g.S
  have h4 : (4 : Int) ≤ g.ONE := by
    have h1 : (2 : ℕ) ^ 2 ≤ (2 : ℕ) ^ g.S := Nat.pow_le_pow_right (by omega : 0 < 2) hS
    rw [hRig]; unfold twoPow; exact_mod_cast h1
  have hlo := floorDiv_pos_spec (1 * g.ONE) 3 (by omega)
  have hhi := ceilDiv_pos_spec (1 * g.ONE) 3 (by omega)
  have hlo1 : 1 ≤ floorDiv (1 * g.ONE) 3 := by
    by_contra hC
    push_neg at hC
    omega
  have hhihi : ceilDiv (1 * g.ONE) 3 ≤ floorDiv (1 * g.ONE) 3 + 1 := by
    omega
  have hhilo : floorDiv (1 * g.ONE) 3 ≤ ceilDiv (1 * g.ONE) 3 := by
    omega
  refine ⟨?_, ?_, ?_⟩
  · have h := (tdiv2_bounds (floorDiv (1 * g.ONE) 3
      + ceilDiv (1 * g.ONE) 3)).1
    show 1 ≤ (Rig.ofRat g 1 3).m
    rw [show (Rig.ofRat g 1 3).m
      = tdiv2 (floorDiv (1 * g.ONE) 3 + ceilDiv (1 * g.ONE) 3) from rfl]
    omega
  · have h := (tdiv2_bounds (floorDiv (1 * g.ONE) 3
      + ceilDiv (1 * g.ONE) 3)).2
    show 3 * (Rig.ofRat g 1 3).m ≤ g.ONE + 3
    rw [show (Rig.ofRat g 1 3).m
      = tdiv2 (floorDiv (1 * g.ONE) 3 + ceilDiv (1 * g.ONE) 3) from rfl]
    omega
  · show (Rig.ofRat g 1 3).r = 1
    have hrw : (Rig.ofRat g 1 3).r
        = tdiv2 (ceilDiv (1 * g.ONE) 3 - floorDiv (1 * g.ONE) 3) + 1 := rfl
    rw [hrw]
    have hd : ceilDiv (1 * g.ONE) 3 - floorDiv (1 * g.ONE) 3 = 0
        ∨ ceilDiv (1 * g.ONE) 3 - floorDiv (1 * g.ONE) 3 = 1 := by omega
    rcases hd with h0 | h1
    · rw [h0, show tdiv2 0 = 0 from by decide]; norm_num
    · rw [h1, show tdiv2 1 = 0 from by decide]; norm_num

/-- Row 4: the ln2 constant guard, 1 − (1/3)². -/

theorem r277_zz2_row (g : Rig) (hRig : g.ONE = twoPow g.S)
    (hS : (8 : Nat) ≤ g.S) :
    (Rig.sub g (Rig.ofInt g 1)
        (Rig.mul g (Rig.ofRat g 1 3) (Rig.ofRat g 1 3))).m
      > (Rig.sub g (Rig.ofInt g 1)
        (Rig.mul g (Rig.ofRat g 1 3) (Rig.ofRat g 1 3))).r := by
  obtain ⟨hm1, hm3, hr1⟩ := r277_ofRat_third g hRig (by omega)
  have hOne : (0 : Int) < g.ONE := by rw [hRig]; exact twoPow_pos g.S
  have hz0 : 0 ≤ (Rig.ofRat g 1 3).m := by omega
  have hzr0 : 0 ≤ (Rig.ofRat g 1 3).r := by rw [hr1]; omega
  have hzm : 3 * (Rig.ofRat g 1 3).m ≤ g.ONE + 9 := by omega
  have hzr : 6 * (Rig.ofRat g 1 3).r ≤ g.ONE + 36 := by rw [hr1]; omega
  exact r277_zz_guard_of_bounds g (Rig.ofRat g 1 3) hRig (by omega)
    hz0 hzr0 hzm hzr

/-! ## Section H — the remainder rows and the capstone. -/

/-- Row 3: the lnPos remainder ball's midpoint is nonneg at every endpoint —
the walk law, the two div laws, and Row 2's guard, chained. -/

theorem r277_remm_row (g : Rig) (v : Int)
    (hRig : g.ONE = twoPow g.S) (hv : (0 : Int) < v)
    (hfuel : v.natAbs < 2 ^ 63) (hS : (8 : Nat) ≤ g.S) :
    (0 : ℝ) ≤ (((lnPosRemB g v).m : Int) : ℝ) := by
  have hOne : (0 : Int) < g.ONE := by rw [hRig]; exact twoPow_pos g.S
  obtain ⟨hz0, hzm, hzr0, hzr⟩ := r277_z_bounds g v hRig hv hfuel (by omega)
  have hzzg := r277_zzguard_row g v hRig hv hfuel (by omega)
  have hz2m : 0 ≤ (Rig.mul g (lnPosZ g v) (lnPosZ g v)).m :=
    r277_mul_mid_nonneg g (lnPosZ g v) (lnPosZ g v) hRig hz0 hz0
  have hz2r : 2 ≤ (Rig.mul g (lnPosZ g v) (lnPosZ g v)).r :=
    r277_mul_r_pos g (lnPosZ g v) (lnPosZ g v) hRig hzr0 hzr0
  have hwt : 0 ≤ (lnPosWalk g v).1.m :=
    r277_walk_term_mid_nonneg g (Rig.mul g (lnPosZ g v) (lnPosZ g v))
      (fun k => 2 * (k + 1) + 1) (fun _ => false) (lnPosZ g v, lnPosZ g v)
      hRig hz2m hz0 80
  have hwm : 0 ≤ (Rig.mul g (lnPosWalk g v).1
      (Rig.mul g (lnPosZ g v) (lnPosZ g v))).m :=
    r277_mul_mid_nonneg g (lnPosWalk g v).1
      (Rig.mul g (lnPosZ g v) (lnPosZ g v)) hRig hwt hz2m
  have hwr0 : 0 ≤ (lnPosWalk g v).1.r :=
    r277_walk_term_r_nonneg g (Rig.mul g (lnPosZ g v) (lnPosZ g v))
      (fun k => 2 * (k + 1) + 1) (fun _ => false) (lnPosZ g v, lnPosZ g v)
      hRig (by omega) hzr0 80
  have hwr : 2 ≤ (Rig.mul g (lnPosWalk g v).1
      (Rig.mul g (lnPosZ g v) (lnPosZ g v))).r :=
    r277_mul_r_pos g (lnPosWalk g v).1
      (Rig.mul g (lnPosZ g v) (lnPosZ g v)) hRig hwr0 (by omega)
  have hd1 : 0 ≤ (Rig.div g (Rig.mul g (lnPosWalk g v).1
      (Rig.mul g (lnPosZ g v) (lnPosZ g v))) (Rig.ofInt g 163)).m :=
    r277_div_mid_nonneg g _ _ hRig hwm (by omega)
      (by rw [r277_ofInt_r g 163])
      (by rw [r277_ofInt_m g 163, r277_ofInt_r g 163]; omega)
  have hd1r : 0 ≤ (Rig.div g (Rig.mul g (lnPosWalk g v).1
      (Rig.mul g (lnPosZ g v) (lnPosZ g v))) (Rig.ofInt g 163)).r :=
    r277_div_r_nonneg g _ _ hRig (by rw [r277_ofInt_r g 163])
      (by rw [r277_ofInt_m g 163, r277_ofInt_r g 163]; omega)
  have hsubr : 0 ≤ (Rig.sub g (Rig.ofInt g 1)
      (Rig.mul g (lnPosZ g v) (lnPosZ g v))).r := by
    rw [r277_sub_r, r277_ofInt_r]
    omega
  have hd2 : 0 ≤ (Rig.div g (Rig.div g (Rig.mul g (lnPosWalk g v).1
      (Rig.mul g (lnPosZ g v) (lnPosZ g v))) (Rig.ofInt g 163))
      (Rig.sub g (Rig.ofInt g 1)
        (Rig.mul g (lnPosZ g v) (lnPosZ g v)))).m :=
    r277_div_mid_nonneg g _ _ hRig hd1 hd1r hsubr hzzg
  have hshape : (lnPosRemB g v).m
      = (Rig.div g (Rig.div g (Rig.mul g (lnPosWalk g v).1
          (Rig.mul g (lnPosZ g v) (lnPosZ g v))) (Rig.ofInt g 163))
        (Rig.sub g (Rig.ofInt g 1)
          (Rig.mul g (lnPosZ g v) (lnPosZ g v)))).m
      + (Rig.div g (Rig.div g (Rig.mul g (lnPosWalk g v).1
          (Rig.mul g (lnPosZ g v) (lnPosZ g v))) (Rig.ofInt g 163))
        (Rig.sub g (Rig.ofInt g 1)
          (Rig.mul g (lnPosZ g v) (lnPosZ g v)))).m := by
    unfold lnPosRemB
    rw [r277_add_m]
  have hint : (0 : Int) ≤ (lnPosRemB g v).m := by
    rw [hshape]
    omega
  exact_mod_cast hint

/-- Row 5: the ln2 constant remainder row — the same chain on z = 1/3. -/

theorem r277_rem2_row (g : Rig) (hRig : g.ONE = twoPow g.S)
    (hS : (8 : Nat) ≤ g.S) :
    (0 : ℝ) ≤ (((ln2RemB g).m : Int) : ℝ) := by
  have hOne : (0 : Int) < g.ONE := by rw [hRig]; exact twoPow_pos g.S
  obtain ⟨hm1, hm3, hr1⟩ := r277_ofRat_third g hRig (by omega)
  have hzz2 := r277_zz2_row g hRig (by omega)
  have hz0 : 0 ≤ (Rig.ofRat g 1 3).m := by omega
  have hzr0 : 0 ≤ (Rig.ofRat g 1 3).r := by rw [hr1]; omega
  have hz2m : 0 ≤ (Rig.mul g (Rig.ofRat g 1 3) (Rig.ofRat g 1 3)).m :=
    r277_mul_mid_nonneg g (Rig.ofRat g 1 3) (Rig.ofRat g 1 3) hRig hz0 hz0
  have hz2r : 2 ≤ (Rig.mul g (Rig.ofRat g 1 3) (Rig.ofRat g 1 3)).r :=
    r277_mul_r_pos g (Rig.ofRat g 1 3) (Rig.ofRat g 1 3) hRig hzr0 hzr0
  have hwt : 0 ≤ (ln2Walk g).1.m :=
    r277_walk_term_mid_nonneg g (Rig.mul g (Rig.ofRat g 1 3) (Rig.ofRat g 1 3))
      (fun k => 2 * (k + 1) + 1) (fun _ => false)
      (Rig.ofRat g 1 3, Rig.ofRat g 1 3) hRig hz2m hz0 80
  have hwm : 0 ≤ (Rig.mul g (ln2Walk g).1
      (Rig.mul g (Rig.ofRat g 1 3) (Rig.ofRat g 1 3))).m :=
    r277_mul_mid_nonneg g (ln2Walk g).1
      (Rig.mul g (Rig.ofRat g 1 3) (Rig.ofRat g 1 3)) hRig hwt hz2m
  have hwr0 : 0 ≤ (ln2Walk g).1.r :=
    r277_walk_term_r_nonneg g (Rig.mul g (Rig.ofRat g 1 3) (Rig.ofRat g 1 3))
      (fun k => 2 * (k + 1) + 1) (fun _ => false)
      (Rig.ofRat g 1 3, Rig.ofRat g 1 3) hRig (by omega) hzr0 80
  have hwr : 2 ≤ (Rig.mul g (ln2Walk g).1
      (Rig.mul g (Rig.ofRat g 1 3) (Rig.ofRat g 1 3))).r :=
    r277_mul_r_pos g (ln2Walk g).1
      (Rig.mul g (Rig.ofRat g 1 3) (Rig.ofRat g 1 3)) hRig hwr0 (by omega)
  have hd1 : 0 ≤ (Rig.div g (Rig.mul g (ln2Walk g).1
      (Rig.mul g (Rig.ofRat g 1 3) (Rig.ofRat g 1 3))) (Rig.ofInt g 163)).m :=
    r277_div_mid_nonneg g _ _ hRig hwm (by omega)
      (by rw [r277_ofInt_r g 163])
      (by rw [r277_ofInt_m g 163, r277_ofInt_r g 163]; omega)
  have hd1r : 0 ≤ (Rig.div g (Rig.mul g (ln2Walk g).1
      (Rig.mul g (Rig.ofRat g 1 3) (Rig.ofRat g 1 3))) (Rig.ofInt g 163)).r :=
    r277_div_r_nonneg g _ _ hRig (by rw [r277_ofInt_r g 163])
      (by rw [r277_ofInt_m g 163, r277_ofInt_r g 163]; omega)
  have hsubr : 0 ≤ (Rig.sub g (Rig.ofInt g 1)
      (Rig.mul g (Rig.ofRat g 1 3) (Rig.ofRat g 1 3))).r := by
    rw [r277_sub_r, r277_ofInt_r g 1]
    omega
  have hd2 : 0 ≤ (Rig.div g (Rig.div g (Rig.mul g (ln2Walk g).1
      (Rig.mul g (Rig.ofRat g 1 3) (Rig.ofRat g 1 3))) (Rig.ofInt g 163))
      (Rig.sub g (Rig.ofInt g 1)
        (Rig.mul g (Rig.ofRat g 1 3) (Rig.ofRat g 1 3)))).m :=
    r277_div_mid_nonneg g _ _ hRig hd1 hd1r hsubr hzz2
  have hshape : (ln2RemB g).m
      = (Rig.div g (Rig.div g (Rig.mul g (ln2Walk g).1
          (Rig.mul g (Rig.ofRat g 1 3) (Rig.ofRat g 1 3))) (Rig.ofInt g 163))
        (Rig.sub g (Rig.ofInt g 1)
          (Rig.mul g (Rig.ofRat g 1 3) (Rig.ofRat g 1 3)))).m
      + (Rig.div g (Rig.div g (Rig.mul g (ln2Walk g).1
          (Rig.mul g (Rig.ofRat g 1 3) (Rig.ofRat g 1 3))) (Rig.ofInt g 163))
        (Rig.sub g (Rig.ofInt g 1)
          (Rig.mul g (Rig.ofRat g 1 3) (Rig.ofRat g 1 3)))).m := by
    unfold ln2RemB
    rw [r277_add_m]
  have hint : (0 : Int) ≤ (ln2RemB g).m := by
    rw [hshape]
    omega
  exact_mod_cast hint

/-! ## Section I — THE CAPSTONE: Rig_log_front_real with the eight machine
rows DERIVED — the log front door in its most irreducible form. The honest
inventory: the rig pin, the positivity row, the real trap, the two fuel
rows, and ONE scale row, 8 ≤ g.S. -/

theorem Rig_log_front_prime (g : Rig) (a : Ball) (x : ℝ)
    (hRig : g.ONE = twoPow g.S) (hS : (8 : Nat) ≤ g.S)
    (hpos : a.r < a.m) (hx : Rig.holdsReal g a x)
    (hfuel_lo : (a.m - a.r).natAbs < 2 ^ 63)
    (hfuel_hi : (a.m + a.r).natAbs < 2 ^ 63) :
    Rig.holdsReal g (Rig.log g a) (Real.log x) := by
  have hvlo : (0 : Int) < a.m - a.r := by omega
  have hr0 : (0 : ℝ) ≤ ((a.r : Int) : ℝ) :=
    le_trans (abs_nonneg _) hx
  have har : (0 : Int) ≤ a.r := by exact_mod_cast hr0
  have hvhi : (0 : Int) < a.m + a.r := by omega
  exact Rig_log_front_real g a x hRig hpos hx hfuel_lo hfuel_hi
    (r277_guard_row g (a.m - a.r) hRig hvlo hfuel_lo (by omega))
    (r277_zzguard_row g (a.m - a.r) hRig hvlo hfuel_lo (by omega))
    (r277_remm_row g (a.m - a.r) hRig hvlo hfuel_lo (by omega))
    (r277_guard_row g (a.m + a.r) hRig hvhi hfuel_hi (by omega))
    (r277_zzguard_row g (a.m + a.r) hRig hvhi hfuel_hi (by omega))
    (r277_remm_row g (a.m + a.r) hRig hvhi hfuel_hi (by omega))
    (r277_zz2_row g hRig (by omega))
    (r277_rem2_row g hRig (by omega))

/-! ## Section J — THE NOTARY: every stone this rung sets down carries only
the three standard axioms. -/

#print axioms r277_floorDiv_nonneg
#print axioms r277_ceilDiv_nonneg
#print axioms r277_divCore_mid_nonneg
#print axioms r277_div_mid_nonneg
#print axioms r277_walk_term_mid_nonneg
#print axioms r277_walk_term_r_nonneg
#print axioms r277_lnPosM_bounds
#print axioms r277_guard_row
#print axioms r277_z_bounds
#print axioms r277_zz_guard_of_bounds
#print axioms r277_zzguard_row
#print axioms r277_ofRat_third
#print axioms r277_zz2_row
#print axioms r277_remm_row
#print axioms r277_rem2_row
#print axioms Rig_log_front_prime

end BallAlg2
