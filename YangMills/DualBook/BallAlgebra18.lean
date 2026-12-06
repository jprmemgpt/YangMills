/-
R276 — THE LNPOS ADDRESS: THE LOG DOOR'S LAST SUPPOSITION
(BallAlgebra18_R276.lean)

THE RUNG. R275's receipt named the frontier exactly: the log door has
the same shape the exp door had before R275 — Rig.log's road was never
holed (no swap is owed), but the door still SUPPOSES its address. B16's
Rig_log_composite_real retired the analysis hulls (log_ser_hull,
ln2_hull, deployed-green) yet still takes, per endpoint, on faith:
hnorm (the machine-normalized mantissa's ball holds mu),
hpos (0 < mu), hu0, hu1 (u = (mu-1)/(mu+1) inside [0, 1/3]), and
hlog (log(v/2^S) splits into log mu + e * log 2).

THE IRREDUCIBLE FORM. R276 derives the witness. The address is
mu = v / 2^(bitLenI v - 1), the number the machine itself walks to:
bit-length minus one strips the magnitude into [1, 2) (the two-sided
envelope from B16's deployed natBitLenAux_spec, the c-offset law),
the containment at the deployed lnPosM ball is EXACT in the left arm
(the shift's radius is zero when the exponent fits) and one row of
floor law in the right arm (shrI loses at most one unit — the
root-level floorDiv_pos_spec, deployed-green since the first rungs),
and the log split is algebra on the sign of e (Real.log_mul,
Real.log_div, Real.log_one — the ancient names only; log 2^k = k log 2
is a six-line induction, so no series lemma is owed at all).

THE MODULE. Two theorems carry the rung:

  THE ADDRESS — Rig_lnPosAddress: from the fuel row (v.natAbs < 2^63,
  the deployed Int-scale domain; natBitLen's fuel is 64) and
  positivity, the full address bundle is DERIVED: 1 <= mu < 2, the
  containment holdsReal at the deployed lnPosM, 0 < mu,
  0 <= u <= 1/3 (the mu = 1 edge honest: u = 0; the mu-near-2 side
  strict: u < 1/3), and the log split — never supposed, all of it.

  THE CAPSTONE — Rig_log_front_real: the address feeding B16's
  Rig_log_composite_real at the deployed names. The caller gives the
  ball's own trap, the two fuel rows, and the honest machine rows
  (the domain guard, the remainder sign, the shared zz/rem rows);
  the five address suppositions per endpoint are RETIRED — only the
  machine rows remain, exactly the exp-twin class: R274/R275 closed
  the analysis, not the machine.

THE HONEST TABLE. The machine rows kept here are the same class the
exp composite kept at R275: rows about the machine's own arithmetic
(guards, remainder signs), never rows about the world. The analysis
is fully derived; the machine is fully named.

THE RISKS, NAMED FOR THE RUN CARD (Monty verifies):
R1 — the lnPosM unfold: `simp only [lnPosM]` zeta-reduces the lets;
  if the split balks, the fallback is B6's explicit-unfold idiom
  (unfold + a `have hM : ... = lnPosM g v := rfl` re-abstraction,
  the deployed lnPos_eq_tailBall pattern).
R2 — Int.toNat_of_nonneg in the mixed Nat/Int address arithmetic: the
  deployed B16 Rig_expAddress idiom (rw + push_cast + omega); if the
  coercion shape differs at the pin, `omega` alone usually closes
  after push_cast.
R3 — field_simp on the mu identities: the deployed B16 scaling-identity
  idiom; every nonzero it needs (twoPow positivity) is in scope as a
  0 < hypothesis, the shape field_sperm picks up.
R4 — nothing else: no series lemma, no new hull, no swap. If R1-R3
  are green the rung is green; a red anywhere else means the deployed
  source drifted under this module's feet.
-/

import Mathlib
import YangMills.DualBook.BallAlgebra17

set_option maxHeartbeats 1000000

namespace BallAlg2

open NormedSpace

/-! ## Section A — the private twoPow cast re-lemmas (B16's copies,
restated here because B16's are private) -/

/-- The twoPow real cast: the Int twin of 2^k is the real 2^k. -/
private theorem twoPow_real' (k : Nat) :
    ((twoPow k : Int) : ℝ) = ((2 ^ k : ℕ) : ℝ) := by
  unfold twoPow
  push_cast
  rfl

/-- The twoPow real positivity. -/
private theorem twoPow_posR' (k : Nat) :
    (0 : ℝ) < ((twoPow k : ℝ)) := by
  exact_mod_cast twoPow_pos k

/-- The twoPow real addition law (twoPow_add, cast to ℝ). -/
private theorem twoPow_addR' (m n : Nat) :
    ((twoPow (m + n) : ℝ)) = ((twoPow m : ℝ)) * ((twoPow n : ℝ)) := by
  exact_mod_cast twoPow_add m n

/-! ## Section B — THE TWO-SIDED BIT ENVELOPE: the address's range
certificate, owed since the address first named its witness -/

/-- The count never runs backwards (B16's private lemma, restated:
natBitLenAux's fuel recursion can only add to the counter). -/
private theorem natBitLenAux_ge' : ∀ (fuel n c : Nat),
    c ≤ natBitLenAux n c fuel := by
  intro fuel
  induction fuel with
  | zero => intro n c; rfl
  | succ f ih =>
    intro n c
    simp only [natBitLenAux]
    split
    · omega
    · exact Nat.le_trans (Nat.le_succ c) (ih (n / 2) (c + 1))

/-- THE TWO-SIDED ENVELOPE: the deployed natBitLen (c = 1, fuel = 64)
brackets every positive Int-scale value from both sides —
2^(bitLenI v − 1) ≤ v < 2^(bitLenI v) — and the count is at least 1.
The lower side is the address's own range certificate (mu ≥ 1); the
upper side is its ceiling (mu < 2); the count row keeps the witness's
denominator a true subtraction. -/
theorem natBitLen_two (v : Int) (hv : 0 < v) (hfuel : v.natAbs < 2 ^ 63) :
    ((twoPow (bitLenI v - 1) : Int) : ℝ) ≤ ((v : ℝ))
      ∧ ((v : ℝ)) < ((twoPow (bitLenI v) : ℝ))
      ∧ 1 ≤ bitLenI v := by
  have hn1 : (1 : ℕ) ≤ v.natAbs := by
    have := Int.natAbs_pos.mpr (by omega : v ≠ 0)
    omega
  have hnfuel : v.natAbs ≤ 2 ^ (v.natAbs + 1) :=
    le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
      (Nat.pow_le_pow_right (by omega : 0 < 2) (Nat.le_succ _))
  have hbl : bitLenI v = natBitLenAux v.natAbs 1 (v.natAbs + 1) := by
    unfold bitLenI natBitLen
    rw [if_neg (by omega)]
  obtain ⟨hlo, hhi⟩ := natBitLenAux_spec (v.natAbs + 1) v.natAbs 1 hn1 hnfuel
  have hge : 1 ≤ natBitLenAux v.natAbs 1 (v.natAbs + 1) :=
    natBitLenAux_ge' (v.natAbs + 1) v.natAbs 1
  have hbl1 : natBitLenAux v.natAbs 1 (v.natAbs + 1) - 1 + 1
      = natBitLenAux v.natAbs 1 (v.natAbs + 1) := by omega
  rw [hbl1] at hhi
  have hAbsI : ((v.natAbs : ℕ) : Int) = v := by omega
  have hloI : ((2 ^ (natBitLenAux v.natAbs 1 (v.natAbs + 1) - 1) : ℕ) : Int) ≤ v := by
    rw [← hAbsI]
    exact_mod_cast hlo
  have hhiI : v < ((2 ^ (natBitLenAux v.natAbs 1 (v.natAbs + 1)) : ℕ) : Int) := by
    rw [← hAbsI]
    exact_mod_cast hhi
  refine ⟨?_, ?_, ?_⟩
  · rw [hbl]; unfold twoPow; exact_mod_cast hloI
  · rw [hbl]; unfold twoPow; exact_mod_cast hhiI
  · rw [hbl]; omega

/-! ## Section C — log 2^k: the split's only series fact, a six-line
induction on the ancient names (log_mul, log_one) -/

/-- The log of the powers of two, by induction: no series lemma owed,
the split rides this and Real.log_div alone. -/
private theorem log_two_pow (k : ℕ) :
    Real.log (((2 : ℝ) ^ (k : ℕ))) = ((k : ℕ) : ℝ) * Real.log 2 := by
  induction k with
  | zero => rw [pow_zero, Real.log_one]; norm_num
  | succ k ih =>
    rw [pow_succ, Real.log_mul (by norm_num) (by norm_num), ih]
    push_cast
    ring

/-! ## Section D — THE LNPOS ADDRESS: the containment and the split -/

/-- THE CONTAINMENT ROW: the deployed lnPosM ball holds the derived
witness mu = v / 2^(bitLenI v − 1) — EXACT in the left arm (the
machine's shift is the address's own shift, radius zero), one row of
floor law in the right arm (shrI loses at most one unit, the root
floorDiv_pos_spec). -/
private theorem lnPosM_contain (g : Rig) (v : Int)
    (hRig : g.ONE = twoPow g.S)
    (hv : 0 < v) (hfuel : v.natAbs < 2 ^ 63)
    (μ : ℝ) (hμ : μ = ((v : ℝ)) / ((twoPow (bitLenI v - 1) : Int) : ℝ)) :
    Rig.holdsReal g (lnPosM g v) μ := by
  have ⟨hL, hU, hbl1⟩ := natBitLen_two v hv hfuel
  have hPpos : (0 : ℝ) < ((twoPow (bitLenI v - 1) : Int) : ℝ) :=
    twoPow_posR' _
  unfold Rig.holdsReal
  rw [hRig]
  simp only [lnPosM]
  split
  · -- ARM 1 (0 ≤ sh): the shift's radius is zero, the containment exact
    rename_i hsh
    have hto := Int.toNat_of_nonneg hsh
    have hSk : (bitLenI v - 1)
        + ((g.S : Int) - ((bitLenI v : Int) - 1)).toNat = g.S := by
      push_cast
      omega
    have hq : ((twoPow g.S : Int) : ℝ)
        = ((twoPow (bitLenI v - 1) : Int) : ℝ)
          * ((twoPow ((g.S : Int) - ((bitLenI v : Int) - 1)).toNat : Int) : ℝ) := by
      have hE : twoPow g.S
          = twoPow ((bitLenI v - 1)
            + ((g.S : Int) - ((bitLenI v : Int) - 1)).toNat) :=
        congrArg twoPow hSk.symm
      rw [hE, twoPow_add]
      push_cast
      rfl
    have hval : μ * ((twoPow g.S : Int) : ℝ)
        = (((v * twoPow ((g.S : Int) - ((bitLenI v : Int) - 1)).toNat : Int) : ℝ)) := by
      rw [hμ, hq]
      push_cast
      field_simp
    rw [hval]
    norm_num
  · -- ARM 2 (sh < 0): the floor law — shrI loses at most one unit
    rename_i hsh
    have hne : 0 ≤ -((g.S : Int) - ((bitLenI v : Int) - 1)) := by omega
    have hto := Int.toNat_of_nonneg hne
    have hk : g.S
        + (-((g.S : Int) - ((bitLenI v : Int) - 1))).toNat = bitLenI v - 1 := by
      push_cast
      omega
    have hq : ((twoPow (bitLenI v - 1) : Int) : ℝ)
        = ((twoPow g.S : Int) : ℝ)
          * ((twoPow (-((g.S : Int) - ((bitLenI v : Int) - 1))).toNat : Int) : ℝ) := by
      have hE : twoPow (bitLenI v - 1)
          = twoPow (g.S
            + (-((g.S : Int) - ((bitLenI v : Int) - 1))).toNat) :=
        congrArg twoPow hk.symm
      rw [hE, twoPow_add]
      push_cast
      rfl
    have hSpos : (0 : ℝ) < ((twoPow g.S : Int) : ℝ) := twoPow_posR' g.S
    have hQpos : (0 : ℝ)
        < ((twoPow (-((g.S : Int) - ((bitLenI v : Int) - 1))).toNat : Int) : ℝ) :=
      twoPow_posR' _
    have hval : μ * ((twoPow g.S : Int) : ℝ)
        = ((v : ℝ)) / ((twoPow (-((g.S : Int) - ((bitLenI v : Int) - 1))).toNat : Int) : ℝ) := by
      rw [hμ, hq]
      field_simp [hSpos.ne', hQpos.ne']
    have hfd := floorDiv_pos_spec v
      (twoPow (-((g.S : Int) - ((bitLenI v : Int) - 1))).toNat)
      (twoPow_pos _)
    have hle : (((shrI v
          (-((g.S : Int) - ((bitLenI v : Int) - 1))).toNat) : Int) : ℝ)
        ≤ ((v : ℝ)) / ((twoPow (-((g.S : Int) - ((bitLenI v : Int) - 1))).toNat : Int) : ℝ) := by
      rw [shrI, le_div_iff₀ hQpos]
      exact_mod_cast hfd.1
    have hlt : ((v : ℝ)) / ((twoPow (-((g.S : Int) - ((bitLenI v : Int) - 1))).toNat : Int) : ℝ)
        < (((shrI v
          (-((g.S : Int) - ((bitLenI v : Int) - 1))).toNat) : Int) : ℝ) + 1 := by
      rw [shrI, div_lt_iff₀ hQpos]
      have hfd2 : ((v : ℝ))
          < (((floorDiv v (twoPow (-((g.S : Int) - ((bitLenI v : Int) - 1))).toNat) : Int) : ℝ))
            * ((twoPow (-((g.S : Int) - ((bitLenI v : Int) - 1))).toNat : Int) : ℝ)
            + ((twoPow (-((g.S : Int) - ((bitLenI v : Int) - 1))).toNat : Int) : ℝ) := by
        exact_mod_cast hfd.2
      linarith
    rw [hval]
    rw [abs_of_nonneg (by linarith)]
    linarith

/-- THE LOG SPLIT ROW: log(v/2^S) = log mu + e · log 2 at the deployed
lnPosE — algebra on the sign of e, nothing more: the positive side is
log_mul plus the six-line log_two_pow, the negative side is log_div,
the zero side is log_one's arithmetic. -/
private theorem lnPos_log_split (g : Rig) (v : Int)
    (hRig : g.ONE = twoPow g.S)
    (hv : 0 < v) (hfuel : v.natAbs < 2 ^ 63)
    (μ : ℝ) (hμ : μ = ((v : ℝ)) / ((twoPow (bitLenI v - 1) : Int) : ℝ))
    (hμpos : (0 : ℝ) < μ) :
    Real.log (((v : ℝ)) / ((twoPow g.S : Int) : ℝ))
      = Real.log μ + ((lnPosE g v : Int) : ℝ) * Real.log 2 := by
  have ⟨hL, hU, hbl1⟩ := natBitLen_two v hv hfuel
  have hPpos : (0 : ℝ) < ((twoPow (bitLenI v - 1) : Int) : ℝ) :=
    twoPow_posR' _
  by_cases he : (0 : Int) ≤ lnPosE g v
  · -- e ≥ 0: the mantissa window is at or below the scale, k = e
    have hto := Int.toNat_of_nonneg he
    have hk : g.S + (lnPosE g v).toNat = bitLenI v - 1 := by
      unfold lnPosE at hto he ⊢
      omega
    have hq : ((twoPow (bitLenI v - 1) : Int) : ℝ)
        = ((twoPow g.S : Int) : ℝ)
          * ((twoPow (lnPosE g v).toNat : Int) : ℝ) := by
      have hE : twoPow (bitLenI v - 1)
          = twoPow (g.S + (lnPosE g v).toNat) :=
        congrArg twoPow hk.symm
      rw [hE, twoPow_add]
      push_cast
      rfl
    have hSpos : (0 : ℝ) < ((twoPow g.S : Int) : ℝ) := twoPow_posR' g.S
    have hQpos : (0 : ℝ)
        < ((twoPow (lnPosE g v).toNat : Int) : ℝ) :=
      twoPow_posR' _
    have hval : ((v : ℝ)) / ((twoPow g.S : Int) : ℝ)
        = μ * ((twoPow (lnPosE g v).toNat : Int) : ℝ) := by
      rw [hμ, hq]
      field_simp [hSpos.ne', hQpos.ne']
    have h2k : ((twoPow (lnPosE g v).toNat : Int) : ℝ)
        = ((2 : ℝ) ^ ((lnPosE g v).toNat : ℕ)) := by
      rw [twoPow_real']
      push_cast
      rfl
    rw [hval, h2k, Real.log_mul hμpos.ne' (by positivity), log_two_pow]
    have hek : ((lnPosE g v : Int) : ℝ)
        = (((lnPosE g v).toNat : ℕ) : ℝ) := by
      exact_mod_cast hto.symm
    rw [hek]
  · -- e < 0: the scale is above the mantissa window, k = −e
    have he0 : lnPosE g v < 0 := by omega
    have hne : 0 ≤ -(lnPosE g v) := by omega
    have hto := Int.toNat_of_nonneg hne
    have hk : (bitLenI v - 1) + (-(lnPosE g v)).toNat = g.S := by
      unfold lnPosE at hto he0 hne ⊢
      omega
    have hq : ((twoPow g.S : Int) : ℝ)
        = ((twoPow (bitLenI v - 1) : Int) : ℝ)
          * ((twoPow (-(lnPosE g v)).toNat : Int) : ℝ) := by
      have hE : twoPow g.S
          = twoPow ((bitLenI v - 1) + (-(lnPosE g v)).toNat) :=
        congrArg twoPow hk.symm
      rw [hE, twoPow_add]
      push_cast
      rfl
    have hQpos : (0 : ℝ)
        < ((twoPow (-(lnPosE g v)).toNat : Int) : ℝ) :=
      twoPow_posR' _
    have hval : ((v : ℝ)) / ((twoPow g.S : Int) : ℝ)
        = μ / ((twoPow (-(lnPosE g v)).toNat : Int) : ℝ) := by
      rw [hμ, hq]
      field_simp [hPpos.ne', hQpos.ne']
    have h2k : ((twoPow (-(lnPosE g v)).toNat : Int) : ℝ)
        = ((2 : ℝ) ^ ((-(lnPosE g v)).toNat : ℕ)) := by
      rw [twoPow_real']
      push_cast
      rfl
    rw [hval, h2k, Real.log_div hμpos.ne' (by positivity), log_two_pow]
    have hekI : lnPosE g v = -(((-(lnPosE g v)).toNat : ℕ) : Int) := by omega
    have hek : ((lnPosE g v : Int) : ℝ)
        = -(((-(lnPosE g v)).toNat : ℕ) : ℝ) := by
      exact_mod_cast hekI
    rw [hek]
    ring

/-- THE LNPOS ADDRESS: the full bundle, DERIVED — the range
(1 ≤ mu < 2, the two-sided envelope), the containment at the
deployed lnPosM ball, the u-range (0 ≤ u ≤ 1/3, the mu = 1 edge
honest, the mu-near-2 side strict), and the log split at the deployed
lnPosE. The witness is the machine's own mantissa window:
mu = v / 2^(bitLenI v − 1). -/
theorem Rig_lnPosAddress (g : Rig) (v : Int)
    (hRig : g.ONE = twoPow g.S)
    (hv : (0 : Int) < v)
    (hfuel : v.natAbs < 2 ^ 63) :
    ∃ μ : ℝ, (1 : ℝ) ≤ μ ∧ μ < (2 : ℝ)
      ∧ Rig.holdsReal g (lnPosM g v) μ
      ∧ (0 : ℝ) < μ
      ∧ (0 : ℝ) ≤ (μ - 1) / (μ + 1)
      ∧ (μ - 1) / (μ + 1) ≤ 1 / 3
      ∧ Real.log (((v : ℝ)) / ((twoPow g.S : Int) : ℝ))
        = Real.log μ + ((lnPosE g v : Int) : ℝ) * Real.log 2 := by
  have ⟨hL, hU, hbl1⟩ := natBitLen_two v hv hfuel
  have hPpos : (0 : ℝ) < ((twoPow (bitLenI v - 1) : Int) : ℝ) :=
    twoPow_posR' _
  have hμ1 : (1 : ℝ) ≤ ((v : ℝ)) / ((twoPow (bitLenI v - 1) : Int) : ℝ) := by
    rw [le_div_iff₀ hPpos, one_mul]
    exact hL
  have hμ2 : ((v : ℝ)) / ((twoPow (bitLenI v - 1) : Int) : ℝ) < (2 : ℝ) := by
    have h2P : (2 : ℝ) * ((twoPow (bitLenI v - 1) : Int) : ℝ)
        = ((twoPow (bitLenI v) : Int) : ℝ) := by
      have hE : twoPow (bitLenI v)
          = twoPow ((bitLenI v - 1) + 1) :=
        congrArg twoPow (by omega)
      rw [hE, twoPow_addR', twoPow_real', twoPow_real']
      push_cast
      ring
    rw [div_lt_iff₀ hPpos, h2P]
    exact hU
  have hμpos : (0 : ℝ)
      < ((v : ℝ)) / ((twoPow (bitLenI v - 1) : Int) : ℝ) := by
    linarith
  have hu0 : (0 : ℝ)
      ≤ (((v : ℝ)) / ((twoPow (bitLenI v - 1) : Int) : ℝ) - 1)
        / (((v : ℝ)) / ((twoPow (bitLenI v - 1) : Int) : ℝ) + 1) := by
    exact div_nonneg (by linarith) (by linarith)
  have hu1 : (((v : ℝ)) / ((twoPow (bitLenI v - 1) : Int) : ℝ) - 1)
        / (((v : ℝ)) / ((twoPow (bitLenI v - 1) : Int) : ℝ) + 1)
        ≤ 1 / 3 := by
    rw [div_le_div_iff₀ (by linarith : (0 : ℝ)
        < (((v : ℝ)) / ((twoPow (bitLenI v - 1) : Int) : ℝ) + 1))
      (by norm_num : (0 : ℝ) < 3)]
    linarith
  exact ⟨((v : ℝ)) / ((twoPow (bitLenI v - 1) : Int) : ℝ),
    hμ1, hμ2,
    lnPosM_contain g v hRig hv hfuel _ rfl,
    hμpos, hu0, hu1,
    lnPos_log_split g v hRig hv hfuel _ rfl hμpos⟩

/-! ## Section E — THE LOG FRONT COMPOSITE: the address into B16's
door, the suppositions retired, the machine rows kept -/

/-- THE LOG FRONT DOOR, COMPOSED: the derived address feeding B16's
Rig_log_composite_real at the deployed names. Per endpoint the five
analysis rows (hnorm, hpos, hu0, hu1, hlog) are DERIVED by
Rig_lnPosAddress from the fuel row; what remains is exactly the
exp-twin machine inventory — the domain guard and the remainder sign
per endpoint, the shared ln 2 rows — plus the two fuel rows
themselves. The deployed Rig.log is now sound as a composition:
nothing between the caller's honest rows and the machine's own
derived address. -/
theorem Rig_log_front_real (g : Rig) (a : Ball) (x : ℝ)
    (hRig : g.ONE = twoPow g.S)
    (hpos : a.r < a.m)
    (hx : Rig.holdsReal g a x)
    (hfuel_lo : (a.m - a.r).natAbs < 2 ^ 63)
    (hfuel_hi : (a.m + a.r).natAbs < 2 ^ 63)
    (hguard_lo : (Rig.add g (lnPosM g (a.m - a.r)) (Rig.ofInt g 1)).m
      > (Rig.add g (lnPosM g (a.m - a.r)) (Rig.ofInt g 1)).r)
    (hzzguard_lo : (Rig.sub g (Rig.ofInt g 1)
        (Rig.mul g (lnPosZ g (a.m - a.r)) (lnPosZ g (a.m - a.r)))).m
      > (Rig.sub g (Rig.ofInt g 1)
        (Rig.mul g (lnPosZ g (a.m - a.r)) (lnPosZ g (a.m - a.r)))).r)
    (hremm_lo : (0 : ℝ) ≤ (((lnPosRemB g (a.m - a.r)).m : Int) : ℝ))
    (hguard_hi : (Rig.add g (lnPosM g (a.m + a.r)) (Rig.ofInt g 1)).m
      > (Rig.add g (lnPosM g (a.m + a.r)) (Rig.ofInt g 1)).r)
    (hzzguard_hi : (Rig.sub g (Rig.ofInt g 1)
        (Rig.mul g (lnPosZ g (a.m + a.r)) (lnPosZ g (a.m + a.r)))).m
      > (Rig.sub g (Rig.ofInt g 1)
        (Rig.mul g (lnPosZ g (a.m + a.r)) (lnPosZ g (a.m + a.r)))).r)
    (hremm_hi : (0 : ℝ) ≤ (((lnPosRemB g (a.m + a.r)).m : Int) : ℝ))
    (hzz2 : (Rig.sub g (Rig.ofInt g 1)
        (Rig.mul g (Rig.ofRat g 1 3) (Rig.ofRat g 1 3))).m
      > (Rig.sub g (Rig.ofInt g 1)
        (Rig.mul g (Rig.ofRat g 1 3) (Rig.ofRat g 1 3))).r)
    (hrem2 : (0 : ℝ) ≤ (((ln2RemB g).m : Int) : ℝ)) :
    Rig.holdsReal g (Rig.log g a) (Real.log x) := by
  have hr0R : (0 : ℝ) ≤ ((a.r : Int) : ℝ) := le_trans (abs_nonneg _) hx
  have hr0 : (0 : Int) ≤ a.r := by exact_mod_cast hr0R
  have hvlo : (0 : Int) < a.m - a.r := by omega
  have hvhi : (0 : Int) < a.m + a.r := by omega
  obtain ⟨μlo, hge1_lo, hlt2_lo, hnorm_lo, hpos_lo, hu0_lo, hu1_lo, hlog_lo⟩ :=
    Rig_lnPosAddress g (a.m - a.r) hRig hvlo hfuel_lo
  obtain ⟨μhi, hge1_hi, hlt2_hi, hnorm_hi, hpos_hi, hu0_hi, hu1_hi, hlog_hi⟩ :=
    Rig_lnPosAddress g (a.m + a.r) hRig hvhi hfuel_hi
  exact Rig_log_composite_real g a x μlo μhi hRig hpos hx
    hnorm_lo hguard_lo hzzguard_lo hremm_lo hpos_lo hu0_lo hu1_lo hlog_lo
    hnorm_hi hguard_hi hzzguard_hi hremm_hi hpos_hi hu0_hi hu1_hi hlog_hi
    hzz2 hrem2

/-! ## The notary: every theorem above, its axiom debt on the table. -/

#print axioms twoPow_real'
#print axioms twoPow_posR'
#print axioms twoPow_addR'
#print axioms natBitLenAux_ge'
#print axioms natBitLen_two
#print axioms log_two_pow
#print axioms lnPosM_contain
#print axioms lnPos_log_split
#print axioms Rig_lnPosAddress
#print axioms Rig_log_front_real

end BallAlg2
