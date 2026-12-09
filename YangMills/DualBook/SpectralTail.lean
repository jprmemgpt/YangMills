/-
R318 - SpectralTail: THE SPECTRAL-TAIL LIFT (the finite-rank principal part
plus a controlled residual tail, feeding the flowed continuum engine).

The border this window discharges (Gemini's green handoff at 132/132, his
receipt naming the door): R317 sealed the finite-rank multi-eigenvalue seam -
but `r317_continuum` is still an ABSTRACT FINITE-RANK spectral engine: its
hypotheses supply the flowing eigenvalues, the converging amplitudes, and the
shared gap. The named next load-bearing door toward the real Hilbert-space
transfer operator is the SPECTRAL-TAIL LIFT: a transfer letter decomposed as

  T(k) = (finite-rank principal part) + (controlled residual tail)
       = r317_Tsum N s a z i k + R k,

the tail an arbitrary channel function bounded by its own constant under the
SAME shared gap,

  ||R k|| <= cR * rho^k   (geometric decay, NO polynomial degree),

exactly the shape an actual transfer operator hands over when its finite-rank
principal part is peeled away. This window takes that door in its most
irreducible form: ZERO new recursion, ZERO new defs beyond the composite sum
itself - the whole lift is three moves, every one first-principles.

THE ABSORPTION LAW (r318_tail_le, the window's constructive heart): because
the polynomial factor is always >= 1,

  cR * rho^k <= cR * (k+1)^smax * rho^k,

the tail rides under the family's own envelope - the unseen part is unseen
NOT because it is absent but because the polynomial gives it free room. The
hypothesis cR >= 0 is LOAD-BEARING (at cR < 0 the absorption dies: a negative
constant times a bigger polynomial is more negative; the preflight's tooth
kills the law exactly there, never on a fantasy bound-violation).

THE COMPOSITE ENVELOPE (r318_env): norm_add_le + r317_env (the sealed stone)
+ the absorption law pool the constants -

  ||Tsum + R k|| <= (C + cR) * ((k+1)^smax) * rho^k,

C = r317_C the pooled per-block amplitude sums, ONE envelope for the whole
composite, the same shared degree smax. Nothing new is proven about the
family; the family's own envelope simply shelters one more rider.

THE COMPOSITE ARRIVAL (r318_arrival): the R315 delta/2 split lifted to the
composite - the family flows to its limit under delta/2 by r317_arrival
(every eigenvalue z_{m,alpha} -> z_{lim,alpha}, every amplitude chain
converging channel by channel, all under the shared gap), the TAIL flows to
its own limit under delta/2 by its own per-depth convergence
(R_m(k) -> R_lim(k)), the two witnesses merge by Nat.max, and delta/2 +
delta/2 = delta closes the cut. The k = 0 honesty is inherited per block;
the tail needs no structural theorem - it is only ever bounded, never
computed, which is precisely the abstract engine's honesty about the part
of a real operator it has not yet been handed.

THE PAYOFF (r318_uv_onecut, r318_continuum): the composite letter satisfies
the sealed engine's priced slots VERBATIM - envelope slot r318_env (flowing
and limit), arrival slot r318_arrival, me = mstar = smax - so ONE kappa-free
cut for every spacing at once (r312_uv_uniform) and the flowed double limit
(r312_continuum) hold at composite scale: the finite-rank principal part
PLUS the controlled tail lands within epsilon of the continuum
infinite-volume sum, uniformly in the depth. R317 EMBEDS in R318 the way R313
embedded in R315 and R315 in R317.

THE BRIDGES BACK (r318_tail0_eq, r318_rank0_eq): the zero-tail composite IS
the R317 family (add_zero), and the rank-0 composite IS the tail alone
(zero_add) - the degenerate semantics pinned, nothing new smuggled past the
sealed engine: with the tail zero the composite is exactly the stone R317
sealed, and with the family empty the composite is exactly the tail the
hypotheses bound.

DISTINCTNESS OF THE EIGENVALUES IS NOT LOAD-BEARING (the standing ruling,
honored again): the envelope and arrival machinery prices atoms, not
eigenvalue coincidences, and the tail is bounded generically - the composite
theorems are honest for coincident eigenvalues too, and no window is burned
proving distinctness. The torus configuration-count identification stays
HELD under R285 (untouched, as every window since R285 has held it).

House rules held, as every window:
1. Exact drop-in for YangMills/DualBook/SpectralTail.lean (this file), wired
   by `import YangMills.DualBook.SpectralTail` in FullComposite (the 133rd
   module), built on `import YangMills.DualBook.MultiEigen` only.
2. Pure symbolic: zero decide, zero sorry, zero heavy sweeps.
3. The norm vocabulary throughout (||-||, norm_add_le, norm_mul_le,
   norm_nonneg, norm_zero) - the envelope and arrival terms are defeq to
   the engine's Complex.abs, so the r312 call sites unify without
   mechanical rewrites (the R313 receipt's one bridge, Monty-verified at
   132/132).
4. R285 torus configuration-count identification HELD (untouched).
5. The preflight ran first (execute-before-author): r318_preflight.cjs -
   the composite recursion against the direct sum, the absorption law (and
   its tooth: the law DIES at cR < 0 - the hypothesis is load-bearing,
   never decoration), the composite envelope (and the degree tooth: the
   family part of the bound DIES at degree smax - 2), the composite
   arrival ladder with the flowed tail (and the margin tooth: the uniform
   margin dies, delta/2-class shares cannot hold a delta * 2^-40 margin),
   the coincident-eigenvalue composite (distinctness not load-bearing,
   verified honest), and both degenerate bridges byte-exact.
6. The 23rd fenced window: compile owed to Monty (python3 build_fast.py),
   NOTHING to GitHub before Papa's verification - his order, standing.
-/
import YangMills.DualBook.MultiEigen

namespace SpectralTail

open ScaleFusion TailDecay TsumBound HeadTail TruncError CutFormula CauchyLimit GeneralVolume UVUniform EnvelopeFamily SpectralFlow MultiBlock MultiEigen

/-! ## Section A - the absorption law (the constructive heart, first principles) -/

/-- THE ABSORPTION LAW: because the polynomial factor is >= 1, the tail
rides under the family's own envelope - cR * rho^k <= cR * P * rho^k for
every P >= 1. The hypothesis cR >= 0 is load-bearing: at cR < 0 the
absorption dies (a negative constant times a bigger polynomial is more
negative). This one law is the whole content of the spectral-tail lift: the
unseen part of the transfer letter is unseen because the polynomial gives
it free room, and the pooled constant (C + cR) shelters it. -/

theorem r318_tail_le (cR : ℝ) (hcR : 0 ≤ cR) (P : ℝ) (hP1 : 1 ≤ P)
    (ρ : ℝ) (hρnn : 0 ≤ ρ) (k : ℕ) :
    cR * ρ ^ k ≤ cR * P * ρ ^ k := by
  have hρk : (0:ℝ) ≤ ρ ^ k := pow_nonneg hρnn k
  have h1 : (1:ℝ) * ρ ^ k ≤ P * ρ ^ k := mul_le_mul_of_nonneg_right hP1 hρk
  calc cR * ρ ^ k = cR * (1 * ρ ^ k) := by ring
    _ ≤ cR * (P * ρ ^ k) := mul_le_mul_of_nonneg_left h1 hcR
    _ = cR * P * ρ ^ k := by ring

/-! ## Section B - the composite envelope (the constants pooled) -/

/-- THE COMPOSITE ENVELOPE: the finite-rank principal part under its derived
envelope (r317_env, the sealed stone) plus the tail under its own geometric
bound, pooled into ONE constant (r317_C + cR) at the shared degree smax -
norm_add_le splits, r317_env pays the family, the absorption law pays the
tail, ring pools. The composite letter satisfies the engine's envelope slot
with NOTHING proven about the family beyond what R317 already sealed. -/

theorem r318_env {ι : Type*} (N : ℕ) (s : ℕ → ℕ)
    (a : ι → ℕ → ℕ → ℕ → ℂ) (z : ι → ℕ → ℂ) (A : ℕ → ℕ → ℕ → ℝ)
    (hAnn : ∀ α i r, 0 ≤ A α i r) (cR : ℝ) (hcR : 0 ≤ cR)
    (ρ : ℝ) (hρnn : 0 ≤ ρ)
    (hz : ∀ κ α, ‖z κ α‖ ≤ ρ) (ha : ∀ κ α i r, ‖a κ α i r‖ ≤ A α i r)
    (R : ι → ℕ → ℂ) (hR : ∀ κ k, ‖R κ k‖ ≤ cR * ρ ^ k)
    (κ : ι) (i : ℕ) (k : ℕ) :
    ‖r317_Tsum N s (a κ) (z κ) i k + R κ k‖
      ≤ (r317_C N s A i + cR) * (((k:ℝ) + 1) ^ r317_smax N s) * ρ ^ k := by
  have h1 := r317_env N s a z A hAnn ρ hρnn hz ha κ i k
  have h2 := hR κ k
  have hP1 : (1:ℝ) ≤ ((k:ℝ) + 1) := by
    have : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
    linarith
  have habs : cR * ρ ^ k
      ≤ cR * (((k:ℝ) + 1) ^ r317_smax N s) * ρ ^ k :=
    r318_tail_le cR hcR (((k:ℝ) + 1) ^ r317_smax N s) (one_le_pow₀ hP1) ρ hρnn k
  calc ‖r317_Tsum N s (a κ) (z κ) i k + R κ k‖
      ≤ ‖r317_Tsum N s (a κ) (z κ) i k‖ + ‖R κ k‖ := norm_add_le _ _
    _ ≤ r317_C N s A i * (((k:ℝ) + 1) ^ r317_smax N s) * ρ ^ k
        + cR * ρ ^ k := add_le_add h1 h2
    _ ≤ r317_C N s A i * (((k:ℝ) + 1) ^ r317_smax N s) * ρ ^ k
        + cR * (((k:ℝ) + 1) ^ r317_smax N s) * ρ ^ k :=
        add_le_add (le_refl _) habs
    _ = (r317_C N s A i + cR) * (((k:ℝ) + 1) ^ r317_smax N s) * ρ ^ k := by ring

/-! ## Section C - the composite arrival (the delta/2 split, lifted) -/

/-- THE COMPOSITE FLOWED ARRIVAL: the family flows to its limit under
delta/2 by r317_arrival (every eigenvalue flowing to its own limit, every
amplitude chain converging channel by channel, all under the shared gap),
the TAIL flows to its own limit under delta/2 by its own per-depth
convergence (R_m(k) -> R_lim(k)), the witnesses merge by Nat.max, and the
halves close the cut. The tail needs no structural theorem - bounded, never
computed, the abstract engine's honesty about the part of a real operator
it has not yet been handed. -/

theorem r318_arrival (N : ℕ) (s : ℕ → ℕ) (hs1 : ∀ α, 1 ≤ s α)
    (a : ℕ → ℕ → ℕ → ℕ → ℂ) (alim : ℕ → ℕ → ℕ → ℂ) (z : ℕ → ℕ → ℂ) (zlim : ℕ → ℂ)
    (A : ℕ → ℕ → ℕ → ℝ) (hAnn : ∀ α i r, 0 ≤ A α i r)
    (ρ : ℝ) (hρnn : 0 ≤ ρ)
    (hzz : ∀ m α, ‖z m α‖ ≤ ρ) (hzl : ∀ α, ‖zlim α‖ ≤ ρ)
    (ha : ∀ m α i r, ‖a m α i r‖ ≤ A α i r)
    (Rt : ℕ → ℕ → ℂ) (Rl : ℕ → ℂ)
    (i : ℕ) (k : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hzconv : ∀ α : ℕ, ∀ ε' : ℝ, 0 < ε' → ∃ Mz : ℕ,
      ∀ m : ℕ, Mz ≤ m → ‖z m α - zlim α‖ < ε')
    (haconv : ∀ α i r : ℕ, ∀ ε' : ℝ, 0 < ε' → ∃ Ma : ℕ,
      ∀ m : ℕ, Ma ≤ m → ‖a m α i r - alim α i r‖ < ε')
    (hRconv : ∀ k : ℕ, ∀ ε' : ℝ, 0 < ε' → ∃ Mr : ℕ,
      ∀ m : ℕ, Mr ≤ m → ‖Rt m k - Rl k‖ < ε') :
    ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m →
      ‖r317_Tsum N s (a m) (z m) i k + Rt m k
        - (r317_Tsum N s alim zlim i k + Rl k)‖ < δ := by
  have h2pos : (0:ℝ) < 2 := by linarith
  have hδ2 : (0:ℝ) < δ / 2 := div_pos hδ h2pos
  obtain ⟨Mf, hMf⟩ := r317_arrival N s hs1 a alim z zlim A hAnn ρ hρnn hzz hzl ha
    i k (δ / 2) hδ2 hzconv haconv
  obtain ⟨Mr, hMr⟩ := hRconv k (δ / 2) hδ2
  refine ⟨Nat.max Mf Mr, fun m hm => ?_⟩
  have hm1 : Mf ≤ m := Nat.le_trans (Nat.le_max_left Mf Mr) hm
  have hm2 : Mr ≤ m := Nat.le_trans (Nat.le_max_right Mf Mr) hm
  have h1 := hMf m hm1
  have h2 := hMr m hm2
  have hreg : r317_Tsum N s (a m) (z m) i k + Rt m k
      - (r317_Tsum N s alim zlim i k + Rl k)
      = (r317_Tsum N s (a m) (z m) i k - r317_Tsum N s alim zlim i k)
        + (Rt m k - Rl k) := by ring
  rw [hreg]
  have hsum := add_lt_add h1 h2
  calc ‖r317_Tsum N s (a m) (z m) i k - r317_Tsum N s alim zlim i k
        + (Rt m k - Rl k)‖
      ≤ ‖r317_Tsum N s (a m) (z m) i k - r317_Tsum N s alim zlim i k‖
        + ‖Rt m k - Rl k‖ := norm_add_le _ _
    _ < δ / 2 + δ / 2 := hsum
    _ = δ := by ring

/-! ## Section D - the instantiations (the engine's slots paid verbatim) -/

/-- THE INSTANTIATED ONE-CUT: the composite letter under its pooled
envelope gets the kappa-free cut - R312's priced hypothesis paid on the
whole composite at once, feeding r312_uv_uniform directly. -/

theorem r318_uv_onecut {ι : Type*} (n N : ℕ) (s : ℕ → ℕ)
    (a : ι → ℕ → ℕ → ℕ → ℂ) (z : ι → ℕ → ℂ) (A : ℕ → ℕ → ℕ → ℝ)
    (hAnn : ∀ α i r, 0 ≤ A α i r) (cR : ℝ) (hcR : 0 ≤ cR)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρlt : ρ < 1)
    (hz : ∀ κ α, ‖z κ α‖ ≤ ρ) (ha : ∀ κ α i r, ‖a κ α i r‖ ≤ A α i r)
    (R : ι → ℕ → ℂ) (hR : ∀ κ k, ‖R κ k‖ ≤ cR * ρ ^ k)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ J : ℕ, ∀ κ : ι, ∀ j : ℕ, J ≤ j →
      |∑' k, r310_g n (fun i k => r317_Tsum N s (a κ) (z κ) i k + R κ k) k
        - ∑' k, r310_book n (fun i k => r317_Tsum N s (a κ) (z κ) i k + R κ k) j k| < ε :=
  r312_uv_uniform n (fun κ i k => r317_Tsum N s (a κ) (z κ) i k + R κ k)
    (fun i => r317_C N s A i + cR) (fun _ => r317_smax N s) ρ hρ0 hρlt
    (fun κ i k _ => r318_env N s a z A hAnn cR hcR ρ (le_of_lt hρ0) hz ha R hR κ i k)
    (r317_smax N s) (fun _ _ => Nat.le_refl _) ε hε

/-- THE SPECTRAL-TAIL FLOWED DOUBLE LIMIT: a ladder of composite letters
over the spacing axis - the finite-rank principal part flowing (every
eigenvalue to its own limit, every amplitude chain converging channel by
channel) AND the residual tail flowing to its own limit per depth, all under
the one shared gap rho < 1 - lands within epsilon of the continuum
infinite-volume sum, uniformly in the depth, feeding r312_continuum
verbatim. The spectral-tail lift is discharged: the engine now accepts any
finite-rank principal part plus a geometrically controlled residual - the
exact handoff shape of a Hilbert-space transfer operator's finite-rank
peel. -/

theorem r318_continuum (n N : ℕ) (s : ℕ → ℕ) (hs1 : ∀ α, 1 ≤ s α)
    (a : ℕ → ℕ → ℕ → ℕ → ℂ) (alim : ℕ → ℕ → ℕ → ℂ) (z : ℕ → ℕ → ℂ) (zlim : ℕ → ℂ)
    (A : ℕ → ℕ → ℕ → ℝ) (hAnn : ∀ α i r, 0 ≤ A α i r)
    (cR : ℝ) (hcR : 0 ≤ cR)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρlt : ρ < 1)
    (hzz : ∀ m α, ‖z m α‖ ≤ ρ) (hzlim : ∀ α, ‖zlim α‖ ≤ ρ)
    (hzconv : ∀ α : ℕ, ∀ ε' : ℝ, 0 < ε' → ∃ Mz : ℕ,
      ∀ m : ℕ, Mz ≤ m → ‖z m α - zlim α‖ < ε')
    (ha : ∀ m α i r, ‖a m α i r‖ ≤ A α i r)
    (halim : ∀ α i r, ‖alim α i r‖ ≤ A α i r)
    (haconv : ∀ α i r : ℕ, ∀ ε' : ℝ, 0 < ε' → ∃ Ma : ℕ,
      ∀ m : ℕ, Ma ≤ m → ‖a m α i r - alim α i r‖ < ε')
    (Rt : ℕ → ℕ → ℂ) (Rl : ℕ → ℂ)
    (hRt : ∀ m k, ‖Rt m k‖ ≤ cR * ρ ^ k)
    (hRl : ∀ k, ‖Rl k‖ ≤ cR * ρ ^ k)
    (hRconv : ∀ k : ℕ, ∀ ε' : ℝ, 0 < ε' → ∃ Mr : ℕ,
      ∀ m : ℕ, Mr ≤ m → ‖Rt m k - Rl k‖ < ε')
    (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, ∃ J : ℕ, ∀ m : ℕ, M ≤ m → ∀ j : ℕ, J ≤ j →
      |∑' k, r310_g n (fun i k => r317_Tsum N s alim zlim i k + Rl k) k
        - ∑' k, r310_book n (fun i k => r317_Tsum N s (a m) (z m) i k + Rt m k) j k| < ε :=
  r312_continuum n (fun m i k => r317_Tsum N s (a m) (z m) i k + Rt m k)
    (fun i k => r317_Tsum N s alim zlim i k + Rl k)
    (fun i => r317_C N s A i + cR) (fun _ => r317_smax N s) ρ hρ0 hρlt
    (fun m i k _ => r318_env N s a z A hAnn cR hcR ρ (le_of_lt hρ0) hzz ha Rt hRt m i k)
    (fun i k _ => r318_env N s (fun _ α i r => alim α i r) (fun _ α => zlim α) A hAnn cR hcR ρ
      (le_of_lt hρ0) (fun _ α => hzlim α) (fun _ α i r => halim α i r)
      (fun _ k => Rl k) (fun _ k => hRl k) 0 i k)
    (r317_smax N s) (fun _ _ => Nat.le_refl _)
    (fun i k _ δ hδ =>
      r318_arrival N s hs1 a alim z zlim A hAnn ρ (le_of_lt hρ0) hzz hzlim ha Rt Rl
        i k δ hδ hzconv haconv hRconv)
    ε hε

/-! ## Section E - the bridges back (the degenerate semantics pinned) -/

/-- THE ZERO-TAIL BRIDGE: the composite with the tail identically zero IS
the R317 family - the sealed stone embeds, nothing new is smuggled past
it. -/

theorem r318_tail0_eq (N : ℕ) (s : ℕ → ℕ) (a : ℕ → ℕ → ℕ → ℂ) (z : ℕ → ℂ) (i k : ℕ) :
    r317_Tsum N s a z i k + (0:ℂ) = r317_Tsum N s a z i k := add_zero _

/-- THE RANK-0 BRIDGE: the composite with an empty family IS the tail alone
- the degenerate semantics pinned on the other side: with no principal
part, everything the hypotheses bound is the tail. -/

theorem r318_rank0_eq (s : ℕ → ℕ) (a : ℕ → ℕ → ℕ → ℂ) (z : ℕ → ℂ) (R : ℕ → ℂ)
    (i k : ℕ) :
    r317_Tsum 0 s a z i k + R k = R k := by
  rw [r317_Tsum_zero, zero_add]

/-! ## The notary -/

#print axioms r318_tail_le
#print axioms r318_env
#print axioms r318_arrival
#print axioms r318_uv_onecut
#print axioms r318_continuum
#print axioms r318_tail0_eq
#print axioms r318_rank0_eq

end SpectralTail
