/-
R314 — SpectralFlow: THE FLOWED SPECTRAL PARAMETER (the fixed-z border discharged).

The border this window discharges (R313, the honest border Gemini named at the
handoff): r313_continuum prices the double limit at a FIXED spectral value —
the whole ladder and its continuum book share one z. The named next door was
relaxing exactly that: let the spectral parameter FLOW with the lattice
spacing, z_m → z_lim as a → 0, and prove the arrival and the double limit
survive the flow. This window takes that door in its most irreducible form.

WHERE THE BORDER LIVES (read before authoring, held honest): the UV one-cut
NEVER had it — r313_uv_onecut already serves every spacing its own z κ under
the shared gap, so the flow is free on the UV side by construction. The
border lives only in the CONTINUUM pair: r313_arrival needs z fixed (the
letters at spacing m and the limit letters share z, so the closed forms
cancel it), and r313_continuum inherits the fix. Discharging the border
means proving arrival WITH z flowing — and the flow needs one genuinely new
analytic fact.

THE ONE NEW FACT (the window's irreducible core, r314_spectral_flow): powers
Lipschitz under one shared gap: if ‖z‖ ≤ ρ and ‖y‖ ≤ ρ then

  ‖z^(k+1) - y^(k+1)‖ ≤ ((k+1)) · ρ^k · ‖z - y‖,

the geometric-sum factorization priced as an induction: the step
z^(k+2) - y^(k+2) = z·(z^(k+1) - y^(k+1)) + (z - y)·y^(k+1) pays ρ for the
carried half and one ρ^(k+1) for the born half, and (k+1)+1 = k+2 closes.
The (k+1) is SHARP (the preflight walks the ratio to 1 as z → y): the
polynomial factor is the flow's own degree, the same me = 1 the envelope
already prices — nothing new is smuggled past the envelope, the flow pays
the envelope's own rate.

THE FLOWED ARRIVAL (r314_arrival): amplitudes converging (w m i → wlim i,
u m i → ulim i) AND the spectral value converging (z m → zlim) lift to
letter arrival through the closed form, split as

  L_m(k) - L∞(k) = (z_m^k - z∞^k)·(w_m + k·u_m) + z∞^k·((w_m - w∞) + k·(u_m - u∞)),

the first factor priced by the flow lemma against the amplitude budget
(r314_amp_bound: ‖w + k·u‖ ≤ (W+U)·(k+1), the envelope's own constant
reappearing at the arrival), the second by the triangle exactly as R313 did.
Three convergence tolerances at δ/(3·(c_j+1)) close through r314_budget3 —
the ε/3 budget, same division-free architecture as R313's ε/4 (scale by the
positive denominator, cancel with div_mul_cancel₀, never fight division
lemmas). The k = 0 case is flow-blind (L(0) = w for every z) and honest.

THE FLOWED DOUBLE LIMIT (r314_continuum): the payoff theorem, feeding
r312_continuum verbatim — the ladder's letters now carry z m, the limit
letters carry zlim, the envelope is r313_env's own (it was ALWAYS κ-indexed
in z: the shared gap ρ is all it ever demanded, and the flow keeps it), and
the arrival slot is fed by r314_arrival. Gemini's border is discharged: the
spectral parameter flows with the lattice spacing, and the double limit
still lands within ε of the continuum infinite-volume sum, uniformly in
the depth.

House rules held, as every window:
1. Exact drop-in for YangMills/DualBook/SpectralFlow.lean (this file),
   wired by `import YangMills.DualBook.SpectralFlow` in FullComposite.
2. Pure symbolic: zero decide, zero sorry, zero heavy sweeps.
3. The norm vocabulary throughout (‖·‖, norm_add_le, norm_mul_le,
   norm_nonneg, norm_one, norm_zero) — the envelope and arrival terms are
   defeq to the engine's Complex.abs, so the r312 call sites unify without
   mechanical rewrites (the R313 receipt's one bridge, Monty-verified).
4. R285 torus configuration-count identification HELD (untouched).
5. The preflight ran first (execute-before-author): r314_preflight.cjs,
   ALL CHECKS PASSED (P0–P8, exact rationals) — the flow bound on a grid,
   the sharpness walk of the (k+1) factor, BOTH refutation teeth (no
   z-convergence → no arrival; the shared gap → the flow lemma's own
   falsity outside it), the k = 0 blindness, the flowed arrival ladder,
   the (m, j) continuum grid on the flowed family, the ε/3 budget
   arithmetic, and the amplitude budget.
-/
import YangMills.DualBook.EnvelopeFamily

namespace SpectralFlow

open ScaleFusion TailDecay TsumBound HeadTail TruncError CutFormula CauchyLimit GeneralVolume UVUniform EnvelopeFamily

/-! ## Section A — the ε/3 budget (division-free at the finish) -/

/-- THE ε/3 BUDGET: three atoms under δ/(3·(c_j+1)) land their weighted sum
under δ — closed by scaling with the positive denominators and cancelling
with div_mul_cancel₀, exactly the 4x-scaled architecture of R313 with three
atoms instead of two. No division lemma fought anywhere. -/

theorem r314_budget3 {c1 c2 c3 x y v δ : ℝ}
    (hn1 : 0 ≤ c1) (hn2 : 0 ≤ c2) (hn3 : 0 ≤ c3) (hδ : 0 < δ)
    (hx : x < δ / (3 * (c1 + 1))) (hy : y < δ / (3 * (c2 + 1)))
    (hv : v < δ / (3 * (c3 + 1))) :
    c1 * x + c2 * y + c3 * v < δ := by
  have hB1 : (0:ℝ) < 3 * (c1 + 1) := by positivity
  have hB2 : (0:ℝ) < 3 * (c2 + 1) := by positivity
  have hB3 : (0:ℝ) < 3 * (c3 + 1) := by positivity
  have h1 : c1 * x ≤ c1 * (δ / (3 * (c1 + 1))) := mul_le_mul_of_nonneg_left hx.le hn1
  have h1' : c1 * (δ / (3 * (c1 + 1))) < δ / 3 := by
    rw [← mul_div_assoc, div_lt_div_iff₀ hB1 (by norm_num : (0:ℝ) < 3)]
    nlinarith
  have h2 : c2 * y ≤ c2 * (δ / (3 * (c2 + 1))) := mul_le_mul_of_nonneg_left hy.le hn2
  have h2' : c2 * (δ / (3 * (c2 + 1))) < δ / 3 := by
    rw [← mul_div_assoc, div_lt_div_iff₀ hB2 (by norm_num : (0:ℝ) < 3)]
    nlinarith
  have h3 : c3 * v ≤ c3 * (δ / (3 * (c3 + 1))) := mul_le_mul_of_nonneg_left hv.le hn3
  have h3' : c3 * (δ / (3 * (c3 + 1))) < δ / 3 := by
    rw [← mul_div_assoc, div_lt_div_iff₀ hB3 (by norm_num : (0:ℝ) < 3)]
    nlinarith
  linarith

/-! ## Section B — the cast helper and the amplitude budget -/

/-- The natural cast's norm sits under the real cast — first principles,
induction on k, zero new names beyond the norm vocabulary. -/

theorem r314_natCast_le (k : ℕ) : ‖(k : ℂ)‖ ≤ (k : ℝ) := by
  induction k with
  | zero =>
      have h0 : ((0 : ℕ) : ℂ) = 0 := Nat.cast_zero
      have h0' : ((0 : ℕ) : ℝ) = 0 := Nat.cast_zero
      rw [h0, h0', norm_zero]
  | succ k ih =>
      have hs : ((k + 1 : ℕ) : ℂ) = (k : ℂ) + 1 := Nat.cast_succ k
      have hs' : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := Nat.cast_succ k
      rw [hs, hs']
      have h1 : ‖(k : ℂ) + 1‖ ≤ ‖(k : ℂ)‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      have h2 : ‖(1 : ℂ)‖ = 1 := norm_one
      rw [h2] at h1
      linarith

/-- THE AMPLITUDE BUDGET: a letter's polynomial shadow under the κ-FREE
amplitude bounds sits inside the envelope's own constant — (W+U)·(k+1),
the same C and me the derived envelope already priced. The flow's first
factor is priced against exactly this: nothing new is smuggled in. -/

theorem r314_amp_bound (w u : ℂ) (W U : ℝ) (hW : 0 ≤ W) (hU : 0 ≤ U)
    (hw : ‖w‖ ≤ W) (hu : ‖u‖ ≤ U) (k : ℕ) :
    ‖w + (k : ℂ) * u‖ ≤ (W + U) * ((k : ℝ) + 1) := by
  have h1 : ‖w + (k : ℂ) * u‖ ≤ ‖w‖ + ‖(k : ℂ) * u‖ := norm_add_le _ _
  have h2 : ‖(k : ℂ) * u‖ ≤ ‖(k : ℂ)‖ * ‖u‖ := norm_mul_le _ _
  have h3 : ‖w‖ + ‖(k : ℂ) * u‖ ≤ ‖w‖ + ‖(k : ℂ)‖ * ‖u‖ := add_le_add le_rfl h2
  have h4 : ‖(k : ℂ)‖ * ‖u‖ ≤ (k : ℝ) * U :=
    mul_le_mul (r314_natCast_le k) hu (norm_nonneg u) (Nat.cast_nonneg k)
  have h5 : ‖w‖ + ‖(k : ℂ)‖ * ‖u‖ ≤ W + (k : ℝ) * U := by
    have ha' := hw
    have h4' := h4
    linarith
  have h6 : W + (k : ℝ) * U ≤ (W + U) * ((k : ℝ) + 1) := by
    have hk : (0:ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hkw : (0:ℝ) ≤ (k : ℝ) * W := mul_nonneg hk hW
    have hexp : (W + U) * ((k : ℝ) + 1) = W + U + (k : ℝ) * W + (k : ℝ) * U := by ring
    rw [hexp]
    linarith
  exact le_trans (le_trans h1 h3) (le_trans h5 h6)

/-! ## Section C — the one new analytic fact (the flow lemma) -/

/-- THE SPECTRAL FLOW: powers are Lipschitz under one shared gap. If ‖z‖ ≤ ρ
and ‖y‖ ≤ ρ then ‖z^(k+1) - y^(k+1)‖ ≤ ((k+1))·ρ^k·‖z - y‖. The step is the
geometric-sum factorization: z^(k+2) - y^(k+2) = z·(z^(k+1) - y^(k+1)) +
(z - y)·y^(k+1); the carried half pays ρ·((k+1)·ρ^k), the born half pays
ρ^(k+1), and (k+1)+1 = k+2 closes. The (k+1) factor is SHARP — it is the
flow's own polynomial degree, the same me = 1 the envelope prices. -/

theorem r314_spectral_flow (z y : ℂ) (ρ : ℝ) (hρnn : 0 ≤ ρ)
    (hz : ‖z‖ ≤ ρ) (hy : ‖y‖ ≤ ρ) (k : ℕ) :
    ‖z ^ (k + 1) - y ^ (k + 1)‖ ≤ ((k : ℝ) + 1) * ρ ^ k * ‖z - y‖ := by
  induction k with
  | zero =>
      have hz1 : z ^ (0 + 1) = z := by rw [Nat.zero_add, pow_one]
      have hy1 : y ^ (0 + 1) = y := by rw [Nat.zero_add, pow_one]
      have hρ : ρ ^ (0 : ℕ) = 1 := pow_zero ρ
      have hc : (((0 : ℕ) : ℝ) + 1) = 1 := by rw [Nat.cast_zero]; norm_num
      rw [hz1, hy1, hρ, hc]
      norm_num
  | succ k ih =>
      have hdnn : 0 ≤ ‖z - y‖ := norm_nonneg _
      have hsplit : z ^ (k + 1 + 1) - y ^ (k + 1 + 1)
          = z * (z ^ (k + 1) - y ^ (k + 1)) + (z - y) * y ^ (k + 1) := by
        rw [pow_succ z (k + 1), pow_succ y (k + 1)]
        ring
      have hp1 : ‖z * (z ^ (k + 1) - y ^ (k + 1))‖
          ≤ ρ * (((k : ℝ) + 1) * ρ ^ k * ‖z - y‖) := by
        have e1 := norm_mul_le z (z ^ (k + 1) - y ^ (k + 1))
        have e2 : ‖z‖ * ‖z ^ (k + 1) - y ^ (k + 1)‖
            ≤ ρ * (((k : ℝ) + 1) * ρ ^ k * ‖z - y‖) :=
          mul_le_mul hz ih (norm_nonneg _) hρnn
        exact le_trans e1 e2
      have hyk : ‖y ^ (k + 1)‖ ≤ ρ ^ (k + 1) :=
        le_trans (r313_abs_pow_le y (k + 1)) (r313_pow_le ‖y‖ ρ (norm_nonneg y) hy (k + 1))
      have hp2 : ‖(z - y) * y ^ (k + 1)‖ ≤ ‖z - y‖ * ρ ^ (k + 1) := by
        have e1 := norm_mul_le (z - y) (y ^ (k + 1))
        exact le_trans e1 (mul_le_mul_of_nonneg_left hyk hdnn)
      rw [hsplit]
      calc ‖z * (z ^ (k + 1) - y ^ (k + 1)) + (z - y) * y ^ (k + 1)‖
          ≤ ‖z * (z ^ (k + 1) - y ^ (k + 1))‖ + ‖(z - y) * y ^ (k + 1)‖ :=
              norm_add_le _ _
        _ ≤ ρ * (((k : ℝ) + 1) * ρ ^ k * ‖z - y‖) + ‖z - y‖ * ρ ^ (k + 1) :=
              add_le_add hp1 hp2
        _ = (((k + 1 : ℕ) : ℝ) + 1) * ρ ^ (k + 1) * ‖z - y‖ := by
              rw [Nat.cast_succ, pow_succ]
              ring

/-! ## Section D — the flowed arrival (the fixed-z border discharged) -/

/-- THE FLOWED ARRIVAL: amplitudes converging AND the spectral value
converging, every spectral value under the shared gap, lift to letter
arrival. The split is the closed form's own algebra:
L_m(k) - L∞(k) = (z_m^k - z∞^k)·(w_m + k·u_m) + z∞^k·((w_m - w∞) + k·(u_m - u∞));
the first factor pays the flow lemma against the amplitude budget, the
second pays the triangle exactly as R313 did, and the three tolerances at
δ/(3·(c_j+1)) close through the ε/3 budget. The k = 0 case is flow-blind
(L(0) = w for every z) and stated honestly. The amplitude bounds W, U are
the envelope's own κ-FREE constants — the arrival pays with the envelope's
money, never new money. -/

theorem r314_arrival (w u : ℕ → ℕ → ℂ) (wlim ulim : ℕ → ℂ) (z : ℕ → ℂ) (zlim : ℂ)
    (W U : ℕ → ℝ) (hWnn : ∀ i, 0 ≤ W i) (hUnn : ∀ i, 0 ≤ U i)
    (ρ : ℝ) (hρnn : 0 ≤ ρ)
    (hzz : ∀ m, ‖z m‖ ≤ ρ) (hzl : ‖zlim‖ ≤ ρ)
    (hw : ∀ m i, ‖w m i‖ ≤ W i) (hu : ∀ m i, ‖u m i‖ ≤ U i)
    (i k : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hwconv : ∀ ε' : ℝ, 0 < ε' → ∃ Mw : ℕ,
      ∀ m : ℕ, Mw ≤ m → ‖w m i - wlim i‖ < ε')
    (huconv : ∀ ε' : ℝ, 0 < ε' → ∃ Mu : ℕ,
      ∀ m : ℕ, Mu ≤ m → ‖u m i - ulim i‖ < ε')
    (hzconv : ∀ ε' : ℝ, 0 < ε' → ∃ Mz : ℕ,
      ∀ m : ℕ, Mz ≤ m → ‖z m - zlim‖ < ε') :
    ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m →
      ‖r313_L (w m i) (u m i) (z m) k - r313_L (wlim i) (ulim i) zlim k‖ < δ := by
  cases k with
  | zero =>
      simp only [r313_L_zero]
      exact hwconv δ hδ
  | succ k' =>
      have hρk : 0 ≤ ρ ^ k' := pow_nonneg hρnn k'
      have hρk1 : 0 ≤ ρ ^ (k' + 1) := pow_nonneg hρnn (k' + 1)
      have hWU : (0:ℝ) ≤ W i + U i := add_nonneg (hWnn i) (hUnn i)
      have hkR1 : (0:ℝ) ≤ ((k' : ℝ) + 1) := by positivity
      have hkR2 : (0:ℝ) ≤ (((k' + 1 : ℕ) : ℝ) + 1) := by positivity
      have hc1 : (0:ℝ) ≤ ((k' : ℝ) + 1) * ρ ^ k' * (W i + U i) * (((k' + 1 : ℕ) : ℝ) + 1) :=
        mul_nonneg (mul_nonneg (mul_nonneg hkR1 hρk) hWU) hkR2
      have hc2 : (0:ℝ) ≤ ρ ^ (k' + 1) := hρk1
      have hc3 : (0:ℝ) ≤ ρ ^ (k' + 1) * ‖((k' + 1 : ℕ) : ℂ)‖ :=
        mul_nonneg hρk1 (norm_nonneg _)
      have h3pos : (0:ℝ) < 3 := by norm_num
      have hc1a : (0:ℝ) < ((k' : ℝ) + 1) * ρ ^ k' * (W i + U i) * (((k' + 1 : ℕ) : ℝ) + 1) + 1 := by
        linarith
      have hc2a : (0:ℝ) < ρ ^ (k' + 1) + 1 := by linarith
      have hc3a : (0:ℝ) < ρ ^ (k' + 1) * ‖((k' + 1 : ℕ) : ℂ)‖ + 1 := by linarith
      have hB1 : (0:ℝ) < 3 * (((k' : ℝ) + 1) * ρ ^ k' * (W i + U i) * (((k' + 1 : ℕ) : ℝ) + 1) + 1) :=
        mul_pos h3pos hc1a
      have hB2 : (0:ℝ) < 3 * (ρ ^ (k' + 1) + 1) := mul_pos h3pos hc2a
      have hB3 : (0:ℝ) < 3 * (ρ ^ (k' + 1) * ‖((k' + 1 : ℕ) : ℂ)‖ + 1) := mul_pos h3pos hc3a
      have ht1 : (0:ℝ) < δ / (3 * (((k' : ℝ) + 1) * ρ ^ k' * (W i + U i) * (((k' + 1 : ℕ) : ℝ) + 1) + 1)) :=
        div_pos hδ hB1
      have ht2 : (0:ℝ) < δ / (3 * (ρ ^ (k' + 1) + 1)) := div_pos hδ hB2
      have ht3 : (0:ℝ) < δ / (3 * (ρ ^ (k' + 1) * ‖((k' + 1 : ℕ) : ℂ)‖ + 1)) := div_pos hδ hB3
      obtain ⟨Mz, hMz⟩ := hzconv _ ht1
      obtain ⟨Mw, hMw⟩ := hwconv _ ht2
      obtain ⟨Mu, hMu⟩ := huconv _ ht3
      refine ⟨max (max Mz Mw) Mu, fun m hm => ?_⟩
      have hmz : Mz ≤ m :=
        Nat.le_trans (Nat.le_trans (Nat.le_max_left Mz Mw) (Nat.le_max_left (max Mz Mw) Mu)) hm
      have hmw : Mw ≤ m :=
        Nat.le_trans (Nat.le_trans (Nat.le_max_right Mz Mw) (Nat.le_max_left (max Mz Mw) Mu)) hm
      have hmu : Mu ≤ m := Nat.le_trans (Nat.le_max_right (max Mz Mw) Mu) hm
      have h1 : ‖z m - zlim‖
          < δ / (3 * (((k' : ℝ) + 1) * ρ ^ k' * (W i + U i) * (((k' + 1 : ℕ) : ℝ) + 1) + 1)) :=
        hMz m hmz
      have h2 : ‖w m i - wlim i‖ < δ / (3 * (ρ ^ (k' + 1) + 1)) := hMw m hmw
      have h3 : ‖u m i - ulim i‖
          < δ / (3 * (ρ ^ (k' + 1) * ‖((k' + 1 : ℕ) : ℂ)‖ + 1)) := hMu m hmu
      have hdiff : r313_L (w m i) (u m i) (z m) (k' + 1) - r313_L (wlim i) (ulim i) zlim (k' + 1)
          = (z m ^ (k' + 1) - zlim ^ (k' + 1)) * (w m i + ((k' + 1 : ℕ) : ℂ) * u m i)
            + zlim ^ (k' + 1) * ((w m i - wlim i) + ((k' + 1 : ℕ) : ℂ) * (u m i - ulim i)) := by
        rw [r313_closed, r313_closed]
        ring
      have hemp1 : ‖w m i + ((k' + 1 : ℕ) : ℂ) * u m i‖
          ≤ (W i + U i) * (((k' + 1 : ℕ) : ℝ) + 1) :=
        r314_amp_bound (w m i) (u m i) (W i) (U i) (hWnn i) (hUnn i) (hw m i) (hu m i) (k' + 1)
      have hflow := r314_spectral_flow (z m) zlim ρ hρnn (hzz m) hzl k'
      have hzl_pow : ‖zlim ^ (k' + 1)‖ ≤ ρ ^ (k' + 1) :=
        le_trans (r313_abs_pow_le zlim (k' + 1))
          (r313_pow_le ‖zlim‖ ρ (norm_nonneg zlim) hzl (k' + 1))
      have htri2 : ‖(w m i - wlim i) + ((k' + 1 : ℕ) : ℂ) * (u m i - ulim i)‖
          ≤ ‖w m i - wlim i‖ + ‖((k' + 1 : ℕ) : ℂ)‖ * ‖u m i - ulim i‖ :=
        le_trans (norm_add_le (w m i - wlim i) (((k' + 1 : ℕ) : ℂ) * (u m i - ulim i)))
          (add_le_add le_rfl (norm_mul_le ((k' + 1 : ℕ) : ℂ) (u m i - ulim i)))
      rw [hdiff]
      calc ‖(z m ^ (k' + 1) - zlim ^ (k' + 1)) * (w m i + ((k' + 1 : ℕ) : ℂ) * u m i)
            + zlim ^ (k' + 1) * ((w m i - wlim i) + ((k' + 1 : ℕ) : ℂ) * (u m i - ulim i))‖
          ≤ ‖(z m ^ (k' + 1) - zlim ^ (k' + 1)) * (w m i + ((k' + 1 : ℕ) : ℂ) * u m i)‖
              + ‖zlim ^ (k' + 1) * ((w m i - wlim i) + ((k' + 1 : ℕ) : ℂ) * (u m i - ulim i))‖ :=
              norm_add_le _ _
        _ ≤ ‖z m ^ (k' + 1) - zlim ^ (k' + 1)‖ * ‖w m i + ((k' + 1 : ℕ) : ℂ) * u m i‖
              + ‖zlim ^ (k' + 1)‖ * ‖(w m i - wlim i) + ((k' + 1 : ℕ) : ℂ) * (u m i - ulim i)‖ :=
              add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ ≤ ((k' : ℝ) + 1) * ρ ^ k' * ‖z m - zlim‖ * ((W i + U i) * (((k' + 1 : ℕ) : ℝ) + 1))
              + ρ ^ (k' + 1) * (‖w m i - wlim i‖ + ‖((k' + 1 : ℕ) : ℂ)‖ * ‖u m i - ulim i‖) := by
                have e1 := mul_le_mul hflow hemp1
                  (norm_nonneg (w m i + ((k' + 1 : ℕ) : ℂ) * u m i))
                  (by positivity)
                have e3 := le_trans
                  (mul_le_mul_of_nonneg_right hzl_pow
                    (norm_nonneg ((w m i - wlim i) + ((k' + 1 : ℕ) : ℂ) * (u m i - ulim i))))
                  (mul_le_mul_of_nonneg_left htri2 hρk1)
                exact add_le_add e1 e3
        _ = ((k' : ℝ) + 1) * ρ ^ k' * (W i + U i) * (((k' + 1 : ℕ) : ℝ) + 1) * ‖z m - zlim‖
              + (ρ ^ (k' + 1) * ‖w m i - wlim i‖
              + ρ ^ (k' + 1) * ‖((k' + 1 : ℕ) : ℂ)‖ * ‖u m i - ulim i‖) := by ring
        _ < δ := by
                have hbud := r314_budget3 hc1 hc2 hc3 hδ h1 h2 h3
                linarith

/-! ## Section E — the flowed double limit (the payoff) -/

/-- THE FLOWED DOUBLE LIMIT: a ladder of transfer letters over the spacing
axis with the SPECTRAL PARAMETER FLOWING — z m → zlim as the spacing m → ∞,
every spectral value under the shared gap ρ < 1, amplitudes converging to
their continuum values under the κ-FREE bounds — lands within ε of the
continuum infinite-volume sum, uniformly in the depth, feeding r312_continuum
directly. The envelope slot is r313_env's own (it was always κ-indexed in z:
the shared gap is all it ever demanded, and the flow keeps it); the arrival
slot is r314_arrival's. R313's fixed-z border is discharged: the spectral
parameter now flows with the lattice spacing, exactly the relaxation the
handoff named, and the double limit still holds. -/

theorem r314_continuum (n : ℕ) (w u : ℕ → ℕ → ℂ) (wlim ulim : ℕ → ℂ)
    (z : ℕ → ℂ) (zlim : ℂ)
    (W U : ℕ → ℝ) (hWnn : ∀ i, 0 ≤ W i) (hUnn : ∀ i, 0 ≤ U i)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρlt : ρ < 1)
    (hzz : ∀ m, ‖z m‖ ≤ ρ) (hzlim : ‖zlim‖ ≤ ρ)
    (hzconv : ∀ ε' : ℝ, 0 < ε' → ∃ Mz : ℕ,
      ∀ m : ℕ, Mz ≤ m → ‖z m - zlim‖ < ε')
    (hw : ∀ m i, ‖w m i‖ ≤ W i) (hu : ∀ m i, ‖u m i‖ ≤ U i)
    (hwlim : ∀ i, ‖wlim i‖ ≤ W i) (hulim : ∀ i, ‖ulim i‖ ≤ U i)
    (hwconv : ∀ i : ℕ, ∀ ε' : ℝ, 0 < ε' → ∃ Mw : ℕ,
      ∀ m : ℕ, Mw ≤ m → ‖w m i - wlim i‖ < ε')
    (huconv : ∀ i : ℕ, ∀ ε' : ℝ, 0 < ε' → ∃ Mu : ℕ,
      ∀ m : ℕ, Mu ≤ m → ‖u m i - ulim i‖ < ε')
    (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, ∃ J : ℕ, ∀ m : ℕ, M ≤ m → ∀ j : ℕ, J ≤ j →
      |∑' k, r310_g n (fun i k => r313_L (wlim i) (ulim i) zlim k) k
        - ∑' k, r310_book n (fun i k => r313_L (w m i) (u m i) (z m) k) j k| < ε :=
  r312_continuum n (fun m i k => r313_L (w m i) (u m i) (z m) k)
    (fun i k => r313_L (wlim i) (ulim i) zlim k)
    (fun i => W i + U i) (fun _ => 1) ρ hρ0 hρlt
    (fun m i k _ =>
      r313_env w u z W U hWnn hUnn ρ (le_of_lt hρ0) hzz hw hu m i k)
    (fun i k _ =>
      r313_env (fun _ => wlim) (fun _ => ulim) (fun _ => zlim) W U hWnn hUnn ρ (le_of_lt hρ0)
        (fun _ => hzlim) (fun _ => hwlim) (fun _ => hulim) 0 i k)
    1 (fun _ _ => Nat.le_refl 1)
    (fun i k _ δ hδ =>
      r314_arrival w u wlim ulim z zlim W U hWnn hUnn ρ (le_of_lt hρ0) hzz hzlim hw hu
        i k δ hδ (hwconv i) (huconv i) hzconv)
    ε hε

/-! ## The notary -/

#print axioms r314_budget3
#print axioms r314_natCast_le
#print axioms r314_amp_bound
#print axioms r314_spectral_flow
#print axioms r314_arrival
#print axioms r314_continuum

end SpectralFlow
