/-
R313 — EnvelopeFamily: THE CONCRETE FAMILY, the shared envelope DERIVED.

The border this window discharges (R312, honest border #1): the UV one-cut
law and the continuum double limit were sealed with the shared envelope
PRICED AS A HYPOTHESIS. R313 supplies it for a concrete family — the
renormalization-step / transfer-matrix letters — so the Phase 3 engine now
runs end to end on real constructive content.

THE FAMILY. A renormalization step is a letter that refreshes its leading
amplitude while the spectral factor compounds: with a leading weight w, a
refresh ledger u, and a spectral value z, the letter after k steps is

  L(0) = w,   L(k+1) = z * L(k) + u * z^(k+1),

the one-integration (Jordan-block-2) transfer form: each step multiplies by
z and adds one more layer of the ledger at the current spectral depth. The
closed form is the shadow of that ledger:

  L(k) = z^k * (w + k * u)                                   (r313_closed)

the polynomial factor (k+1) IS the refresh ledger made visible — the exact
me-degree the envelope prices.

THE DERIVED ENVELOPE (r313_env). If the spectral values sit under one gap
(|z κ| ≤ ρ for every spacing κ) and the amplitudes sit under κ-FREE bounds
(|w κ i| ≤ W i, |u κ i| ≤ U i), then EVERY spacing shares ONE envelope:

  |L(k)| ≤ (W i + U i) * ((k+1)^1) * ρ^k,

κ-free by construction: C i = W i + U i, me = 1, mstar = 1. The proof is a
direct induction on k — the succ case is one honest chain: the triangle,
the mul-mono pair, and the pure-ℝ key ρ*((W+U)*(k+1)) + ρ*U ≤
ρ*((W+U)*(k+2)), which is U ≤ W+U times ρ^k ≥ 0. No existential, no
hand-waving: the hypothesis R312 priced is now a theorem with a proof.

THE INSTANTIATIONS. r313_uv_onecut feeds the family into r312_uv_uniform
(one shared κ-free cut J for every spacing); r313_continuum feeds it into
r312_continuum (the double limit m → ∞, j → ∞ lands within ε of the
continuum infinite-volume sum, uniformly in the depth), with letterwise
arrival r313_arrival: amplitude convergence w m i → wlim i, u m i → ulim i
lifts to letter arrival L_m(k) → L∞(k) through the closed form, with the
4x-scaled budget lemma r313_budget4 closing the last ε without a single
division lemma (div_mul_cancel₀ only, at the two cancellations).

House rules held, as every window:
1. Exact drop-in for YangMills/DualBook/EnvelopeFamily.lean (this file),
   wired by `import YangMills.DualBook.EnvelopeFamily` in FullComposite.
2. Pure symbolic: zero decide, zero sorry, zero heavy sweeps.
3. The complex absolute value is written in the norm vocabulary
   (‖·‖, norm_add_le, norm_mul_le, norm_nonneg) matching the current
   Mathlib — the envelope terms are defeq to the engine's Complex.abs
   (Complex.norm_eq_abs), so the engine call sites unify without
   mechanical rewrites.
4. R285 torus configuration-count identification HELD (untouched).
5. The preflight ran first (execute-before-author): r313_preflight.cjs,
   ALL CHECKS PASSED (P0-P8, exact rationals) — closed form, envelope,
   tightness walk k/(k+1) → 1, both refutations (κ-dependent amplitude
   and spectral gap), the mirrored-address one-cut grid, arrival, and the
   continuum (m,j) block.
-/
import YangMills.DualBook.UVUniform

namespace EnvelopeFamily

open ScaleFusion TailDecay TsumBound HeadTail TruncError CutFormula CauchyLimit GeneralVolume UVUniform

/-! ## Section A — the family (the renormalization-step letter) -/

/-- THE TRANSFER LETTER: leading weight w, refresh ledger u, spectral value
z. L(0) = w; each step multiplies by z and adds one ledger layer at the
current spectral depth. -/
def r313_L (w u z : ℂ) : ℕ → ℂ
  | 0 => w
  | (k + 1) => z * r313_L w u z k + u * z ^ (k + 1)

theorem r313_L_zero (w u z : ℂ) : r313_L w u z 0 = w := rfl

theorem r313_L_succ (w u z : ℂ) (k : ℕ) :
    r313_L w u z (k + 1) = z * r313_L w u z k + u * z ^ (k + 1) := rfl

/-! ## Section B — the closed form (the ledger made visible) -/

/-- THE CLOSED FORM: the transfer letter is the spectral factor times the
polynomial shadow of the refresh ledger — the fast kernel and the deep
reference in one line. -/
theorem r313_closed (w u z : ℂ) (k : ℕ) :
    r313_L w u z k = z ^ k * (w + (k : ℂ) * u) := by
  induction k with
  | zero =>
      rw [r313_L_zero, pow_zero, one_mul, Nat.cast_zero, zero_mul, add_zero]
  | succ k ih =>
      rw [r313_L_succ, ih, pow_succ, Nat.cast_succ]
      ring

/-! ## Section C — the two real helpers -/

/-- Own power-mono on ℝ (0 ≤ a ≤ b → a^k ≤ b^k), first principles. -/
theorem r313_pow_le (a b : ℝ) (ha : 0 ≤ a) (h : a ≤ b) (k : ℕ) : a ^ k ≤ b ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero]
  | succ k ih =>
      rw [pow_succ, pow_succ]
      exact mul_le_mul ih h ha (pow_nonneg (le_trans ha h) k)

/-- The complex norm of a power sits under the power of the norm —
norm_mul_le by induction, no name-bets. -/
theorem r313_abs_pow_le (z : ℂ) (k : ℕ) : ‖z ^ k‖ ≤ ‖z‖ ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, norm_one]
  | succ k ih =>
      rw [pow_succ, pow_succ]
      exact le_trans (norm_mul_le _ _) (mul_le_mul_of_nonneg_right ih (norm_nonneg z))

/-! ## Section D — the arrival budget (division-free at the finish) -/

/-- THE 4x-SCALED BUDGET: amplitudes under δ/(4(A+1)) and δ/(4(A+1)(c+1))
land their letter within δ — closed with one cancellation per term and
linarith, no division lemmas at the finish. -/
theorem r313_budget4 {A c δ x y : ℝ} (hA : 0 ≤ A) (hc : 0 ≤ c) (hδ : 0 < δ)
    (hx : x < δ / (4 * (A + 1)))
    (hy : y < δ / (4 * (A + 1) * (c + 1))) :
    A * x + A * c * y < δ := by
  have hB1 : (0:ℝ) < 4 * (A + 1) := by positivity
  have hB2 : (0:ℝ) < 4 * (A + 1) * (c + 1) := by positivity
  have h1 : A * x ≤ A * (δ / (4 * (A + 1))) := mul_le_mul_of_nonneg_left hx.le hA
  have h2 : A * (δ / (4 * (A + 1))) < δ / 2 := by
    rw [← mul_div_assoc, div_lt_div_iff₀ hB1 (by norm_num : (0:ℝ) < 2)]
    nlinarith
  have h3 : A * c * y ≤ A * c * (δ / (4 * (A + 1) * (c + 1))) :=
    mul_le_mul_of_nonneg_left hy.le (mul_nonneg hA hc)
  have h4 : A * c * (δ / (4 * (A + 1) * (c + 1))) < δ / 2 := by
    rw [← mul_div_assoc, div_lt_div_iff₀ hB2 (by norm_num : (0:ℝ) < 2)]
    nlinarith [mul_nonneg hA hc]
  linarith

/-! ## Section E — the derived envelope (the priced hypothesis, paid) -/

/-- THE DERIVED ENVELOPE: spectral values under one gap, amplitudes under
κ-FREE bounds, ONE envelope for every spacing — the hypothesis R312 priced,
now a theorem. Direct induction on k; the succ case is triangle, mul-mono
pair, and the pure-ℝ key ρ*((W+U)*(k+1)) + ρ*U ≤ ρ*((W+U)*(k+2)). -/
theorem r313_env {ι : Type*} (w u : ι → ℕ → ℂ) (z : ι → ℂ) (W U : ℕ → ℝ)
    (hWnn : ∀ i, 0 ≤ W i) (hUnn : ∀ i, 0 ≤ U i) (ρ : ℝ) (hρnn : 0 ≤ ρ)
    (hz : ∀ κ, ‖z κ‖ ≤ ρ) (hw : ∀ κ i, ‖w κ i‖ ≤ W i) (hu : ∀ κ i, ‖u κ i‖ ≤ U i)
    (κ : ι) (i : ℕ) (k : ℕ) :
    ‖r313_L (w κ i) (u κ i) (z κ) k‖ ≤ (W i + U i) * (((k : ℝ) + 1) ^ 1) * ρ ^ k := by
  induction k with
  | zero =>
      rw [r313_L_zero]
      simp only [Nat.cast_zero, zero_add, one_pow, pow_zero, mul_one]
      exact le_trans (hw κ i) (by linarith [hUnn i])
  | succ k ih =>
      have hAnn : 0 ≤ ‖z κ‖ := norm_nonneg (z κ)
      have hρk : 0 ≤ ρ ^ k := pow_nonneg hρnn k
      have hknn : (0:ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hk1 : (0:ℝ) ≤ ((k : ℝ) + 1) ^ 1 := by
        rw [pow_one]; linarith
      have hAk : (0:ℝ) ≤ (W i + U i) * (((k : ℝ) + 1) ^ 1) * ρ ^ k :=
        mul_nonneg (mul_nonneg (by linarith [hWnn i, hUnn i]) hk1) hρk
      have hzk : ‖z κ ^ (k + 1)‖ ≤ ρ ^ (k + 1) :=
        le_trans (r313_abs_pow_le (z κ) (k + 1))
          (r313_pow_le ‖z κ‖ ρ hAnn (hz κ) (k + 1))
      calc ‖r313_L (w κ i) (u κ i) (z κ) (k + 1)‖
          = ‖z κ * r313_L (w κ i) (u κ i) (z κ) k
              + u κ i * z κ ^ (k + 1)‖ := by rw [r313_L_succ]
        _ ≤ ‖z κ * r313_L (w κ i) (u κ i) (z κ) k‖
              + ‖u κ i * z κ ^ (k + 1)‖ := norm_add_le _ _
        _ ≤ ‖z κ‖ * ‖r313_L (w κ i) (u κ i) (z κ) k‖
              + ‖u κ i‖ * ‖z κ ^ (k + 1)‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ ≤ ‖z κ‖ * ((W i + U i) * (((k : ℝ) + 1) ^ 1) * ρ ^ k)
              + U i * ρ ^ (k + 1) := by
                have e1 := mul_le_mul_of_nonneg_left ih hAnn
                have e3 := mul_le_mul (hu κ i) hzk (norm_nonneg _) (hUnn i)
                exact add_le_add e1 e3
        _ ≤ ρ * ((W i + U i) * (((k : ℝ) + 1) ^ 1) * ρ ^ k)
              + U i * ρ ^ (k + 1) := by
                have e2 := mul_le_mul_of_nonneg_right (hz κ) hAk
                exact add_le_add e2 le_rfl
        _ ≤ (W i + U i) * ((((k + 1 : ℕ) : ℝ) + 1) ^ 1) * ρ ^ (k + 1) := by
                -- expand every ^1 first, then the succ powers: deterministic order
                have hkc : (((k + 1 : ℕ) : ℝ) + 1) = (((k : ℕ) : ℝ) + 1) + 1 := by
                  rw [Nat.cast_succ]
                have hAexp : ((k : ℝ) + 1) ^ 1 = (k : ℝ) + 1 := pow_one _
                have hBexp : ((((k : ℕ) : ℝ) + 1) + 1) ^ 1 = (((k : ℕ) : ℝ) + 1) + 1 :=
                  pow_one _
                rw [hAexp, hkc, hBexp]
                have hl : ρ * ((W i + U i) * ((k : ℝ) + 1) * ρ ^ k) + U i * ρ ^ (k + 1)
                    = (ρ * ((W i + U i) * ((k : ℝ) + 1)) + ρ * U i) * ρ ^ k := by
                  rw [pow_succ]; ring
                have hr : (W i + U i) * (((k : ℝ) + 1) + 1) * ρ ^ (k + 1)
                    = ρ * ((W i + U i) * (((k : ℝ) + 1) + 1)) * ρ ^ k := by
                  rw [pow_succ]; ring
                have hkey : ρ * ((W i + U i) * ((k : ℝ) + 1)) + ρ * U i
                    ≤ ρ * ((W i + U i) * (((k : ℝ) + 1) + 1)) := by
                  have hUle : U i ≤ W i + U i := by linarith [hWnn i]
                  have hρU : ρ * U i ≤ ρ * (W i + U i) :=
                    mul_le_mul_of_nonneg_left hUle hρnn
                  have hexp : ρ * ((W i + U i) * (((k : ℝ) + 1) + 1))
                      = ρ * ((W i + U i) * ((k : ℝ) + 1)) + ρ * (W i + U i) := by
                    ring
                  rw [hexp]; linarith
                rw [hl, hr]
                exact mul_le_mul_of_nonneg_right hkey hρk

/-! ## Section F — arrival (amplitude convergence lifts to the letter) -/

/-- LETTERWISE ARRIVAL: if the leading weights and the refresh ledgers
converge to their continuum values, the letters arrive — through the closed
form, with the 4x-scaled budget closing the last ε. -/
theorem r313_arrival (z : ℂ) (w : ℕ → ℕ → ℂ) (u : ℕ → ℕ → ℂ)
    (wlim : ℕ → ℂ) (ulim : ℕ → ℂ) (i k : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hw : ∀ ε' : ℝ, 0 < ε' → ∃ Mw : ℕ,
      ∀ m : ℕ, Mw ≤ m → ‖w m i - wlim i‖ < ε')
    (hu : ∀ ε' : ℝ, 0 < ε' → ∃ Mu : ℕ,
      ∀ m : ℕ, Mu ≤ m → ‖u m i - ulim i‖ < ε') :
    ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m →
      ‖r313_L (w m i) (u m i) z k - r313_L (wlim i) (ulim i) z k‖ < δ := by
  have hAnn : 0 ≤ ‖z ^ k‖ := norm_nonneg _
  have hcnn : 0 ≤ ‖(k : ℂ)‖ := norm_nonneg _
  have h4pos : (0:ℝ) < 4 := by norm_num
  have hA1 : (0:ℝ) < ‖z ^ k‖ + 1 := by linarith
  have hc1 : (0:ℝ) < ‖(k : ℂ)‖ + 1 := by linarith
  have hB1 : (0:ℝ) < 4 * (‖z ^ k‖ + 1) := mul_pos h4pos hA1
  have hB2 : (0:ℝ) < 4 * (‖z ^ k‖ + 1) * (‖(k : ℂ)‖ + 1) := mul_pos hB1 hc1
  have ht1 : (0:ℝ) < δ / (4 * (‖z ^ k‖ + 1)) := div_pos hδ hB1
  have ht2 : (0:ℝ) < δ / (4 * (‖z ^ k‖ + 1) * (‖(k : ℂ)‖ + 1)) := div_pos hδ hB2
  obtain ⟨Mw, hMw⟩ := hw _ ht1
  obtain ⟨Mu, hMu⟩ := hu _ ht2
  refine ⟨max Mw Mu, fun m hm => ?_⟩
  have hwm : Mw ≤ m := Nat.le_trans (Nat.le_max_left Mw Mu) hm
  have hum : Mu ≤ m := Nat.le_trans (Nat.le_max_right Mw Mu) hm
  have h1 : ‖w m i - wlim i‖ < δ / (4 * (‖z ^ k‖ + 1)) := hMw m hwm
  have h2 : ‖u m i - ulim i‖
      < δ / (4 * (‖z ^ k‖ + 1) * (‖(k : ℂ)‖ + 1)) := hMu m hum
  have hdiff : r313_L (w m i) (u m i) z k - r313_L (wlim i) (ulim i) z k
      = z ^ k * ((w m i - wlim i) + (k : ℂ) * (u m i - ulim i)) := by
    rw [r313_closed, r313_closed]; ring
  have htri : ‖(w m i - wlim i) + (k : ℂ) * (u m i - ulim i)‖
      ≤ ‖w m i - wlim i‖ + ‖(k : ℂ)‖ * ‖u m i - ulim i‖ := by
    have e1 := norm_add_le (w m i - wlim i) ((k : ℂ) * (u m i - ulim i))
    have e2 := norm_mul_le ((k : ℂ)) (u m i - ulim i)
    have e3 : ‖w m i - wlim i‖ + ‖(k : ℂ) * (u m i - ulim i)‖
        ≤ ‖w m i - wlim i‖ + ‖(k : ℂ)‖ * ‖u m i - ulim i‖ :=
      add_le_add le_rfl e2
    exact le_trans e1 e3
  rw [hdiff]
  calc ‖z ^ k * ((w m i - wlim i) + (k : ℂ) * (u m i - ulim i))‖
      ≤ ‖z ^ k‖ * ‖(w m i - wlim i) + (k : ℂ) * (u m i - ulim i)‖ := norm_mul_le _ _
    _ ≤ ‖z ^ k‖ * (‖w m i - wlim i‖ + ‖(k : ℂ)‖ * ‖u m i - ulim i‖) :=
          mul_le_mul_of_nonneg_left htri hAnn
    _ = ‖z ^ k‖ * ‖w m i - wlim i‖
          + ‖z ^ k‖ * ‖(k : ℂ)‖ * ‖u m i - ulim i‖ := by ring
    _ < δ := r313_budget4 hAnn hcnn hδ h1 h2

/-! ## Section G — the instantiations (the border discharged) -/

/-- THE INSTANTIATED ONE-CUT: the renormalization-step family under its
derived envelope gets the κ-free cut — R312's priced hypothesis paid on a
concrete family, feeding r312_uv_uniform directly. -/
theorem r313_uv_onecut {ι : Type*} (n : ℕ) (w u : ι → ℕ → ℂ) (z : ι → ℂ)
    (W U : ℕ → ℝ) (hWnn : ∀ i, 0 ≤ W i) (hUnn : ∀ i, 0 ≤ U i)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρlt : ρ < 1)
    (hz : ∀ κ, ‖z κ‖ ≤ ρ) (hw : ∀ κ i, ‖w κ i‖ ≤ W i) (hu : ∀ κ i, ‖u κ i‖ ≤ U i)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ J : ℕ, ∀ κ : ι, ∀ j : ℕ, J ≤ j →
      |∑' k, r310_g n (fun i k => r313_L (w κ i) (u κ i) (z κ) k) k
        - ∑' k, r310_book n (fun i k => r313_L (w κ i) (u κ i) (z κ) k) j k| < ε :=
  r312_uv_uniform n (fun κ i k => r313_L (w κ i) (u κ i) (z κ) k)
    (fun i => W i + U i) (fun _ => 1) ρ hρ0 hρlt
    (fun κ i k _ =>
      r313_env w u z W U hWnn hUnn ρ (le_of_lt hρ0) hz hw hu κ i k)
    1 (fun _ _ => Nat.le_refl 1) ε hε

/-- THE INSTANTIATED DOUBLE LIMIT: a ladder of transfer letters over the
spacing axis — shared z, amplitudes converging to their continuum values —
lands within ε of the continuum infinite-volume sum, uniformly in the
depth, feeding r312_continuum directly. -/
theorem r313_continuum (n : ℕ) (w u : ℕ → ℕ → ℂ) (wlim ulim : ℕ → ℂ) (z : ℂ)
    (W U : ℕ → ℝ) (hWnn : ∀ i, 0 ≤ W i) (hUnn : ∀ i, 0 ≤ U i)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρlt : ρ < 1) (hzz : ‖z‖ ≤ ρ)
    (hw : ∀ m i, ‖w m i‖ ≤ W i) (hu : ∀ m i, ‖u m i‖ ≤ U i)
    (hwlim : ∀ i, ‖wlim i‖ ≤ W i) (hulim : ∀ i, ‖ulim i‖ ≤ U i)
    (hwconv : ∀ i : ℕ, ∀ ε' : ℝ, 0 < ε' → ∃ Mw : ℕ,
      ∀ m : ℕ, Mw ≤ m → ‖w m i - wlim i‖ < ε')
    (huconv : ∀ i : ℕ, ∀ ε' : ℝ, 0 < ε' → ∃ Mu : ℕ,
      ∀ m : ℕ, Mu ≤ m → ‖u m i - ulim i‖ < ε')
    (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, ∃ J : ℕ, ∀ m : ℕ, M ≤ m → ∀ j : ℕ, J ≤ j →
      |∑' k, r310_g n (fun i k => r313_L (wlim i) (ulim i) z k) k
        - ∑' k, r310_book n (fun i k => r313_L (w m i) (u m i) z k) j k| < ε :=
  r312_continuum n (fun m i k => r313_L (w m i) (u m i) z k)
    (fun i k => r313_L (wlim i) (ulim i) z k)
    (fun i => W i + U i) (fun _ => 1) ρ hρ0 hρlt
    (fun m i k _ =>
      r313_env w u (fun _ => z) W U hWnn hUnn ρ (le_of_lt hρ0) (fun _ => hzz) hw hu m i k)
    (fun i k _ =>
      r313_env (fun _ => wlim) (fun _ => ulim) (fun _ => z) W U hWnn hUnn ρ (le_of_lt hρ0)
        (fun _ => hzz) (fun _ => hwlim) (fun _ => hulim) 0 i k)
    1 (fun _ _ => Nat.le_refl 1)
    (fun i k _ δ hδ => r313_arrival z w u wlim ulim i k δ hδ (hwconv i) (huconv i))
    ε hε

/-! ## The notary -/

#print axioms r313_L_zero
#print axioms r313_L_succ
#print axioms r313_closed
#print axioms r313_pow_le
#print axioms r313_abs_pow_le
#print axioms r313_budget4
#print axioms r313_env
#print axioms r313_arrival
#print axioms r313_uv_onecut
#print axioms r313_continuum

end EnvelopeFamily
