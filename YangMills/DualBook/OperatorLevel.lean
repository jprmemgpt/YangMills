/-
R319 - OperatorLevel: THE OPERATOR-LEVEL INSTANTIATION (the letter gets its body).

The R317/R318 seams sealed the ABSTRACT composite letter - a finite-rank
multi-eigenvalue family (r317_Tsum) plus a geometric tail, priced into the
continuum engine. What the engine has never held is an OPERATOR: the letter
was always a scalar formula, true of nothing in particular. This window
crosses the border Gemini's handoff names: bind a canonical Mathlib
Hilbert-space transfer operator directly into the continuum.

The binding, in its most irreducible form: H is a normed space over the
complexes, T P : H ->L[C] H are the transfer operator and a finite-rank
spectral projection, Q = 1 - P is the complement, TQ = T composed with Q is
the compressed operator whose iterates carry the residual contraction
Gemini's receipt states at the action level: || (TQ)^[k] z || <= cR * rho^k
* || z ||. Observation runs through per-channel functionals
b i : H ->L[C] C, and the LETTERS are the actual matrix elements
(b i) ((r319_act T)^[k] x) - a family of operators observed through a
family of eyes, each channel bound to its own r317_Tsum by the binding
hypothesis (the projection's iterate IS the sealed family letter).

The honest border, named in the open: multi-channel observation makes the
residual letter channel-carrying (each eye reads its own tail), so the
binding cannot honestly call r318_continuum directly - instead it feeds the
SAME priced slots r318_continuum itself feeds (r312_uv_uniform /
r312_continuum), reusing the sealed r317_env, r317_arrival and the R318
absorption law per channel. Nothing new is proven about the family beyond
what R317 sealed; nothing new is proven about the tail beyond what R318
absorbed; what is new is the BODY: the split, the fixed-point identity, and
the two degenerate bridges pinning R318's semantics at the operator level.

Theorems (16), defs (3), zero sorry, zero decide:
- r319_act / r319_Q / r319_TQf: the operator as action, the complement,
  the compressed operator.
- r319_act_add, r319_TQf_add: additivity at the action level.
- r319_iter_add_gen, r319_iter_zero_gen: iterates of an additive action
  are additive (the generalizing-u-v induction).
- r319_Q_app, r319_Q_idem: the complement's arithmetic and idempotence.
- r319_iter_of_fixed: THE FIXED-POINT IDENTITY - on Q-fixed vectors the
  whole operator and the compressed operator iterate identically.
- r319_split: THE OPERATOR SPLIT - T^[k] x = T^[k] (P x) + (TQ)^[k] (Q x),
  honest at the k = 0 floor where the polynomial shelter is 1.
- r319_R_le: the contraction read through a channel, priced cB * cR.
- r319_env: the operator-level envelope - the actual matrix element under
  the pooled constant (r317_C + cB * cR * ||x||) at the shared degree smax.
- r319_arrival: the operator-level arrival - family under delta/2 by the
  sealed r317_arrival, residual under delta/2 by the operator flow,
  witnesses merged by Nat.max, the halves closing the cut.
- r319_uv_onecut / r319_continuum: the payoffs, feeding r312_uv_uniform /
  r312_continuum verbatim.
- r319_rank0_eq / r319_full_eq: the degenerate bridges - rank-0 projection
  makes the whole letter the compressed residual; full projection makes it
  the pure family. R318's semantics, pinned at the operator level.
-/

import YangMills.DualBook.SpectralTail

namespace OperatorLevel

open ScaleFusion TailDecay TsumBound HeadTail TruncError CutFormula CauchyLimit GeneralVolume UVUniform EnvelopeFamily SpectralFlow MultiBlock MultiEigen SpectralTail

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-! ## Section A - the action, the complement, the compressed operator -/

/-- THE ACTION: a continuous C-linear map read as a plain function, so its
Function.iterates are the operator's powers at the action level. -/

def r319_act (T : H →L[ℂ] H) : H → H := fun x => T x

theorem r319_act_add (T : H →L[ℂ] H) (u v : H) :
    r319_act T (u + v) = r319_act T u + r319_act T v := by
  show T (u + v) = T u + T v
  exact T.map_add u v

/-- THE COMPLEMENT: Q = 1 - P, the part of the space the finite-rank
projection does not claim. -/

def r319_Q (P : H →L[ℂ] H) : H →L[ℂ] H := ContinuousLinearMap.id ℂ H - P

theorem r319_Q_app (P : H →L[ℂ] H) (x : H) :
    r319_Q P x = x - P x := by
  show (ContinuousLinearMap.id ℂ H - P) x = x - P x
  rw [sub_apply, ContinuousLinearMap.id_apply]

/-- THE COMPRESSED OPERATOR: TQ = T composed with Q - the transfer
operator read through the complement, the residual channel whose iterates
carry the tail. -/

def r319_TQf (T P : H →L[ℂ] H) : H → H := fun x => T (r319_Q P x)

theorem r319_TQf_app (T P : H →L[ℂ] H) (x : H) :
    r319_TQf T P x = T (r319_Q P x) := rfl

theorem r319_TQf_add (T P : H →L[ℂ] H) (u v : H) :
    r319_TQf T P (u + v) = r319_TQf T P u + r319_TQf T P v := by
  show T (r319_Q P (u + v)) = T (r319_Q P u) + T (r319_Q P v)
  rw [(r319_Q P).map_add u v, T.map_add]

/-! ## Section B - the iterates of an additive action -/

omit [NormedSpace ℂ H] in
/-- THE GENERIC ITERATE LAWS: any additive action iterates additively -
the generalizing-u-v induction, one induction for both the add law and the
zero law, serving the operator AND the compressed operator alike. -/

theorem r319_iter_add_gen {f : H → H} (hf : ∀ u v, f (u + v) = f u + f v)
    (k : ℕ) (u v : H) :
    f^[k] (u + v) = f^[k] u + f^[k] v := by
  induction k generalizing u v with
  | zero =>
      rw [Function.iterate_zero_apply, Function.iterate_zero_apply,
        Function.iterate_zero_apply]
  | succ k ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
        Function.iterate_succ_apply, hf, ih]

omit [NormedSpace ℂ H] in
theorem r319_iter_zero_gen {f : H → H} (hf : ∀ u v, f (u + v) = f u + f v)
    (k : ℕ) :
    f^[k] 0 = 0 := by
  have hf0 : f 0 = 0 := by
    have h1 := hf 0 0
    rw [add_zero] at h1
    have h2 : f 0 + 0 = f 0 + f 0 := by rw [add_zero]; exact h1
    exact (add_left_cancel h2).symm
  induction k with
  | zero => rw [Function.iterate_zero_apply]
  | succ k ih => rw [Function.iterate_succ_apply, hf0, ih]

/-! ## Section C - the fixed-point identity and the operator split -/

/-- THE COMPLEMENT'S IDEMPOTENCE: a projection's complement projects onto
the complement twice - Q (Q x) = Q x. The secret keeps itself: looking at
the unseen again changes nothing. -/

theorem r319_Q_idem (P : H →L[ℂ] H) (hPP : ∀ v, P (P v) = P v) (x : H) :
    r319_Q P (r319_Q P x) = r319_Q P x := by
  have hPQ : P (r319_Q P x) = 0 := by
    have h1 : P (r319_Q P x) = P x - P (P x) := by
      rw [r319_Q_app, P.map_sub]
    rw [h1, hPP x, sub_self]
  rw [r319_Q_app, hPQ, sub_zero]

/-- THE FIXED-POINT IDENTITY: on the vectors the projection does not claim
(the Q-fixed ones, Q z = z), the whole operator and the compressed operator
iterate the same way - T^[k] z = (TQ)^[k] z. This is where the meeting
happens: on the complement, the whole and the part are the same thing. -/

theorem r319_iter_of_fixed (T P : H →L[ℂ] H) (hPT : ∀ v, P (T v) = T (P v))
    (_hPP : ∀ v, P (P v) = P v) (k : ℕ) (z : H) (hz : r319_Q P z = z) :
    (r319_act T)^[k] z = (r319_TQf T P)^[k] z := by
  induction k generalizing z with
  | zero =>
      rw [Function.iterate_zero_apply, Function.iterate_zero_apply]
  | succ k ih =>
      have h1 : z - P z = z := by rw [← r319_Q_app]; exact hz
      have h2 : (z - P z) + P z = z + P z := by rw [h1]
      rw [sub_add_cancel] at h2
      have h3 : z + 0 = z + P z := by rw [add_zero]; exact h2
      have hPz : P z = 0 := (add_left_cancel h3).symm
      have hTfixed : r319_Q P (T z) = T z := by
        rw [r319_Q_app, hPT z, hPz, T.map_zero, sub_zero]
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
        r319_TQf_app, hz]
      exact ih (T z) hTfixed

/-- THE OPERATOR SPLIT: the transfer operator's iterate decomposes at EVERY
depth - T^[k] x = T^[k] (P x) + (TQ)^[k] (Q x) - the finite-rank principal
part's iterate plus the compressed residual's iterate, honest at the k = 0
floor where the polynomial shelter is 1 and the split is the space's own
identity x = P x + Q x. -/

theorem r319_split (T P : H →L[ℂ] H) (hPT : ∀ v, P (T v) = T (P v))
    (hPP : ∀ v, P (P v) = P v) (k : ℕ) (x : H) :
    (r319_act T)^[k] x
      = (r319_act T)^[k] (P x) + (r319_TQf T P)^[k] (r319_Q P x) := by
  have hPQ : P x + r319_Q P x = x := by rw [r319_Q_app, add_sub_cancel]
  have hL : (r319_act T)^[k] x
      = (r319_act T)^[k] (P x + r319_Q P x) := by rw [hPQ]
  rw [hL, r319_iter_add_gen (r319_act_add T) k (P x) (r319_Q P x),
    r319_iter_of_fixed T P hPT hPP k (r319_Q P x) (r319_Q_idem P hPP x)]

/-! ## Section D - the letter bounds (the contraction, the envelope) -/

/-- THE RESIDUAL LETTER BOUND: the contraction (Gemini's hypothesis shape,
at the action level) read through a bounded observation channel - the tail
priced at the vector, not the scalar, at the cB cR scale. -/

theorem r319_R_le (T P : H →L[ℂ] H) (c : H →L[ℂ] ℂ) (x : H)
    (cR cB ρ : ℝ) (hcR : 0 ≤ cR) (hBnn : 0 ≤ cB) (hρnn : 0 ≤ ρ)
    (hQcontr : ∀ k z, ‖(r319_TQf T P)^[k] z‖ ≤ cR * ρ ^ k * ‖z‖)
    (hb : ∀ v, ‖c v‖ ≤ cB * ‖v‖)
    (hQnorm : ∀ v, ‖r319_Q P v‖ ≤ ‖v‖) (k : ℕ) :
    ‖c ((r319_TQf T P)^[k] (r319_Q P x))‖ ≤ cB * cR * ‖x‖ * ρ ^ k := by
  have h1 := hQcontr k (r319_Q P x)
  have h2 := hb ((r319_TQf T P)^[k] (r319_Q P x))
  have h3 := hQnorm x
  have hρk : (0:ℝ) ≤ ρ ^ k := pow_nonneg hρnn k
  have h5 : cR * ρ ^ k * ‖r319_Q P x‖ ≤ cR * ρ ^ k * ‖x‖ :=
    mul_le_mul_of_nonneg_left h3 (mul_nonneg hcR hρk)
  calc ‖c ((r319_TQf T P)^[k] (r319_Q P x))‖
      ≤ cB * ‖(r319_TQf T P)^[k] (r319_Q P x)‖ := h2
    _ ≤ cB * (cR * ρ ^ k * ‖r319_Q P x‖) := mul_le_mul_of_nonneg_left h1 hBnn
    _ ≤ cB * (cR * ρ ^ k * ‖x‖) := mul_le_mul_of_nonneg_left h5 hBnn
    _ = cB * cR * ‖x‖ * ρ ^ k := by ring

/-- THE OPERATOR-LEVEL ENVELOPE: the actual matrix element c (T^[k] x) under
the pooled constant (r317_C + cB cR ||x||) at the shared degree smax - the
family part paid by the sealed r317_env through the binding hypothesis (the
projection's iterate IS the family letter), the residual part paid by the
contraction and absorbed by the R318 absorption law (the polynomial factor
shelters the tail for free). -/

theorem r319_env {ι : Type*} (N : ℕ) (s : ℕ → ℕ)
    (a : ι → ℕ → ℕ → ℕ → ℂ) (z : ι → ℕ → ℂ) (A : ℕ → ℕ → ℕ → ℝ)
    (hAnn : ∀ α i r, 0 ≤ A α i r)
    (T : ι → (H →L[ℂ] H)) (P : ι → (H →L[ℂ] H)) (x : H) (c : H →L[ℂ] ℂ)
    (cR cB ρ : ℝ) (hcR : 0 ≤ cR) (hBnn : 0 ≤ cB) (hρnn : 0 ≤ ρ)
    (hPP : ∀ κ v, P κ (P κ v) = P κ v)
    (hPT : ∀ κ v, P κ (T κ v) = T κ (P κ v))
    (hz : ∀ κ α, ‖z κ α‖ ≤ ρ)
    (ha : ∀ κ α i r, ‖a κ α i r‖ ≤ A α i r)
    (i : ℕ)
    (hPbind : ∀ κ k, c ((r319_act (T κ))^[k] ((P κ) x))
      = r317_Tsum N s (a κ) (z κ) i k)
    (hQcontr : ∀ κ k v, ‖(r319_TQf (T κ) (P κ))^[k] v‖ ≤ cR * ρ ^ k * ‖v‖)
    (hb : ∀ v, ‖c v‖ ≤ cB * ‖v‖)
    (hQnorm : ∀ κ v, ‖r319_Q (P κ) v‖ ≤ ‖v‖)
    (κ : ι) (k : ℕ) :
    ‖c ((r319_act (T κ))^[k] x)‖
      ≤ (r317_C N s A i + cB * cR * ‖x‖) * (((k:ℝ) + 1) ^ r317_smax N s)
        * ρ ^ k := by
  have hs := r319_split (T κ) (P κ) (hPT κ) (hPP κ) k x
  have hAb : c ((r319_act (T κ))^[k] x)
      = c ((r319_act (T κ))^[k] ((P κ) x))
        + c ((r319_TQf (T κ) (P κ))^[k] (r319_Q (P κ) x)) := by
    rw [hs, c.map_add]
  have hfam := r317_env N s a z A hAnn ρ hρnn hz ha κ i k
  have hres := r319_R_le (T κ) (P κ) c x cR cB ρ hcR hBnn hρnn (hQcontr κ) hb
    (hQnorm κ) k
  have hCcRnn : (0:ℝ) ≤ cB * cR * ‖x‖ :=
    mul_nonneg (mul_nonneg hBnn hcR) (norm_nonneg x)
  have hP1 : (1:ℝ) ≤ ((k:ℝ) + 1) := by
    have : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
    linarith
  have hPow1 : (1:ℝ) ≤ (((k:ℝ) + 1) ^ r317_smax N s) := one_le_pow₀ hP1
  have habs := r318_tail_le (cB * cR * ‖x‖) hCcRnn (((k:ℝ) + 1) ^ r317_smax N s)
    hPow1 ρ hρnn k
  calc ‖c ((r319_act (T κ))^[k] x)‖
      = ‖c ((r319_act (T κ))^[k] ((P κ) x))
        + c ((r319_TQf (T κ) (P κ))^[k] (r319_Q (P κ) x))‖ := by rw [hAb]
    _ ≤ ‖c ((r319_act (T κ))^[k] ((P κ) x))‖
        + ‖c ((r319_TQf (T κ) (P κ))^[k] (r319_Q (P κ) x))‖ := norm_add_le _ _
    _ ≤ r317_C N s A i * (((k:ℝ) + 1) ^ r317_smax N s) * ρ ^ k
        + cB * cR * ‖x‖ * ρ ^ k :=
        add_le_add (by rw [hPbind κ k]; exact hfam) hres
    _ ≤ r317_C N s A i * (((k:ℝ) + 1) ^ r317_smax N s) * ρ ^ k
        + cB * cR * ‖x‖ * (((k:ℝ) + 1) ^ r317_smax N s) * ρ ^ k :=
        add_le_add (le_refl _) habs
    _ = (r317_C N s A i + cB * cR * ‖x‖) * (((k:ℝ) + 1) ^ r317_smax N s)
        * ρ ^ k := by ring

/-! ## Section E - the arrival (the delta/2 split, at the operator level) -/

/-- THE OPERATOR-LEVEL ARRIVAL: the family flows to its limit under
delta/2 by the sealed r317_arrival, the RESIDUAL letters flow to their own
limit under delta/2 by the operator-flow hypothesis (each channel's tail
converging per depth), the witnesses merge by Nat.max, and the halves
close the cut through the operator split - the whole letter arrives
because both halves arrive. -/

theorem r319_arrival (N : ℕ) (s : ℕ → ℕ) (hs1 : ∀ α, 1 ≤ s α)
    (a : ℕ → ℕ → ℕ → ℕ → ℂ) (alim : ℕ → ℕ → ℕ → ℂ) (z : ℕ → ℕ → ℂ) (zlim : ℕ → ℂ)
    (A : ℕ → ℕ → ℕ → ℝ) (hAnn : ∀ α i r, 0 ≤ A α i r)
    (i : ℕ)
    (ρ : ℝ) (hρnn : 0 ≤ ρ)
    (hzz : ∀ m α, ‖z m α‖ ≤ ρ) (hzl : ∀ α, ‖zlim α‖ ≤ ρ)
    (ha : ∀ m α i r, ‖a m α i r‖ ≤ A α i r)
    (T P : ℕ → (H →L[ℂ] H)) (Tl Pl : H →L[ℂ] H) (x : H) (c : H →L[ℂ] ℂ)
    (hPP : ∀ m v, P m (P m v) = P m v)
    (hPT : ∀ m v, P m (T m v) = T m (P m v))
    (hPlP : ∀ v, Pl (Pl v) = Pl v)
    (hPlT : ∀ v, Pl (Tl v) = Tl (Pl v))
    (hPbind : ∀ m k, c ((r319_act (T m))^[k] ((P m) x))
      = r317_Tsum N s (a m) (z m) i k)
    (hPbindl : ∀ k, c ((r319_act Tl)^[k] (Pl x)) = r317_Tsum N s alim zlim i k)
    (k : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hzconv : ∀ α : ℕ, ∀ ε' : ℝ, 0 < ε' → ∃ Mz : ℕ,
      ∀ m : ℕ, Mz ≤ m → ‖z m α - zlim α‖ < ε')
    (haconv : ∀ α i r : ℕ, ∀ ε' : ℝ, 0 < ε' → ∃ Ma : ℕ,
      ∀ m : ℕ, Ma ≤ m → ‖a m α i r - alim α i r‖ < ε')
    (hRconv : ∀ k : ℕ, ∀ ε' : ℝ, 0 < ε' → ∃ Mr : ℕ,
      ∀ m : ℕ, Mr ≤ m → ‖c ((r319_TQf (T m) (P m))^[k] (r319_Q (P m) x))
        - c ((r319_TQf Tl Pl)^[k] (r319_Q Pl x))‖ < ε') :
    ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m →
      ‖c ((r319_act (T m))^[k] x) - c ((r319_act Tl)^[k] x)‖ < δ := by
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
  have e1 : c ((r319_act (T m))^[k] x)
      = c ((r319_act (T m))^[k] ((P m) x))
        + c ((r319_TQf (T m) (P m))^[k] (r319_Q (P m) x)) := by
    rw [r319_split (T m) (P m) (hPT m) (hPP m) k x, c.map_add]
  have e2 : c ((r319_act Tl)^[k] x)
      = c ((r319_act Tl)^[k] (Pl x))
        + c ((r319_TQf Tl Pl)^[k] (r319_Q Pl x)) := by
    rw [r319_split Tl Pl hPlT hPlP k x, c.map_add]
  have hreg : c ((r319_act (T m))^[k] x) - c ((r319_act Tl)^[k] x)
      = (c ((r319_act (T m))^[k] ((P m) x)) - c ((r319_act Tl)^[k] (Pl x)))
        + (c ((r319_TQf (T m) (P m))^[k] (r319_Q (P m) x))
          - c ((r319_TQf Tl Pl)^[k] (r319_Q Pl x))) := by
    rw [e1, e2]; ring
  rw [hreg, hPbind m k, hPbindl k]
  have hsum := add_lt_add h1 h2
  calc ‖r317_Tsum N s (a m) (z m) i k - r317_Tsum N s alim zlim i k
        + (c ((r319_TQf (T m) (P m))^[k] (r319_Q (P m) x))
          - c ((r319_TQf Tl Pl)^[k] (r319_Q Pl x)))‖
      ≤ ‖r317_Tsum N s (a m) (z m) i k - r317_Tsum N s alim zlim i k‖
        + ‖c ((r319_TQf (T m) (P m))^[k] (r319_Q (P m) x))
          - c ((r319_TQf Tl Pl)^[k] (r319_Q Pl x))‖ := norm_add_le _ _
    _ < δ / 2 + δ / 2 := hsum
    _ = δ := by ring

/-! ## Section F - the instantiations (the engine's slots paid verbatim) -/

/-- THE INSTANTIATED ONE-CUT: the actual matrix elements of the transfer
operator family get the kappa-free cut - the engine's priced hypothesis
paid on the whole operator letter at once, feeding r312_uv_uniform
directly. -/

theorem r319_uv_onecut {ι : Type*} (n N : ℕ) (s : ℕ → ℕ)
    (a : ι → ℕ → ℕ → ℕ → ℂ) (z : ι → ℕ → ℂ) (A : ℕ → ℕ → ℕ → ℝ)
    (hAnn : ∀ α i r, 0 ≤ A α i r)
    (T : ι → (H →L[ℂ] H)) (P : ι → (H →L[ℂ] H)) (x : H)
    (b : ℕ → (H →L[ℂ] ℂ))
    (cR cB ρ : ℝ) (hcR : 0 ≤ cR) (hBnn : 0 ≤ cB) (hρ0 : 0 < ρ) (hρlt : ρ < 1)
    (hPP : ∀ κ v, P κ (P κ v) = P κ v)
    (hPT : ∀ κ v, P κ (T κ v) = T κ (P κ v))
    (hz : ∀ κ α, ‖z κ α‖ ≤ ρ) (ha : ∀ κ α i r, ‖a κ α i r‖ ≤ A α i r)
    (hPbind : ∀ κ i k, (b i) ((r319_act (T κ))^[k] ((P κ) x))
      = r317_Tsum N s (a κ) (z κ) i k)
    (hQcontr : ∀ κ k v, ‖(r319_TQf (T κ) (P κ))^[k] v‖ ≤ cR * ρ ^ k * ‖v‖)
    (hb : ∀ i v, ‖(b i) v‖ ≤ cB * ‖v‖)
    (hQnorm : ∀ κ v, ‖r319_Q (P κ) v‖ ≤ ‖v‖)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ J : ℕ, ∀ κ : ι, ∀ j : ℕ, J ≤ j →
      |∑' k, r310_g n (fun i k => (b i) ((r319_act (T κ))^[k] x)) k
        - ∑' k, r310_book n (fun i k => (b i) ((r319_act (T κ))^[k] x)) j k|
        < ε :=
  r312_uv_uniform n (fun κ i k => (b i) ((r319_act (T κ))^[k] x))
    (fun i => r317_C N s A i + cB * cR * ‖x‖) (fun _ => r317_smax N s) ρ hρ0 hρlt
    (fun κ i k _ => r319_env N s a z A hAnn T P x (b i) cR cB ρ hcR hBnn
      (le_of_lt hρ0) hPP hPT hz ha i (fun κ k => hPbind κ i k) hQcontr (hb i)
      hQnorm κ k)
    (r317_smax N s) (fun _ _ => Nat.le_refl _) ε hε

/-- THE OPERATOR-LEVEL FLOWED DOUBLE LIMIT: a ladder of actual transfer
operators on the spacing axis - the finite-rank principal part flowing
(every eigenvalue to its own limit, every amplitude chain converging
channel by channel, the projections commuting with their operators) AND
the compressed residual flowing to its own limit per depth per channel,
all under the one shared gap rho < 1 - lands within epsilon of the
continuum infinite-volume sum, uniformly in the depth, feeding
r312_continuum verbatim. The operator-level instantiation is discharged:
the engine now reads actual matrix elements, the abstract letter has its
body. -/

theorem r319_continuum (n N : ℕ) (s : ℕ → ℕ) (hs1 : ∀ α, 1 ≤ s α)
    (a : ℕ → ℕ → ℕ → ℕ → ℂ) (alim : ℕ → ℕ → ℕ → ℂ) (z : ℕ → ℕ → ℂ) (zlim : ℕ → ℂ)
    (A : ℕ → ℕ → ℕ → ℝ) (hAnn : ∀ α i r, 0 ≤ A α i r)
    (cR cB ρ : ℝ) (hcR : 0 ≤ cR) (hBnn : 0 ≤ cB) (hρ0 : 0 < ρ) (hρlt : ρ < 1)
    (hzz : ∀ m α, ‖z m α‖ ≤ ρ) (hzlim : ∀ α, ‖zlim α‖ ≤ ρ)
    (hzconv : ∀ α : ℕ, ∀ ε' : ℝ, 0 < ε' → ∃ Mz : ℕ,
      ∀ m : ℕ, Mz ≤ m → ‖z m α - zlim α‖ < ε')
    (ha : ∀ m α i r, ‖a m α i r‖ ≤ A α i r)
    (halim : ∀ α i r, ‖alim α i r‖ ≤ A α i r)
    (haconv : ∀ α i r : ℕ, ∀ ε' : ℝ, 0 < ε' → ∃ Ma : ℕ,
      ∀ m : ℕ, Ma ≤ m → ‖a m α i r - alim α i r‖ < ε')
    (T P : ℕ → (H →L[ℂ] H)) (Tl Pl : H →L[ℂ] H) (x : H) (b : ℕ → (H →L[ℂ] ℂ))
    (hPP : ∀ m v, P m (P m v) = P m v)
    (hPT : ∀ m v, P m (T m v) = T m (P m v))
    (hPlP : ∀ v, Pl (Pl v) = Pl v)
    (hPlT : ∀ v, Pl (Tl v) = Tl (Pl v))
    (hPbind : ∀ m i k, (b i) ((r319_act (T m))^[k] ((P m) x))
      = r317_Tsum N s (a m) (z m) i k)
    (hPbindl : ∀ i k, (b i) ((r319_act Tl)^[k] (Pl x))
      = r317_Tsum N s alim zlim i k)
    (hQcontr : ∀ m k v, ‖(r319_TQf (T m) (P m))^[k] v‖ ≤ cR * ρ ^ k * ‖v‖)
    (hQcontrl : ∀ k v, ‖(r319_TQf Tl Pl)^[k] v‖ ≤ cR * ρ ^ k * ‖v‖)
    (hb : ∀ i v, ‖(b i) v‖ ≤ cB * ‖v‖)
    (hQnorm : ∀ m v, ‖r319_Q (P m) v‖ ≤ ‖v‖)
    (hQnorml : ∀ v, ‖r319_Q Pl v‖ ≤ ‖v‖)
    (hRconv : ∀ i k : ℕ, ∀ ε' : ℝ, 0 < ε' → ∃ Mr : ℕ,
      ∀ m : ℕ, Mr ≤ m → ‖(b i) ((r319_TQf (T m) (P m))^[k] (r319_Q (P m) x))
        - (b i) ((r319_TQf Tl Pl)^[k] (r319_Q Pl x))‖ < ε')
    (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, ∃ J : ℕ, ∀ m : ℕ, M ≤ m → ∀ j : ℕ, J ≤ j →
      |∑' k, r310_g n (fun i k => (b i) ((r319_act Tl)^[k] x)) k
        - ∑' k, r310_book n (fun i k => (b i) ((r319_act (T m))^[k] x)) j k|
        < ε :=
  r312_continuum n (fun m i k => (b i) ((r319_act (T m))^[k] x))
    (fun i k => (b i) ((r319_act Tl)^[k] x))
    (fun i => r317_C N s A i + cB * cR * ‖x‖) (fun _ => r317_smax N s) ρ hρ0 hρlt
    (fun m i k _ => r319_env N s a z A hAnn T P x (b i) cR cB ρ hcR hBnn
      (le_of_lt hρ0) hPP hPT hzz ha i (fun m k => hPbind m i k) hQcontr (hb i)
      hQnorm m k)
    (fun i k _ => r319_env N s (fun _ α i r => alim α i r) (fun _ α => zlim α) A
      hAnn (fun _ => Tl) (fun _ => Pl) x (b i) cR cB ρ hcR hBnn (le_of_lt hρ0)
      (fun _ v => hPlP v) (fun _ v => hPlT v) (fun _ α => hzlim α)
      (fun _ α i r => halim α i r) i (fun _ k => hPbindl i k)
      (fun _ k v => hQcontrl k v) (hb i) (fun _ v => hQnorml v) 0 k)
    (r317_smax N s) (fun _ _ => Nat.le_refl _)
    (fun i k _ δ hδ =>
      r319_arrival N s hs1 a alim z zlim A hAnn i ρ (le_of_lt hρ0) hzz hzlim ha
        T P Tl Pl x (b i) hPP hPT hPlP hPlT (fun m k => hPbind m i k)
        (fun k => hPbindl i k) k δ hδ hzconv haconv
        (fun k ε' hε' => hRconv i k ε' hε'))
    ε hε

/-! ## Section G - the bridges back (the degenerate semantics pinned) -/

/-- THE RANK-0 BRIDGE: with the projection identically zero the whole
letter IS the compressed residual - the composite is exactly the
compressed operator's iterate, R318's rank-0 semantics pinned at the
operator level. -/

theorem r319_rank0_eq (T P : H →L[ℂ] H) (hPP : ∀ v, P (P v) = P v)
    (hPT : ∀ v, P (T v) = T (P v)) (hP0 : ∀ v, P v = 0) (k : ℕ) (x : H) :
    (r319_act T)^[k] x = (r319_TQf T P)^[k] (r319_Q P x) := by
  have hQx : r319_Q P x = x := by rw [r319_Q_app, hP0 x, sub_zero]
  have h1 := r319_split T P hPT hPP k x
  rw [h1, hP0 x, r319_iter_zero_gen (r319_act_add T) k, hQx, zero_add]

/-- THE FULL-PROJECTION BRIDGE: with the projection the identity the
residual vanishes and the whole letter IS the family - R318's zero-tail
semantics pinned at the operator level. -/

theorem r319_full_eq (T P : H →L[ℂ] H) (hPP : ∀ v, P (P v) = P v)
    (hPT : ∀ v, P (T v) = T (P v)) (hP1 : ∀ v, P v = v) (k : ℕ) (x : H) :
    (r319_act T)^[k] x = (r319_act T)^[k] (P x) := by
  have hQ0 : r319_Q P x = 0 := by rw [r319_Q_app, hP1 x, sub_self]
  have h1 := r319_split T P hPT hPP k x
  rw [h1, hQ0, r319_iter_zero_gen (r319_TQf_add T P) k, add_zero]

/-! ## The notary -/

#print axioms r319_act_add
#print axioms r319_Q_app
#print axioms r319_TQf_app
#print axioms r319_TQf_add
#print axioms r319_iter_add_gen
#print axioms r319_iter_zero_gen
#print axioms r319_Q_idem
#print axioms r319_iter_of_fixed
#print axioms r319_split
#print axioms r319_R_le
#print axioms r319_env
#print axioms r319_arrival
#print axioms r319_uv_onecut
#print axioms r319_continuum
#print axioms r319_rank0_eq
#print axioms r319_full_eq

end OperatorLevel
