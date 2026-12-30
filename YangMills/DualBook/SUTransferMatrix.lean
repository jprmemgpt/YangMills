import YangMills.DualBook.SUOSPreHilbert

/-!
# 4D SU(N) Lattice Transfer Matrix

Constructs the lattice time-shift transfer operator `T(τ)` on 4D `SU(N)` positive-half
observables and descends it to the Osterwalder–Schrader pre-Hilbert space:
- **TM1 (`suShift_measurePreserving`, `suExpect_shift`):** Time-shift as an edge relabeling
  of `SUCfg`, preserving product Haar measure and the Wilson expectation.
- **TM2 (`suReflect_conj_shift`):** Conjugation identity `Θ ∘ T(τ) = T(-τ) ∘ Θ`.
- **TM3 (`osInner_shift_symm`):** Symmetry of the OS sesquilinear form.
- **TM4 (`osInner_shift_norm_sq`, `osNull_shift_preserve`):** Support-room predicate
  `HasShiftRoom`, semigroup law, norm identity `⟨T(τ)F, T(τ)F⟩ = ⟨F, T(2τ)F⟩`, and
  null-cone preservation via Cauchy–Schwarz.
- **TM5 (`osTransferBar`, `osTransferBar_symm`):** Well-defined symmetric descent to
  the OS pre-Hilbert quotient.
-/

namespace YangMills.DualBook

open MeasureTheory

section TimeShift

variable {L N : ℕ}

/-- Shift the time coordinate `x 0 ↦ x 0 + τ` on `(ZMod L)^4`. -/
def shiftSite (τ : ZMod L) (x : Fin 4 → ZMod L) : Fin 4 → ZMod L :=
  Function.update x 0 (x 0 + τ)

theorem shiftSite_zero (x : Fin 4 → ZMod L) : shiftSite (0 : ZMod L) x = x := by
  ext μ
  by_cases h : μ = 0
  · subst h; simp [shiftSite]
  · simp [shiftSite, h]

theorem shiftSite_add (τ σ : ZMod L) (x : Fin 4 → ZMod L) :
    shiftSite τ (shiftSite σ x) = shiftSite (τ + σ) x := by
  ext μ
  by_cases h : μ = 0
  · subst h; simp [shiftSite]; ring
  · simp [shiftSite, h]

/-- `shiftSite τ` as a permutation of `(Fin 4 → ZMod L)`. -/
def shiftSiteEquiv (τ : ZMod L) : (Fin 4 → ZMod L) ≃ (Fin 4 → ZMod L) where
  toFun := shiftSite τ
  invFun := shiftSite (-τ)
  left_inv x := by rw [shiftSite_add, neg_add_cancel, shiftSite_zero]
  right_inv x := by rw [shiftSite_add, add_neg_cancel, shiftSite_zero]

/-- Shift an edge `(x, μ)` forward in time by `τ`. -/
def shiftEdge (τ : ZMod L) (e : Edge L) : Edge L :=
  (shiftSite τ e.1, e.2)

theorem shiftEdge_zero (e : Edge L) : shiftEdge (0 : ZMod L) e = e := by
  rcases e with ⟨x, μ⟩
  simp [shiftEdge, shiftSite_zero]

theorem shiftEdge_add (τ σ : ZMod L) (e : Edge L) :
    shiftEdge τ (shiftEdge σ e) = shiftEdge (τ + σ) e := by
  rcases e with ⟨x, μ⟩
  simp [shiftEdge, shiftSite_add]

/-- `shiftEdge τ` as a permutation of `Edge L`. -/
def shiftEdgeEquiv (τ : ZMod L) : Edge L ≃ Edge L where
  toFun := shiftEdge τ
  invFun := shiftEdge (-τ)
  left_inv e := by rw [shiftEdge_add, neg_add_cancel, shiftEdge_zero]
  right_inv e := by rw [shiftEdge_add, add_neg_cancel, shiftEdge_zero]

/-- Time-shift action on `SU(N)` link configurations: `(suShift τ U) e = U (shiftEdge τ e)`. -/
def suShift (τ : ZMod L) (U : SUCfg L N) : SUCfg L N :=
  fun e => U (shiftEdge τ e)

theorem suShift_zero (U : SUCfg L N) : suShift (0 : ZMod L) U = U := by
  funext e; simp [suShift, shiftEdge_zero]

theorem suShift_add (τ σ : ZMod L) (U : SUCfg L N) :
    suShift τ (suShift σ U) = suShift (τ + σ) U := by
  funext e
  simp only [suShift, shiftEdge_add, add_comm]

theorem continuous_suShift (τ : ZMod L) :
    Continuous (suShift (L := L) (N := N) τ) :=
  continuous_pi fun e => continuous_apply (shiftEdge τ e)

/-- **TM1:** `suShift τ` preserves the product Haar measure `suHaarProd L N`. -/
theorem suShift_measurePreserving [NeZero L] (τ : ZMod L) :
    MeasurePreserving (suShift (L := L) (N := N) τ) (suHaarProd L N) (suHaarProd L N) := by
  have hpi := MeasureTheory.measurePreserving_piCongrLeft
    (fun _ : Edge L => sunHaar N) (shiftEdgeEquiv (-τ))
  have heq : (MeasurableEquiv.piCongrLeft (fun _ : Edge L => SUN N) (shiftEdgeEquiv (-τ)) :
      SUCfg L N → SUCfg L N) = suShift (L := L) (N := N) τ := by
    funext U e
    change Equiv.piCongrLeft (fun _ : Edge L => SUN N) (shiftEdgeEquiv (-τ)) U e =
      U (shiftEdge τ e)
    conv_lhs => rw [← (shiftEdgeEquiv (-τ)).apply_symm_apply e]
    rw [Equiv.piCongrLeft_apply_apply]
    simp only [shiftEdgeEquiv, Equiv.coe_fn_symm_mk, neg_neg]
  simpa [heq, suHaarProd] using hpi

private theorem shiftSite_shift_comm (τ : ZMod L) (x : Fin 4 → ZMod L) (μ : Fin 4) :
    shiftSite τ (NonabelianWilson.shift x μ) = NonabelianWilson.shift (shiftSite τ x) μ := by
  ext ν
  by_cases hν : ν = 0
  · subst hν
    by_cases hμ : μ = 0
    · subst hμ; simp [shiftSite, NonabelianWilson.shift]; ring
    · simp [shiftSite, NonabelianWilson.shift, Ne.symm hμ]
  · simp only [shiftSite, NonabelianWilson.shift, Function.update_of_ne hν]
    split_ifs with h
    · subst h; simp [hν]
    · rfl

/-- The 4D `SU(N)` Wilson action is invariant under time-shifts `suShift τ`. -/
theorem suAction_shift [NeZero L] (β : ℝ) (τ : ZMod L) (U : SUCfg L N) :
    suAction β (suShift τ U) = suAction β U := by
  unfold suAction NonabelianWilson.action
  refine congrArg (β * ·) ?_
  conv_rhs => rw [← Equiv.sum_comp (shiftSiteEquiv τ)]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [shiftSiteEquiv, Equiv.coe_fn_mk, NonabelianWilson.plaq, suToLinks, suShift,
    shiftEdge, shiftSite_shift_comm]

theorem suBoltzmann_shift [NeZero L] (β : ℝ) (τ : ZMod L) (U : SUCfg L N) :
    suBoltzmann β (suShift τ U) = suBoltzmann β U := by
  simp [suBoltzmann, suAction_shift]

/-- The normalized 4D `SU(N)` Wilson expectation is invariant under time-shifts `suShift τ`. -/
theorem suExpect_shift [NeZero L] (β : ℝ) (τ : ZMod L) (F : SUCfg L N → ℝ) :
    suExpect (L := L) (N := N) β (fun U => F (suShift τ U)) =
      suExpect (L := L) (N := N) β F := by
  unfold suExpect
  congr 1
  let e := MeasurableEquiv.piCongrLeft (fun _ : Edge L => SUN N) (shiftEdgeEquiv (-τ))
  have hmp : MeasurePreserving e (suHaarProd L N) (suHaarProd L N) :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ : Edge L => sunHaar N) (shiftEdgeEquiv (-τ))
  have he_eq : ∀ U, e U = suShift (L := L) (N := N) τ U := fun U => by
    funext ed
    change Equiv.piCongrLeft (fun _ : Edge L => SUN N) (shiftEdgeEquiv (-τ)) U ed =
      U (shiftEdge τ ed)
    conv_lhs => rw [← (shiftEdgeEquiv (-τ)).apply_symm_apply ed]
    rw [Equiv.piCongrLeft_apply_apply]
    simp only [shiftEdgeEquiv, Equiv.coe_fn_symm_mk, neg_neg]
  have heq : (fun U => F (suShift τ U) * suBoltzmann (L := L) (N := N) β U) =
      fun U => (fun V => F V * suBoltzmann (L := L) (N := N) β V) (e U) := by
    funext U
    rw [he_eq U]; dsimp only; rw [suBoltzmann_shift]
  rw [heq]
  exact hmp.integral_comp' (g := fun V => F V * suBoltzmann (L := L) (N := N) β V)

/-- **TM2 (edge level):** `reflectEdge (shiftEdge τ e) = shiftEdge (-τ) (reflectEdge e)`. -/
theorem reflectEdge_shiftEdge (τ : ZMod L) (e : Edge L) :
    reflectEdge (shiftEdge τ e) = shiftEdge (-τ) (reflectEdge e) := by
  rcases e with ⟨x, μ⟩
  by_cases hμ : μ = 0
  · subst hμ
    simp only [reflectEdge, shiftEdge, shiftSite, ↓reduceIte, Prod.mk.injEq, and_true]
    ext ν
    by_cases hν : ν = 0
    · subst hν; simp; ring
    · simp [hν]
  · simp only [reflectEdge, shiftEdge, reflectSite, shiftSite, hμ, ↓reduceIte,
      Prod.mk.injEq, and_true]
    ext ν
    by_cases hν : ν = 0
    · subst hν; simp; ring
    · simp [hν]

/-- **TM2 (configuration level):** `Θ ∘ T(τ) = T(-τ) ∘ Θ`. -/
theorem suReflect_conj_shift (τ : ZMod L) (U : SUCfg L N) :
    suReflect (suShift τ U) = suShift (-τ) (suReflect U) := by
  funext e
  have hdir : (shiftEdge (-τ) e).2 = e.2 := rfl
  simp only [suReflect, suShift, hdir]
  rw [reflectEdge_shiftEdge, neg_neg]

end TimeShift

section TransferOS

variable {M N : ℕ} [NeZero (2 * M)]

/-- **TM3 (real bilinear form):** `B(T(τ) f, g) = B(f, T(τ) g)`. -/
theorem osBilinReal_shift_symm (β : ℝ) (τ : ZMod (2 * M))
    (f g : SUCfg (2 * M) N → ℝ) :
    osBilinReal (M := M) (N := N) β (fun U => f (suShift τ U)) g =
      osBilinReal (M := M) (N := N) β f (fun U => g (suShift τ U)) := by
  unfold osBilinReal
  rw [← suExpect_shift β (-τ) (fun U => f (suShift τ U) * g (suReflect U))]
  congr 1
  funext U
  rw [suShift_add, add_neg_cancel, suShift_zero, suReflect_conj_shift, neg_neg]

/-- Support-room predicate: `F` depends only on positive-half edges with `t + τ < M`
(and `t + 1 + τ < M` for timelike edges), so `T(τ) F` stays supported on `E_+`. -/
def isPosEdgeWithRoom (M τ : ℕ) (e : Edge (2 * M)) : Prop :=
  if e.2 = 0 then (e.1 0).val + 1 + τ < M else (e.1 0).val + τ < M

/-- Observable `F : PosObs M N` has room for a forward time-shift by `τ : ℕ`. -/
def HasShiftRoom (M : ℕ) [NeZero (2 * M)] (τ : ℕ) (F : PosObs M N) : Prop :=
  ∀ U V : SUCfg (2 * M) N, (∀ e, isPosEdgeWithRoom M τ e → U e = V e) → F.toFun U = F.toFun V

theorem hasShiftRoom_mono {τ₁ τ₂ : ℕ} (h : τ₁ ≤ τ₂) {F : PosObs M N}
    (hF : HasShiftRoom M τ₂ F) : HasShiftRoom M τ₁ F := by
  intro U V hUV
  apply hF U V
  intro e he
  apply hUV e
  unfold isPosEdgeWithRoom at he ⊢
  split_ifs at he ⊢ <;> omega

private theorem shiftEdge_pos_of_room {τ : ℕ} {e : Edge (2 * M)}
    (he : isPosEdgeWithRoom M τ e) :
    isPosEdge M (shiftEdge (τ : ZMod (2 * M)) e) := by
  rcases e with ⟨x, μ⟩
  have h2M : 0 < 2 * M := Nat.pos_of_ne_zero (NeZero.ne (2 * M))
  unfold isPosEdgeWithRoom at he
  dsimp only at he
  have hlt : (x 0).val + τ < 2 * M := by split_ifs at he <;> omega
  have hval : ((x 0 + (τ : ZMod (2 * M))).val) = (x 0).val + τ := by
    rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : τ < 2 * M),
      Nat.mod_eq_of_lt hlt]
  unfold isPosEdge
  simp only [shiftEdge, shiftSite, Function.update_self]
  rw [hval]
  split_ifs at he ⊢ <;> omega

/-- Time-shifted positive-half observable `T(τ) F` for `F` with room `τ`. -/
def shiftObs (τ : ℕ) (F : PosObs M N) (hF : HasShiftRoom M τ F) : PosObs M N where
  toFun U := F.toFun (suShift (τ : ZMod (2 * M)) U)
  continuous_toFun := F.continuous_toFun.comp (continuous_suShift (τ : ZMod (2 * M)))
  supported U V hUV := by
    apply hF
    intro e he
    exact hUV (shiftEdge (τ : ZMod (2 * M)) e) (shiftEdge_pos_of_room he)

/-- Semigroup law for `shiftObs`: `T(τ)(T(σ) F) = T(τ + σ) F`. -/
theorem shiftObs_add (τ σ : ℕ) (F : PosObs M N)
    (hF : HasShiftRoom M (τ + σ) F)
    (hFσ : HasShiftRoom M σ F)
    (hTσ : HasShiftRoom M τ (shiftObs σ F hFσ)) :
    shiftObs τ (shiftObs σ F hFσ) hTσ = shiftObs (τ + σ) F hF := by
  ext U
  simp only [shiftObs, suShift_add, Nat.cast_add, add_comm]

theorem shiftObs_hasRoom (τ σ : ℕ) (F : PosObs M N) (hF : HasShiftRoom M (τ + σ) F) :
    HasShiftRoom M τ (shiftObs σ F (hasShiftRoom_mono (Nat.le_add_left σ τ) hF)) := by
  intro U V hUV
  simp only [shiftObs]
  apply hF
  intro e he
  apply hUV (shiftEdge (σ : ZMod (2 * M)) e)
  rcases e with ⟨x, μ⟩
  unfold isPosEdgeWithRoom at he
  dsimp only at he
  have hlt : (x 0).val + σ < 2 * M := by split_ifs at he <;> omega
  have hval : ((x 0 + (σ : ZMod (2 * M))).val) = (x 0).val + σ := by
    rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : σ < 2 * M),
      Nat.mod_eq_of_lt hlt]
  unfold isPosEdgeWithRoom
  simp only [shiftEdge, shiftSite, Function.update_self]
  rw [hval]
  split_ifs at he ⊢ <;> omega

/-- **TM3 (complex OS form):** `⟨T(τ) F, G⟩_OS = ⟨F, T(τ) G⟩_OS`. -/
theorem osInner_shift_symm (β : ℝ) (τ : ℕ)
    (F G : PosObs M N) (hF : HasShiftRoom M τ F) (hG : HasShiftRoom M τ G) :
    osInner β (shiftObs τ F hF) G = osInner β F (shiftObs τ G hG) := by
  apply Complex.ext
  · simp only [osInner, shiftObs]
    rw [osBilinReal_shift_symm β (τ : ZMod (2 * M)) (fun U => (F.toFun U).re) (fun U => (G.toFun U).re),
      osBilinReal_shift_symm β (τ : ZMod (2 * M)) (fun U => (F.toFun U).im) (fun U => (G.toFun U).im)]
  · simp only [osInner, shiftObs]
    rw [osBilinReal_shift_symm β (τ : ZMod (2 * M)) (fun U => (F.toFun U).re) (fun U => (G.toFun U).im),
      osBilinReal_shift_symm β (τ : ZMod (2 * M)) (fun U => (F.toFun U).im) (fun U => (G.toFun U).re)]

/-- **TM4 (norm identity):** `⟨T(τ) F, T(τ) F⟩_OS = ⟨F, T(2τ) F⟩_OS`. -/
theorem osInner_shift_norm_sq (β : ℝ) (τ : ℕ)
    (F : PosObs M N) (h2 : HasShiftRoom M (τ + τ) F) :
    osInner β (shiftObs τ F (hasShiftRoom_mono (Nat.le_add_left τ τ) h2))
      (shiftObs τ F (hasShiftRoom_mono (Nat.le_add_left τ τ) h2)) =
      osInner β F (shiftObs (τ + τ) F h2) := by
  have h1 := hasShiftRoom_mono (Nat.le_add_left τ τ) h2
  have hT := shiftObs_hasRoom τ τ F h2
  rw [osInner_shift_symm β τ F (shiftObs τ F h1) h1 hT, shiftObs_add τ τ F h2 h1 hT]

/-- **TM4 (null-cone preservation):** If `Re ⟨F, F⟩_OS = 0` and `F` has room `2τ`,
then `Re ⟨T(τ) F, T(τ) F⟩_OS = 0`. -/
theorem osNull_shift_preserve {β : ℝ} (hβ : 0 ≤ β) (τ : ℕ)
    (F : PosObs M N) (h2 : HasShiftRoom M (τ + τ) F)
    (hnull : (osInner β F F).re = 0) :
    (osInner β (shiftObs τ F (hasShiftRoom_mono (Nat.le_add_left τ τ) h2))
      (shiftObs τ F (hasShiftRoom_mono (Nat.le_add_left τ τ) h2))).re = 0 := by
  rw [osInner_shift_norm_sq β τ F h2]
  have h0 := osInner_eq_zero_of_self_eq_zero hβ hnull (shiftObs (τ + τ) F h2)
  rw [h0, Complex.zero_re]

/-- Submodule of positive-half observables with room for a `2τ` time-shift. -/
def shiftDomSubmodule (M N τ : ℕ) [NeZero (2 * M)] : Submodule ℂ (PosObs M N) where
  carrier := { F | HasShiftRoom M (τ + τ) F }
  zero_mem' := fun _ _ _ => rfl
  add_mem' {F G} hF hG U V hUV := by
    change F.toFun U + G.toFun U = F.toFun V + G.toFun V
    rw [hF U V hUV, hG U V hUV]
  smul_mem' c {F} hF U V hUV := by
    change c * F.toFun U = c * F.toFun V
    rw [hF U V hUV]

/-- **TM5 (quotient descent):** Well-defined transfer operator on the `shiftDomSubmodule`
image in `OSPreHilbert M N hβ`. -/
theorem osTransfer_quot_wellDefined {β : ℝ} (hβ : 0 ≤ β) (τ : ℕ)
    {F G : PosObs M N} (hF : HasShiftRoom M (τ + τ) F) (hG : HasShiftRoom M (τ + τ) G)
    (heq : (Submodule.Quotient.mk F : OSPreHilbert M N hβ) = Submodule.Quotient.mk G) :
    (Submodule.Quotient.mk (shiftObs τ F (hasShiftRoom_mono (Nat.le_add_left τ τ) hF)) :
      OSPreHilbert M N hβ) =
    Submodule.Quotient.mk (shiftObs τ G (hasShiftRoom_mono (Nat.le_add_left τ τ) hG)) := by
  have hdiff_null : (osInner β (F - G) (F - G)).re = 0 :=
    (Submodule.Quotient.eq (osNullSubmodule M N hβ)).mp heq
  have hdiff_room : HasShiftRoom M (τ + τ) (F - G) := by
    intro U V hUV
    change F.toFun U - G.toFun U = F.toFun V - G.toFun V
    rw [hF U V hUV, hG U V hUV]
  have hTnull := osNull_shift_preserve hβ τ (F - G) hdiff_room hdiff_null
  have hsub : shiftObs τ (F - G) (hasShiftRoom_mono (Nat.le_add_left τ τ) hdiff_room) =
      shiftObs τ F (hasShiftRoom_mono (Nat.le_add_left τ τ) hF) -
      shiftObs τ G (hasShiftRoom_mono (Nat.le_add_left τ τ) hG) := by
    ext U; rfl
  rw [hsub] at hTnull
  exact (Submodule.Quotient.eq (osNullSubmodule M N hβ)).mpr hTnull

/-- Domain in `OSPreHilbert M N hβ` of classes admitting a `2τ`-room representative. -/
noncomputable def OSPreShiftDom (M N : ℕ) [NeZero (2 * M)] {β : ℝ} (hβ : 0 ≤ β) (τ : ℕ) :
    Submodule ℂ (OSPreHilbert M N hβ) :=
  (shiftDomSubmodule M N τ).map (osNullSubmodule M N hβ).mkQ

/-- Descended transfer operator `T̄(τ)` on `OSPreShiftDom M N hβ τ`. -/
noncomputable def osTransferBar {β : ℝ} (hβ : 0 ≤ β) (τ : ℕ)
    (x : OSPreShiftDom M N hβ τ) : OSPreHilbert M N hβ :=
  let h := x.property
  let F := h.choose
  let hF : HasShiftRoom M (τ + τ) F := h.choose_spec.1
  Submodule.Quotient.mk (shiftObs τ F (hasShiftRoom_mono (Nat.le_add_left τ τ) hF))

theorem osTransferBar_mk {β : ℝ} (hβ : 0 ≤ β) (τ : ℕ)
    (F : PosObs M N) (hF : HasShiftRoom M (τ + τ) F) :
    osTransferBar hβ τ
      ⟨Submodule.Quotient.mk F, ⟨F, hF, rfl⟩⟩ =
    Submodule.Quotient.mk (shiftObs τ F (hasShiftRoom_mono (Nat.le_add_left τ τ) hF)) := by
  unfold osTransferBar
  set h : (Submodule.Quotient.mk F : OSPreHilbert M N hβ) ∈ OSPreShiftDom M N hβ τ := ⟨F, hF, rfl⟩
  exact osTransfer_quot_wellDefined hβ τ h.choose_spec.1 hF h.choose_spec.2

/-- **TM5 (symmetry on the quotient):** `⟨T̄(τ) x, y⟩_OS = ⟨x, T̄(τ) y⟩_OS`. -/
theorem osTransferBar_symm {β : ℝ} (hβ : 0 ≤ β) (τ : ℕ)
    (x y : OSPreShiftDom M N hβ τ) :
    osPreInner hβ (osTransferBar hβ τ x) y.val =
      osPreInner hβ x.val (osTransferBar hβ τ y) := by
  rcases x with ⟨x, F, hF, rfl⟩
  rcases y with ⟨y, G, hG, rfl⟩
  change osPreInner hβ (osTransferBar hβ τ ⟨Submodule.Quotient.mk F, ⟨F, hF, rfl⟩⟩)
      (Submodule.Quotient.mk G) =
    osPreInner hβ (Submodule.Quotient.mk F)
      (osTransferBar hβ τ ⟨Submodule.Quotient.mk G, ⟨G, hG, rfl⟩⟩)
  rw [osTransferBar_mk hβ τ F hF, osTransferBar_mk hβ τ G hG]
  exact osInner_shift_symm β τ F G
    (hasShiftRoom_mono (Nat.le_add_left τ τ) hF)
    (hasShiftRoom_mono (Nat.le_add_left τ τ) hG)

end TransferOS

end YangMills.DualBook
