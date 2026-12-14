/-
  R354 — THE FIBER-CONDITIONAL KERNEL
  (THE TWENTY-THIRD INFINITE-VOLUME STONE).

  1. FIBER OBJECT & COUNT (§1): `r354_fiber`, `r354_fiber_mem`,
     `r354_fiber_card`.
  2. CONDITIONAL KERNEL (§2): `r354_conditional`, `r354_conditional_mass`,
     `r354_conditional_class`.
  3. DISINTEGRATION / DLR TOWER SEAL (§3): `r354_conditional_expectation`.

  Baseline: 9c01b72 (R353 GaugeWhole green, 168/168, 0 warnings,
  7/7 notary clean). Target: 169/169.
-/

import YangMills.DualBook.GaugeWhole

noncomputable section
open scoped Classical
namespace GaugeConditional
open NonabelianWilson TimeReflection WilsonChannel OSAssembly MixedPlane VolumeUniform
open CylinderConsistency CylinderZMod CylinderFraction CylinderPushforward CylinderState
open CylinderFamily CylinderWeight CylinderFlow CylinderSemigroup PlaquetteFlow PlaquetteAction
open PlaquetteStabilizer ConnectivityCut GaugeQuotient GaugeMeasure GaugeProb GaugeLaplace
open GaugeGibbs GaugeFree GaugeUniform GaugeWhole

/-! ### 0. Width positivity, cast rectangle, closing book, and shift injectivity -/

/-- THE GAUGE-WIDTH IS POSITIVE (private): `0 < M` in ℝ. -/
private theorem r354_M_pos {M : ℕ} [NeZero M] :
    (0 : ℝ) < (M : ℝ) :=
  Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))

/-- THE CAST RECTANGLE (private): `card G = card Q * M` in ℝ. -/
private theorem r354_cast_split {M : ℕ} [NeZero M] :
    (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ)
      = (Fintype.card (r346_classes M) : ℝ) * (M : ℝ) := by
  rw [← Nat.cast_mul, r346_quotient_card]

/-- THE CLOSING BOOK (private): `(1/M) * X * (1/card Q) = X * (1/card G)`. -/
private theorem r354_close {M : ℕ} [NeZero M] (X : ℝ) :
    (1 / (M : ℝ)) * X * (1 / (Fintype.card (r346_classes M) : ℝ))
      = X * (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ)) := by
  rw [one_div, one_div, one_div, r354_cast_split, mul_inv]
  ring

/-- THE CONSTANT-SHIFT INJECTIVITY (private). -/
private theorem r354_shift_inj {M : ℕ} [NeZero M]
    (g₀ : (Fin 4 → ZMod M) → ZMod M) {c c' : ZMod M}
    (h : g₀ + (fun _ => c) = g₀ + (fun _ => c')) : c = c' := by
  have h0 : g₀ 0 + c = g₀ 0 + c' := congrFun h 0
  exact add_left_cancel h0

/-! ### 1. The fiber: certified object, membership, and uniform width M -/

/-- THE FIBER OF A CLASS (§1's new object): Finset of gauges whose class is `q`. -/
def r354_fiber {M : ℕ} [NeZero M] (q : r346_classes M) :
    Finset ((Fin 4 → ZMod M) → ZMod M) :=
  Finset.filter (fun g => Quotient.mk (r346_setoid M) g = q) Finset.univ

/-- THE MEMBERSHIP CARD (§1's first law): `g ∈ fiber q ↔ π g = q`. -/
theorem r354_fiber_mem {M : ℕ} [NeZero M] (q : r346_classes M)
    (g : (Fin 4 → ZMod M) → ZMod M) :
    g ∈ r354_fiber q ↔ Quotient.mk (r346_setoid M) g = q := by
  simp only [r354_fiber, Finset.mem_filter, Finset.mem_univ, true_and]

/-- THE FIBERS OF DISTINCT CLASSES ARE DISJOINT (private). -/
private theorem r354_fiber_disj {M : ℕ} [NeZero M]
    {q q' : r346_classes M} (hne : q ≠ q') :
    Disjoint (r354_fiber q) (r354_fiber q') :=
  Finset.disjoint_right.mpr fun g hg2 hg1 =>
    hne (((r354_fiber_mem q g).mp hg1).symm.trans ((r354_fiber_mem q' g).mp hg2))

/-- THE FIBER IS THE CONSTANT-SHIFT IMAGE (private). -/
private theorem r354_fiber_eq_image {M : ℕ} [NeZero M] (q : r346_classes M)
    (g₀ : (Fin 4 → ZMod M) → ZMod M)
    (hg₀ : Quotient.mk (r346_setoid M) g₀ = q) :
    r354_fiber q
      = Finset.image (fun c : ZMod M => g₀ + (fun _ => c)) Finset.univ := by
  ext g
  simp only [r354_fiber, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_image]
  constructor
  · intro hcl
    obtain ⟨c, hc⟩ := Quotient.exact (hg₀.trans hcl.symm)
    exact ⟨c, by ext x; simp [hc]⟩
  · rintro ⟨c, rfl⟩
    have hshift : Quotient.mk (r346_setoid M) g₀
        = Quotient.mk (r346_setoid M) (g₀ + (fun _ => c)) :=
      Quotient.sound ⟨c, rfl⟩
    rw [← hshift]
    exact hg₀

/-- THE FIBER SEAL (§1's named card): `(fiber q).card = M` for every class. -/
theorem r354_fiber_card {M : ℕ} [NeZero M] (q : r346_classes M) :
    (r354_fiber q).card = M := by
  obtain ⟨g₀, hg₀⟩ := Quotient.exists_rep q
  rw [r354_fiber_eq_image q g₀ hg₀,
    Finset.card_image_of_injective Finset.univ (fun _ _ h => r354_shift_inj g₀ h),
    Finset.card_univ, ZMod.card M]

/-! ### 2. The conditional kernel: DLR operator, mass, and class-book pricing -/

/-- THE FIBER-CONDITIONAL KERNEL (§2's instrument): `γ_q(H) := (1/M) * ∑_{g ∈ fiber q} H g`. -/
def r354_conditional {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) (q : r346_classes M) : ℝ :=
  (1 / (M : ℝ)) * ∑ g ∈ r354_fiber q, H g

/-- THE MASS SEAL (§2's first law): `γ_q(1) = 1`. -/
theorem r354_conditional_mass {M : ℕ} [NeZero M] (q : r346_classes M) :
    r354_conditional (fun _ => (1 : ℝ)) q = 1 := by
  simp only [r354_conditional]
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, r354_fiber_card, one_div,
    inv_mul_cancel₀ (ne_of_gt (r354_M_pos (M := M)))]

/-- THE CLASS-BOOK PRICING (§2's second law): `γ_q(F ∘ π) = F q`. -/
theorem r354_conditional_class {M : ℕ} [NeZero M] (F : r346_classes M → ℝ)
    (q : r346_classes M) :
    r354_conditional (fun g => F (Quotient.mk (r346_setoid M) g)) q
      = F q := by
  simp only [r354_conditional]
  rw [Finset.sum_congr rfl
      (fun g (hg : g ∈ r354_fiber q) => by rw [(r354_fiber_mem q g).mp hg]),
    Finset.sum_const, nsmul_eq_mul, r354_fiber_card, ← mul_assoc, one_div,
    inv_mul_cancel₀ (ne_of_gt (r354_M_pos (M := M))), one_mul]

/-! ### 3. The disintegration seal: partition book and DLR tower law -/

/-- THE PARTITION BOOK (private): summing over all fibers sums the group once. -/
private theorem r354_partition {M : ℕ} [NeZero M]
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) :
    ∑ q : r346_classes M, ∑ g ∈ r354_fiber q, H g
      = ∑ g : (Fin 4 → ZMod M) → ZMod M, H g := by
  have hdisj : Set.PairwiseDisjoint
      ((Finset.univ : Finset (r346_classes M)) : Set (r346_classes M))
      (r354_fiber (M := M)) :=
    fun _ _ _ _ hne => r354_fiber_disj hne
  have hcover : (Finset.univ.biUnion (r354_fiber (M := M)) :
      Finset ((Fin 4 → ZMod M) → ZMod M))
      = (Finset.univ : Finset ((Fin 4 → ZMod M) → ZMod M)) := by
    ext g
    exact ⟨fun _ => Finset.mem_univ g, fun _ => Finset.mem_biUnion.mpr
      ⟨Quotient.mk (r346_setoid M) g, Finset.mem_univ _,
        (r354_fiber_mem (Quotient.mk (r346_setoid M) g) g).mpr rfl⟩⟩
  have h1 : ∑ g : (Fin 4 → ZMod M) → ZMod M, H g
      = ∑ g ∈ (Finset.univ.biUnion (r354_fiber (M := M)) :
          Finset ((Fin 4 → ZMod M) → ZMod M)), H g := by
    rw [hcover]
  have h2 : ∑ g ∈ (Finset.univ.biUnion (r354_fiber (M := M)) :
          Finset ((Fin 4 → ZMod M) → ZMod M)), H g
      = ∑ q ∈ (Finset.univ : Finset (r346_classes M)),
          ∑ g ∈ r354_fiber q, H g :=
    Finset.sum_biUnion hdisj
  exact (h1.trans h2).symm

/-- THE DISINTEGRATION SEAL (§3's capstone): `∑_g H g * w_t(g) = E_t[γ_·(H)]`. -/
theorem r354_conditional_expectation {M : ℕ} [NeZero M] (φ : ZMod M → ℝ)
    (A : (Fin 4 → ZMod M) → Fin 4 → ZMod M) (t : ℝ)
    (H : ((Fin 4 → ZMod M) → ZMod M) → ℝ) :
    ∑ g : (Fin 4 → ZMod M) → ZMod M, H g * r353_gibbs_whole φ A t g
      = r350_gexp φ A t (fun q => r354_conditional H q) := by
  have hL : ∑ g : (Fin 4 → ZMod M) → ZMod M, H g * r353_gibbs_whole φ A t g
      = ∑ g : (Fin 4 → ZMod M) → ZMod M,
          H g * (1 / (Fintype.card ((Fin 4 → ZMod M) → ZMod M) : ℝ)) :=
    Finset.sum_congr rfl fun _ _ => by rw [r353_gibbs_whole_uniform]
  have hR : r350_gexp φ A t (fun q => r354_conditional H q)
      = ∑ q : r346_classes M,
          r354_conditional H q * (1 / (Fintype.card (r346_classes M) : ℝ)) := by
    simp only [r350_gexp]
    exact Finset.sum_congr rfl fun _ _ => by rw [r352_gibbs_uniform]
  have hK : ∑ q : r346_classes M, r354_conditional H q
      = (1 / (M : ℝ))
          * ∑ g : (Fin 4 → ZMod M) → ZMod M, H g := by
    simp only [r354_conditional]
    rw [← Finset.mul_sum, r354_partition]
  rw [hR, ← Finset.sum_mul, hK, hL, ← Finset.sum_mul,
    r354_close (M := M) (∑ g : (Fin 4 → ZMod M) → ZMod M, H g)]

end GaugeConditional
end
