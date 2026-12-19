/-
  R403 — THE COMPACTNESS STONE
  (THE SEVENTY-SECOND INFINITE-VOLUME STONE; 218TH MODULE.)

  1. THE ABSTRACT INFINITY LEMMA (§1): `r403_Desc`, `r403_infinity_lemma`.
  2. THE DIVISIBILITY LADDER (§2): `r403_lad`, `r403_lad_cofinal`.
  3. THE CHAIN & THREAD PROJECTION (§3): `r403_chain_dvd_le`, `r403_thread_proj`.
  4. THE COHERENT ASSEMBLY (§4): `r403_thread_of_coherent`, `r403_thread_of_config`.
  5. THE FINITE SUBCOVER (§5): `r403_finite_subcover`.
  6. THE COUNTING ALGEBRA (§6): `r403_fiber_card`, `r403_total_card`,
     `r403_ofReal_div`, `r403_uniform_pmf_val`, `r403_uniform_mass`.
  7. THE σ-RIDER DISCHARGED (§7): `r403_sigmaRider_uniform`.
  8. THE FIBER RIDER & UNCONDITIONAL EXTENSION (§8): `r403_fiberRider_uniform`,
     `r403_mu_box_eq`, `r403_mu_cyl_eq`, `r403_mu_univ`, `r403_mu_unique`.

  Baseline: 180c283 (R402 GaugeCylinderCaratheodory green, 217/217, 0 warnings,
  9/9 notary clean). Target: 218/218.
-/

import YangMills.DualBook.GaugeCylinderCaratheodory
import Mathlib

noncomputable section
open scoped Classical ENNReal
namespace GaugeCylinderCompact
open GaugeThread GaugeCylinderMeasure GaugeCylinderMarginal GaugeCylinderFiber
  GaugeCylinderProjective GaugeCylinderPremeasure GaugeCylinderAlgebra
  GaugeCylinderOuter GaugeCylinderCaratheodory MeasureTheory

/-! ### 1. The abstract infinity lemma -/

inductive r403_Desc {X : ℕ → Type} (r : ∀ n, X (n + 1) → X n) :
    ∀ {n m : ℕ}, X n → X m → Prop
  | refl {n : ℕ} {x : X n} : r403_Desc r x x
  | step {n m : ℕ} {x : X n} {y : X (m + 1)}
      (h : r403_Desc r x (r m y)) : r403_Desc r x y

theorem r403_Desc_level {X : ℕ → Type} (r : ∀ n, X (n + 1) → X n)
    {n m : ℕ} {x : X n} {y : X m} (hd : r403_Desc r x y) : n ≤ m := by
  induction hd with
  | refl => exact Nat.le_refl _
  | @step _ _ _ _ ih => exact Nat.le_succ_of_le ih

theorem r403_Desc_same {X : ℕ → Type} (r : ∀ n, X (n + 1) → X n)
    {n : ℕ} {x y : X n} (hd : r403_Desc r x y) : x = y := by
  cases hd with
  | refl => rfl
  | step h => exact absurd (r403_Desc_level r h) (by omega)

theorem r403_Desc_mem {X : ℕ → Type} (r : ∀ n, X (n + 1) → X n)
    (T : ∀ n, Finset (X n)) (hpar : ∀ n, ∀ y ∈ T (n + 1), r n y ∈ T n)
    {n m : ℕ} {x : X n} {y : X m}
    (hd : r403_Desc r x y) (hy : y ∈ T m) : x ∈ T n := by
  revert hy
  induction hd with
  | refl => intro hy; exact hy
  | @step m' _ y' _ ih => intro hy; exact ih (hpar m' y' hy)

theorem r403_Desc_total {X : ℕ → Type} (r : ∀ n, X (n + 1) → X n)
    (n k : ℕ) (y : X (n + k)) :
    ∃ x : X n, r403_Desc r x y := by
  induction k with
  | zero => exact ⟨y, r403_Desc.refl⟩
  | succ k ih =>
      obtain ⟨x, hx⟩ := ih (r (n + k) y)
      exact ⟨x, r403_Desc.step hx⟩

theorem r403_Desc_mid {X : ℕ → Type} (r : ∀ n, X (n + 1) → X n)
    (n k m : ℕ) (hk : n + k ≤ m) {x : X n} {y : X m}
    (hd : r403_Desc r x y) :
    ∃ w : X (n + k), r403_Desc r x w ∧ r403_Desc r w y := by
  revert hk
  induction hd with
  | refl =>
      intro hk
      have hk0 : k = 0 := by omega
      subst hk0
      exact ⟨_, r403_Desc.refl, r403_Desc.refl⟩
  | @step m' _ y' h ih =>
      intro hk
      by_cases hEq : n + k = m' + 1
      · rw [hEq]
        exact ⟨y', r403_Desc.step h, r403_Desc.refl⟩
      · obtain ⟨w, hw1, hw2⟩ := ih (by omega)
        exact ⟨w, hw1, r403_Desc.step hw2⟩

theorem r403_Desc_child {X : ℕ → Type} (r : ∀ n, X (n + 1) → X n)
    (n m : ℕ) (hm : n + 1 ≤ m) {x : X n} {y : X m}
    (hd : r403_Desc r x y) :
    ∃ z : X (n + 1), r n z = x ∧ r403_Desc r z y := by
  revert hm
  induction hd with
  | refl => intro hm; exact absurd hm (by omega)
  | @step m' _ y' h ih =>
      intro hm
      by_cases hle : n + 1 ≤ m'
      · obtain ⟨z, hz, hdz⟩ := ih hle
        exact ⟨z, hz, r403_Desc.step hdz⟩
      · have hm' : m' = n := by omega
        subst hm'
        have hx := r403_Desc_same r h
        exact ⟨y', hx.symm, r403_Desc.refl⟩

theorem r403_infinity_lemma
    {X : ℕ → Type} (r : ∀ n, X (n + 1) → X n)
    (T : ∀ n, Finset (X n))
    (hpar : ∀ n, ∀ y ∈ T (n + 1), r n y ∈ T n)
    (hne : ∀ n, (T n).Nonempty) :
    ∃ x : ∀ n, X n, ∀ n, x n ∈ T n ∧ r n (x (n + 1)) = x n := by
  classical
  set S : ∀ n, Finset (X n) := fun n =>
    (T n).filter (fun x => ∀ k, ∃ y ∈ T (n + k), r403_Desc r x y)
  have hmemS : ∀ (n : ℕ) (x : X n), x ∈ S n ↔
      x ∈ T n ∧ ∀ k, ∃ y ∈ T (n + k), r403_Desc r x y :=
    fun _ _ => Finset.mem_filter
  have htail : ∀ (n : ℕ) (x : X n), x ∈ T n →
      (∃ k, ¬ ∃ y ∈ T (n + k), r403_Desc r x y) →
      ∃ k, ∀ j, k ≤ j → ¬ ∃ y ∈ T (n + j), r403_Desc r x y := by
    intro n x _ hx
    obtain ⟨k₀, hk₀⟩ := hx
    refine ⟨k₀, fun j hj hy => ?_⟩
    obtain ⟨y, hyT, hyD⟩ := hy
    obtain ⟨w, hwD, hw2⟩ := r403_Desc_mid r n k₀ (n + j) (by omega) hyD
    have hwT : w ∈ T (n + k₀) := r403_Desc_mem r T hpar hw2 hyT
    exact hk₀ ⟨w, hwT, hwD⟩
  have hSne : ∀ n, (S n).Nonempty := by
    intro n
    by_contra hE
    have hfail : ∀ x : X n, x ∈ T n →
        ∃ k, ∀ j, k ≤ j → ¬ ∃ y ∈ T (n + j), r403_Desc r x y := by
      intro x hxT
      have hxS : x ∉ S n := fun hIn => hE ⟨x, hIn⟩
      have hnp : ¬ (∀ k, ∃ y ∈ T (n + k), r403_Desc r x y) :=
        fun hpred => hxS ((hmemS n x).mpr ⟨hxT, hpred⟩)
      exact htail n x hxT (Classical.not_forall.mp hnp)
    have hbound : ∀ F : Finset (X n), F ⊆ T n →
        ∃ B, ∀ x ∈ F, ∀ j, B ≤ j →
        ¬ ∃ y ∈ T (n + j), r403_Desc r x y := by
      intro F
      induction F using Finset.induction_on with
      | empty => intro _; exact ⟨0, by simp⟩
      | @insert x' F' _ ih =>
          intro hsub
          obtain ⟨B, hB⟩ := ih (fun w hw => hsub (Finset.mem_insert_of_mem hw))
          obtain ⟨kx, hkx⟩ := hfail x' (hsub (Finset.mem_insert_self x' F'))
          refine ⟨max B kx, ?_⟩
          intro w hw j hj
          rcases Finset.mem_insert.mp hw with hw' | hw'
          · subst hw'
            exact hkx j (by omega)
          · exact hB w hw' j (by omega)
    obtain ⟨B, hB⟩ := hbound (T n) (fun _ hw => hw)
    obtain ⟨y, hy⟩ := hne (n + B)
    obtain ⟨x, hx⟩ := r403_Desc_total r n B y
    have hxT : x ∈ T n := r403_Desc_mem r T hpar hx hy
    exact hB x hxT B (Nat.le_refl B) ⟨y, hy, hx⟩
  have hchild : ∀ (n : ℕ) (x : X n), x ∈ S n →
      ∃ z ∈ S (n + 1), r n z = x := by
    intro n x hx
    by_contra hcon
    push Not at hcon
    have hfail : ∀ z : X (n + 1), z ∈ T (n + 1) → r n z = x →
        ∃ k, ∀ j, k ≤ j → ¬ ∃ y ∈ T (n + 1 + j), r403_Desc r z y := by
      intro z hzT hzr
      have hzS : z ∉ S (n + 1) := fun hzS' => hcon z hzS' hzr
      have hnp : ¬ (∀ k, ∃ y ∈ T (n + 1 + k), r403_Desc r z y) :=
        fun hpred => hzS ((hmemS (n + 1) z).mpr ⟨hzT, hpred⟩)
      exact htail (n + 1) z hzT (Classical.not_forall.mp hnp)
    have hbound : ∀ F : Finset (X (n + 1)),
        F ⊆ (T (n + 1)).filter (fun z => r n z = x) →
        ∃ B, ∀ z ∈ F, ∀ j, B ≤ j →
        ¬ ∃ y ∈ T (n + 1 + j), r403_Desc r z y := by
      intro F
      induction F using Finset.induction_on with
      | empty => intro _; exact ⟨0, by simp⟩
      | @insert z' F' _ ih =>
          intro hsub
          obtain ⟨B, hB⟩ := ih (fun w hw => hsub (Finset.mem_insert_of_mem hw))
          obtain ⟨hz'T, hz'r⟩ :=
            Finset.mem_filter.mp (hsub (Finset.mem_insert_self z' F'))
          obtain ⟨kz, hkz⟩ := hfail z' hz'T hz'r
          refine ⟨max B kz, ?_⟩
          intro w hw j hj
          rcases Finset.mem_insert.mp hw with hw' | hw'
          · subst hw'
            exact hkz j (by omega)
          · exact hB w hw' j (by omega)
    obtain ⟨B, hB⟩ :=
      hbound ((T (n + 1)).filter (fun z => r n z = x)) (fun _ hw => hw)
    obtain ⟨y, hyT, hyD⟩ := ((hmemS n x).mp hx).2 (B + 1)
    obtain ⟨z, hz, hzD⟩ := r403_Desc_child r n (n + (B + 1)) (by omega) hyD
    have hzT : z ∈ T (n + 1) := r403_Desc_mem r T hpar hzD hyT
    have hzc : z ∈ (T (n + 1)).filter (fun z => r n z = x) :=
      Finset.mem_filter.mpr ⟨hzT, hz⟩
    have hkill : ∀ {m : ℕ} (y' : X m), y' ∈ T m → r403_Desc r z y' →
        m = n + 1 + B → False := by
      intro m y' hy'T hy'D hm
      subst hm
      exact hB z hzc B (Nat.le_refl B) ⟨y', hy'T, hy'D⟩
    exact hkill y hyT hzD (by omega)
  have hchildTot : ∀ (n : ℕ) (x : X n),
      ∃ z : X (n + 1), x ∈ S n → z ∈ S (n + 1) ∧ r n z = x := by
    intro n x
    by_cases hx : x ∈ S n
    · obtain ⟨z, hz, hzr⟩ := hchild n x hx
      exact ⟨z, fun _ => ⟨hz, hzr⟩⟩
    · obtain ⟨w, _⟩ := hne (n + 1)
      exact ⟨w, fun hx' => absurd hx' hx⟩
  choose ch hch using hchildTot
  obtain ⟨x₀, hx₀⟩ := hSne 0
  refine ⟨fun n => @Nat.rec (fun m => X m) x₀
      (fun k prev => ch k prev) n, fun n => ?_⟩
  have hval : ∀ m, @Nat.rec (fun k => X k) x₀
      (fun k prev => ch k prev) m ∈ S m := by
    intro m
    induction m with
    | zero => exact hx₀
    | succ m hm => exact (hch m _ hm).1
  refine ⟨((hmemS n _).mp (hval n)).1, ?_⟩
  exact (hch n _ (hval n)).2

/-! ### 2. The divisibility ladder -/

def r403_lad (P : ℕ) (vol : ℕ → ℕ) : ℕ → ℕ
  | 0 => P * 2
  | (n + 1) => r403_lad P vol n * vol n * (n + 2)

theorem r403_lad_pos (P : ℕ) (vol : ℕ → ℕ)
    (hP : 0 < P) (hvol : ∀ i, 0 < vol i) (n : ℕ) :
    0 < r403_lad P vol n := by
  induction n with
  | zero => show 0 < P * 2; omega
  | succ n ih =>
      show 0 < r403_lad P vol n * vol n * (n + 2)
      exact Nat.mul_pos (Nat.mul_pos ih (hvol n)) (by omega)

theorem r403_lad_chain (P : ℕ) (vol : ℕ → ℕ) (n : ℕ) :
    r403_lad P vol n ∣ r403_lad P vol (n + 1) := by
  show r403_lad P vol n ∣ r403_lad P vol n * vol n * (n + 2)
  exact ⟨vol n * (n + 2), by ring⟩

theorem r403_lad_base (P : ℕ) (vol : ℕ → ℕ) : P ∣ r403_lad P vol 0 :=
  ⟨2, rfl⟩

theorem r403_lad_mono (P : ℕ) (vol : ℕ → ℕ) {m n : ℕ} (h : m ≤ n) :
    r403_lad P vol m ∣ r403_lad P vol n := by
  induction n with
  | zero =>
      have hm : m = 0 := by omega
      subst hm
      exact Nat.dvd_refl _
  | succ n ih =>
      by_cases hle : m ≤ n
      · exact Nat.dvd_trans (ih hle) (r403_lad_chain P vol n)
      · have hm : m = n + 1 := by omega
        subst hm
        exact Nat.dvd_refl _

theorem r403_lad_vol (P : ℕ) (vol : ℕ → ℕ) (i : ℕ) :
    vol i ∣ r403_lad P vol (i + 1) := by
  show vol i ∣ r403_lad P vol i * vol i * (i + 2)
  exact ⟨r403_lad P vol i * (i + 2), by ring⟩

theorem r403_lad_cofinal (P : ℕ) (vol : ℕ → ℕ) (M : ℕ) (hM : 0 < M) :
    ∃ n, M ∣ r403_lad P vol n := by
  by_cases h1 : M = 1
  · subst h1
    exact ⟨0, Nat.one_dvd _⟩
  · refine ⟨M - 2 + 1, ?_⟩
    show M ∣ r403_lad P vol (M - 2) * vol (M - 2) * (M - 2 + 2)
    have hlast : M - 2 + 2 = M := by omega
    rw [hlast]
    exact ⟨r403_lad P vol (M - 2) * vol (M - 2), by ring⟩

/-! ### 3. The chain and the thread projection -/

theorem r403_chain_dvd_le (L : ℕ → ℕ) (hch : ∀ n, L n ∣ L (n + 1))
    {a b : ℕ} (hab : a ≤ b) : L a ∣ L b := by
  induction b with
  | zero =>
      have ha : a = 0 := by omega
      subst ha
      exact Nat.dvd_refl _
  | succ b ih =>
      by_cases h : a ≤ b
      · exact Nat.dvd_trans (ih h) (hch b)
      · have ha : a = b + 1 := by omega
        subst ha
        exact Nat.dvd_refl _

theorem r403_thread_proj (t : r397_Thread) {L L' : ℕ}
    [NeZero L] [NeZero L'] [Fact (L ∣ L')] :
    r394_cfgProj (L := L) (L' := L') (t.1 L') = t.1 L :=
  t.2 L L'

/-! ### 4. The coherent assembly -/

theorem r403_coh_down_lt
    (L : ℕ → ℕ) (hpos : ∀ n, 0 < L n) (hch : ∀ n, L n ∣ L (n + 1))
    (y : ∀ n, ((Fin 4 → ZMod (L n)) → ZMod (L n)))
    (hcoh : ∀ n, @r394_cfgProj (L n) (L (n + 1)) (⟨(hpos n).ne'⟩) (⟨(hpos (n + 1)).ne'⟩)
      (Fact.mk (hch n)) (y (n + 1)) = y n)
    {a b : ℕ} (hab : a < b) (hdvd : L a ∣ L b) :
    @r394_cfgProj (L a) (L b) (⟨(hpos a).ne'⟩) (⟨(hpos b).ne'⟩)
      (Fact.mk hdvd) (y b) = y a := by
  induction b with
  | zero => exact absurd hab (by omega)
  | succ b ih =>
      by_cases h : a = b
      · subst h
        exact hcoh a
      · have hab' : a < b := by omega
        have hdvd' : L a ∣ L b := r403_chain_dvd_le L hch (Nat.le_of_lt hab')
        have : NeZero (L a) := ⟨(hpos a).ne'⟩
        have : NeZero (L b) := ⟨(hpos b).ne'⟩
        have : NeZero (L (b + 1)) := ⟨(hpos (b + 1)).ne'⟩
        have : Fact (L a ∣ L b) := ⟨hdvd'⟩
        have : Fact (L b ∣ L (b + 1)) := ⟨hch b⟩
        have : Fact (L a ∣ L (b + 1)) := ⟨hdvd⟩
        have hstep : r394_cfgProj (L := L a) (L' := L (b + 1)) (y (b + 1))
            = r394_cfgProj (L := L a) (L' := L b)
                (r394_cfgProj (L := L b) (L' := L (b + 1)) (y (b + 1))) :=
          (congrFun r395_cfgProj_comp (y (b + 1))).symm
        change r394_cfgProj (L := L a) (L' := L (b + 1)) (y (b + 1)) = y a
        rw [hstep, hcoh b]
        exact ih hab' hdvd'

theorem r403_coh_reexpress
    (L : ℕ → ℕ) (hpos : ∀ n, 0 < L n) (hch : ∀ n, L n ∣ L (n + 1))
    (y : ∀ n, ((Fin 4 → ZMod (L n)) → ZMod (L n)))
    (hcoh : ∀ n, @r394_cfgProj (L n) (L (n + 1)) (⟨(hpos n).ne'⟩) (⟨(hpos (n + 1)).ne'⟩)
      (Fact.mk (hch n)) (y (n + 1)) = y n)
    (M : ℕ) (hMpos : 0 < M) (k k' : ℕ)
    (hMk : M ∣ L k) (hMk' : M ∣ L k') (hkk : k ≤ k') :
    @r394_cfgProj M (L k) (⟨hMpos.ne'⟩) (⟨(hpos k).ne'⟩) (Fact.mk hMk) (y k)
      = @r394_cfgProj M (L k') (⟨hMpos.ne'⟩) (⟨(hpos k').ne'⟩)
        (Fact.mk hMk') (y k') := by
  by_cases heq : k = k'
  · subst heq; rfl
  · have hlt : k < k' := by omega
    have hkkdvd : L k ∣ L k' := r403_chain_dvd_le L hch hkk
    have : NeZero M := ⟨hMpos.ne'⟩
    have : NeZero (L k) := ⟨(hpos k).ne'⟩
    have : NeZero (L k') := ⟨(hpos k').ne'⟩
    have : Fact (M ∣ L k) := ⟨hMk⟩
    have : Fact (L k ∣ L k') := ⟨hkkdvd⟩
    have : Fact (M ∣ L k') := ⟨hMk'⟩
    have hC : r394_cfgProj (L := L k) (L' := L k') (y k') = y k :=
      r403_coh_down_lt L hpos hch y hcoh hlt hkkdvd
    change r394_cfgProj (L := M) (L' := L k) (y k)
      = r394_cfgProj (L := M) (L' := L k') (y k')
    rw [← hC]
    exact congrFun r395_cfgProj_comp (y k')

theorem r403_thread_of_coherent
    (L : ℕ → ℕ) (hpos : ∀ n, 0 < L n) (hch : ∀ n, L n ∣ L (n + 1))
    (hcof : ∀ M, 0 < M → ∃ n, M ∣ L n)
    (y : ∀ n, ((Fin 4 → ZMod (L n)) → ZMod (L n)))
    (hcoh : ∀ n, @r394_cfgProj (L n) (L (n + 1)) (⟨(hpos n).ne'⟩) (⟨(hpos (n + 1)).ne'⟩)
      (Fact.mk (hch n)) (y (n + 1)) = y n) :
    ∃ t : r397_Thread, ∀ n, t.1 (L n) = y n := by
  have hchoice : ∀ M : ℕ, ∃ k, 0 < M → M ∣ L k := by
    intro M
    by_cases hM : 0 < M
    · obtain ⟨k, hk⟩ := hcof M hM
      exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun hM' => absurd hM' hM⟩
  choose kfun hk2 using hchoice
  let f : ∀ M : ℕ, ((Fin 4 → ZMod M) → ZMod M) := fun M =>
    if hM : 0 < M then
      @r394_cfgProj M (L (kfun M)) (⟨hM.ne'⟩) (⟨(hpos (kfun M)).ne'⟩)
        (Fact.mk (hk2 M hM)) (y (kfun M))
    else fun _ => 0
  refine ⟨⟨f, ?_⟩, ?_⟩
  · intro L' L'' _ _ _
    have hL' : 0 < L' := Nat.pos_of_ne_zero (NeZero.ne L')
    have hL'' : 0 < L'' := Nat.pos_of_ne_zero (NeZero.ne L'')
    set K₁ := kfun L'
    set K₂ := kfun L''
    set Kmax := max K₁ K₂
    have hK₁ : L' ∣ L Kmax :=
      Nat.dvd_trans (hk2 L' hL') (r403_chain_dvd_le L hch (Nat.le_max_left K₁ K₂))
    have hK₂ : L'' ∣ L Kmax :=
      Nat.dvd_trans (hk2 L'' hL'') (r403_chain_dvd_le L hch (Nat.le_max_right K₁ K₂))
    have hre1 : f L' = @r394_cfgProj L' (L Kmax) (⟨hL'.ne'⟩) (⟨(hpos Kmax).ne'⟩)
        (Fact.mk hK₁) (y Kmax) := by
      change (if h : 0 < L' then _ else _) = _
      rw [dite_eq_left_of_eq_true (eq_true hL')]
      exact r403_coh_reexpress L hpos hch y hcoh L' hL' K₁ Kmax
        (hk2 L' hL') hK₁ (Nat.le_max_left K₁ K₂)
    have hre2 : f L'' = @r394_cfgProj L'' (L Kmax) (⟨hL''.ne'⟩) (⟨(hpos Kmax).ne'⟩)
        (Fact.mk hK₂) (y Kmax) := by
      change (if h : 0 < L'' then _ else _) = _
      rw [dite_eq_left_of_eq_true (eq_true hL'')]
      exact r403_coh_reexpress L hpos hch y hcoh L'' hL'' K₂ Kmax
        (hk2 L'' hL'') hK₂ (Nat.le_max_right K₁ K₂)
    have : NeZero (L Kmax) := ⟨(hpos Kmax).ne'⟩
    have : Fact (L'' ∣ L Kmax) := ⟨hK₂⟩
    have : Fact (L' ∣ L Kmax) := ⟨hK₁⟩
    rw [hre2, hre1]
    exact congrFun r395_cfgProj_comp (y Kmax)
  · intro n
    set K₁ := kfun (L n)
    set Kmax := max K₁ (n + 1)
    have hK₁ : L n ∣ L Kmax :=
      Nat.dvd_trans (hk2 (L n) (hpos n)) (r403_chain_dvd_le L hch (Nat.le_max_left K₁ (n + 1)))
    have hre : f (L n) = @r394_cfgProj (L n) (L Kmax) (⟨(hpos n).ne'⟩) (⟨(hpos Kmax).ne'⟩)
        (Fact.mk hK₁) (y Kmax) := by
      change (if h : 0 < L n then _ else _) = _
      rw [dite_eq_left_of_eq_true (eq_true (hpos n))]
      exact r403_coh_reexpress L hpos hch y hcoh (L n) (hpos n) K₁ Kmax
        (hk2 (L n) (hpos n)) hK₁ (Nat.le_max_left K₁ (n + 1))
    show f (L n) = y n
    rw [hre]
    exact r403_coh_down_lt L hpos hch y hcoh (by omega : n < Kmax) hK₁

theorem r403_thread_of_config
    (L : ℕ → ℕ) (hpos : ∀ n, 0 < L n) (hch : ∀ n, L n ∣ L (n + 1))
    (hcof : ∀ M, 0 < M → ∃ n, M ∣ L n)
    (Q : ℕ) (hQ : 0 < Q) (hQL : Q ∣ L 0)
    (z : ((Fin 4 → ZMod Q) → ZMod Q)) :
    ∃ t : r397_Thread, t.1 Q = z := by
  have hNQ : NeZero Q := ⟨hQ.ne'⟩
  have hQLe : ∀ n, Q ∣ L n :=
    fun n => Nat.dvd_trans hQL (r403_chain_dvd_le L hch (Nat.zero_le n))
  set T : ∀ n, Finset ((Fin 4 → ZMod (L n)) → ZMod (L n)) := fun n =>
    let := (⟨(hpos n).ne'⟩ : NeZero (L n))
    (Finset.univ).filter (fun w => @r394_cfgProj Q (L n) hNQ
      (⟨(hpos n).ne'⟩) (Fact.mk (hQLe n)) w = z)
  have hne : ∀ n, (T n).Nonempty := by
    intro n
    have : NeZero (L n) := ⟨(hpos n).ne'⟩
    have : Fact (Q ∣ L n) := ⟨hQLe n⟩
    obtain ⟨w, hw⟩ := r394_cfgProj_surjective (L := Q) (L' := L n) z
    exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
  have hpar : ∀ n, ∀ w ∈ T (n + 1),
      @r394_cfgProj (L n) (L (n + 1)) (⟨(hpos n).ne'⟩) (⟨(hpos (n + 1)).ne'⟩)
        (Fact.mk (hch n)) w ∈ T n := by
    intro n w hw
    have : NeZero (L n) := ⟨(hpos n).ne'⟩
    have : NeZero (L (n + 1)) := ⟨(hpos (n + 1)).ne'⟩
    have : Fact (Q ∣ L n) := ⟨hQLe n⟩
    have : Fact (L n ∣ L (n + 1)) := ⟨hch n⟩
    have : Fact (Q ∣ L (n + 1)) := ⟨hQLe (n + 1)⟩
    have hwm := Finset.mem_filter.mp hw
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hcomp : r394_cfgProj (L := Q) (L' := L n)
        (r394_cfgProj (L := L n) (L' := L (n + 1)) w)
        = r394_cfgProj (L := Q) (L' := L (n + 1)) w :=
      congrFun r395_cfgProj_comp w
    change r394_cfgProj (L := Q) (L' := L n)
        (r394_cfgProj (L := L n) (L' := L (n + 1)) w) = z
    rw [hcomp]
    exact hwm.2
  obtain ⟨b, hb⟩ := r403_infinity_lemma
    (fun n w => @r394_cfgProj (L n) (L (n + 1)) (⟨(hpos n).ne'⟩)
      (⟨(hpos (n + 1)).ne'⟩) (Fact.mk (hch n)) w) T hpar hne
  obtain ⟨t, ht⟩ := r403_thread_of_coherent L hpos hch hcof b
    (fun n => (hb n).2)
  have : NeZero (L 1) := ⟨(hpos 1).ne'⟩
  have : Fact (Q ∣ L 1) := ⟨hQLe 1⟩
  have h2 : b 1 ∈ T 1 := (hb 1).1
  have h3 : r394_cfgProj (L := Q) (L' := L 1) (b 1) = z :=
    (Finset.mem_filter.mp h2).2
  have h4 : r394_cfgProj (L := Q) (L' := L 1) (t.1 (L 1)) = t.1 Q :=
    t.2 Q (L 1)
  refine ⟨t, ?_⟩
  rw [← h4, ht 1]
  exact h3

/-! ### 5. The finite subcover -/

theorem r403_finite_subcover {P : ℕ} [NeZero P]
    (a : Finset ((Fin 4 → ZMod P) → ZMod P)) (C : r401_Cover)
    (hsub : r401_box P a ⊆ r401_coverUnion C) :
    ∃ K : ℕ, r401_box P a ⊆ ⋃ i ∈ Finset.range (K + 1),
      r401_box (C.vol i) (C.fam i) := by
  classical
  have hPpos : 0 < P := Nat.pos_of_ne_zero (NeZero.ne P)
  have hvol : ∀ i, 0 < C.vol i :=
    fun i => Nat.pos_of_ne_zero (C.ne i).out
  set L : ℕ → ℕ := fun n => r403_lad P C.vol (n + 1)
  have hLpos : ∀ n, 0 < L n :=
    fun n => r403_lad_pos P C.vol hPpos hvol (n + 1)
  have hLch : ∀ n, L n ∣ L (n + 1) :=
    fun n => r403_lad_chain P C.vol (n + 1)
  have hLcof : ∀ M, 0 < M → ∃ n, M ∣ L n := by
    intro M hM
    obtain ⟨m, hm⟩ := r403_lad_cofinal P C.vol M hM
    exact ⟨m, Nat.dvd_trans hm (r403_lad_chain P C.vol m)⟩
  have hPn : ∀ n, P ∣ L n :=
    fun n => Nat.dvd_trans (r403_lad_base P C.vol)
      (r403_lad_mono P C.vol (Nat.zero_le (n + 1)))
  have hVin : ∀ (n i : ℕ), i < n + 1 → C.vol i ∣ L n :=
    fun n i hi =>
      Nat.dvd_trans (r403_lad_vol P C.vol i)
        (r403_lad_mono P C.vol (by omega))
  set T : ∀ n, Finset ((Fin 4 → ZMod (L n)) → ZMod (L n)) := fun n =>
    let := (⟨(hLpos n).ne'⟩ : NeZero (L n))
    (Finset.univ).filter (fun z =>
      @r394_cfgProj P (L n) inferInstance (⟨(hLpos n).ne'⟩)
        (Fact.mk (hPn n)) z ∈ a
      ∧ ∀ i, ∀ hlt : i < n + 1,
          @r394_cfgProj (C.vol i) (L n) (C.ne i) (⟨(hLpos n).ne'⟩)
            (Fact.mk (hVin n i hlt)) z ∉ C.fam i)
  have hpar : ∀ n, ∀ w ∈ T (n + 1),
      @r394_cfgProj (L n) (L (n + 1)) (⟨(hLpos n).ne'⟩)
        (⟨(hLpos (n + 1)).ne'⟩) (Fact.mk (hLch n)) w ∈ T n := by
    intro n w hw
    have : NeZero (L n) := ⟨(hLpos n).ne'⟩
    have : NeZero (L (n + 1)) := ⟨(hLpos (n + 1)).ne'⟩
    have : Fact (L n ∣ L (n + 1)) := ⟨hLch n⟩
    have : Fact (P ∣ L n) := ⟨hPn n⟩
    have : Fact (P ∣ L (n + 1)) := ⟨hPn (n + 1)⟩
    have hwm := Finset.mem_filter.mp hw
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, ?_⟩⟩
    · have hcomp : r394_cfgProj (L := P) (L' := L n)
          (r394_cfgProj (L := L n) (L' := L (n + 1)) w)
          = r394_cfgProj (L := P) (L' := L (n + 1)) w :=
        congrFun r395_cfgProj_comp w
      change r394_cfgProj (L := P) (L' := L n)
          (r394_cfgProj (L := L n) (L' := L (n + 1)) w) ∈ a
      rw [hcomp]
      exact hwm.2.1
    · intro i hlt
      have : NeZero (C.vol i) := C.ne i
      have : Fact (C.vol i ∣ L n) := ⟨hVin n i hlt⟩
      have : Fact (C.vol i ∣ L (n + 1)) := ⟨hVin (n + 1) i (by omega)⟩
      have hcomp : r394_cfgProj (L := C.vol i) (L' := L n)
          (r394_cfgProj (L := L n) (L' := L (n + 1)) w)
          = r394_cfgProj (L := C.vol i) (L' := L (n + 1)) w :=
        congrFun r395_cfgProj_comp w
      change r394_cfgProj (L := C.vol i) (L' := L n)
          (r394_cfgProj (L := L n) (L' := L (n + 1)) w) ∉ C.fam i
      rw [hcomp]
      exact hwm.2.2 i (by omega)
  by_cases hTall : ∀ n, (T n).Nonempty
  · obtain ⟨b, hb⟩ := r403_infinity_lemma
      (fun n w => @r394_cfgProj (L n) (L (n + 1)) (⟨(hLpos n).ne'⟩)
        (⟨(hLpos (n + 1)).ne'⟩) (Fact.mk (hLch n)) w) T hpar hTall
    obtain ⟨t, ht⟩ := r403_thread_of_coherent L hLpos hLch hLcof b
      (fun n => (hb n).2)
    have : NeZero (L 0) := ⟨(hLpos 0).ne'⟩
    have : Fact (P ∣ L 0) := ⟨hPn 0⟩
    have hta : t ∈ r401_box P a := by
      show t.1 P ∈ a
      rw [← r403_thread_proj (L := P) (L' := L 0) t, ht 0]
      exact (Finset.mem_filter.mp ((hb 0).1)).2.1
    have hdodge : ∀ i : ℕ, t.1 (C.vol i) ∉ C.fam i := by
      intro i
      have : NeZero (C.vol i) := C.ne i
      have : NeZero (L i) := ⟨(hLpos i).ne'⟩
      have : Fact (C.vol i ∣ L i) := ⟨hVin i i (Nat.lt_succ_self i)⟩
      rw [← r403_thread_proj (L := C.vol i) (L' := L i) t, ht i]
      exact (Finset.mem_filter.mp ((hb i).1)).2.2 i (Nat.lt_succ_self i)
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hsub hta)
    exact (hdodge i hi).elim
  · push Not at hTall
    obtain ⟨n, hn⟩ := hTall
    refine ⟨n, ?_⟩
    intro t htin
    by_contra hnotmem
    have hdodgeall : ∀ (i : ℕ) (_hlt : i < n + 1),
        t.1 (C.vol i) ∉ C.fam i := by
      intro i hlt hmem
      exact hnotmem (Set.mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hlt, hmem⟩)
    have : NeZero (L n) := ⟨(hLpos n).ne'⟩
    have : Fact (P ∣ L n) := ⟨hPn n⟩
    have hmemT : t.1 (L n) ∈ T n := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, ?_⟩⟩
      · rw [r403_thread_proj (L := P) (L' := L n) t]
        exact htin
      · intro i' hlt'
        have : NeZero (C.vol i') := C.ne i'
        have : Fact (C.vol i' ∣ L n) := ⟨hVin n i' hlt'⟩
        rw [r403_thread_proj (L := C.vol i') (L' := L n) t]
        exact hdodgeall i' hlt'
    simp [hn] at hmemT

/-! ### 6. The counting algebra -/

theorem r403_fiber_card {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (a : Finset ((Fin 4 → ZMod P) → ZMod P)) :
    (Finset.univ.filter (fun z =>
        r394_cfgProj (L := P) (L' := Q) z ∈ a)).card
      = a.card * (Finset.univ.filter (fun z =>
          r394_cfgProj (L := P) (L' := Q) z = 0)).card := by
  have hMaps : ∀ z ∈ (Finset.univ.filter (fun z =>
      r394_cfgProj (L := P) (L' := Q) z ∈ a)),
      r394_cfgProj (L := P) (L' := Q) z ∈ a :=
    fun _ hz => (Finset.mem_filter.mp hz).2
  have hfiltr : ∀ m ∈ a, (Finset.univ.filter (fun z =>
      r394_cfgProj (L := P) (L' := Q) z ∈ a)).filter
      (fun z => r394_cfgProj (L := P) (L' := Q) z = m)
      = Finset.univ.filter (fun z =>
          r394_cfgProj (L := P) (L' := Q) z = m) := by
    intro m hm
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, h2⟩; exact h2
    · rintro h2; exact ⟨by rw [h2]; exact hm, h2⟩
  rw [Finset.card_eq_sum_ones,
    ← Finset.sum_fiberwise_of_maps_to hMaps (fun _ => (1 : ℕ))]
  have hper : ∀ m ∈ a, ∑ _z ∈ (Finset.univ.filter (fun z =>
        r394_cfgProj (L := P) (L' := Q) z ∈ a)).filter
      (fun z => r394_cfgProj (L := P) (L' := Q) z = m), (1 : ℕ)
      = (Finset.univ.filter (fun z =>
          r394_cfgProj (L := P) (L' := Q) z = 0)).card := by
    intro m hm
    rw [hfiltr m hm, ← Finset.card_eq_sum_ones,
      r396_fiber_card_eq (L := P) (L' := Q) m 0]
  rw [Finset.sum_congr rfl hper, Finset.sum_const, smul_eq_mul]

theorem r403_total_card {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)] :
    (Finset.univ : Finset ((Fin 4 → ZMod Q) → ZMod Q)).card
      = (Finset.univ : Finset ((Fin 4 → ZMod P) → ZMod P)).card
        * (Finset.univ.filter (fun z =>
            r394_cfgProj (L := P) (L' := Q) z = 0)).card := by
  have h := r403_fiber_card (P := P) (Q := Q)
    (Finset.univ : Finset ((Fin 4 → ZMod P) → ZMod P))
  have hfil : (Finset.univ.filter (fun z =>
      r394_cfgProj (L := P) (L' := Q) z ∈
        (Finset.univ : Finset ((Fin 4 → ZMod P) → ZMod P))))
      = Finset.univ := by
    ext z
    simp
  rw [hfil] at h
  exact h

theorem r403_ofReal_div {c f cQ : ℕ} (h : cQ = c * f)
    (hc : 0 < c) (hcQ : 0 < cQ) :
    ENNReal.ofReal (1 / (c : ℝ))
      = (f : ℝ≥0∞) * ENNReal.ofReal (1 / (cQ : ℝ)) := by
  have hc0 : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hcQ0 : (cQ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcQ.ne'
  have hR : (cQ : ℝ) = (c : ℝ) * (f : ℝ) := by exact_mod_cast h
  have hdiv : (1 : ℝ) / (c : ℝ) = (f : ℝ) * ((1 : ℝ) / (cQ : ℝ)) := by
    rw [div_eq_iff hc0]
    have h1 : (f : ℝ) * ((1 : ℝ) / (cQ : ℝ)) * (c : ℝ)
        = ((c : ℝ) * (f : ℝ)) / (cQ : ℝ) := by ring
    rw [h1, ← hR, div_self hcQ0]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg f), hdiv]

theorem r403_uniform_pmf_val {M : ℕ} [NeZero M] (β : ℝ)
    (g : ((Fin 4 → ZMod M) → ZMod M)) :
    (r393_pmf r396_uniformV β M) g
      = ENNReal.ofReal
        (1 / ((Finset.univ : Finset
          ((Fin 4 → ZMod M) → ZMod M)).card : ℝ)) := by
  have hsum : ∑ _g' : ((Fin 4 → ZMod M) → ZMod M), (1 : ℝ)
      = ((Finset.univ : Finset
          ((Fin 4 → ZMod M) → ZMod M)).card : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [r393_pmf, PMF.ofFintype_apply]
  simp only [r396_uniformV, mul_zero, neg_zero, Real.exp_zero]
  rw [hsum]

theorem r403_uniform_mass {M : ℕ} [NeZero M] (β : ℝ)
    (s : Finset ((Fin 4 → ZMod M) → ZMod M)) :
    r400_cylMass r396_uniformV β s
      = (s.card : ℝ≥0∞) * ENNReal.ofReal
        (1 / ((Finset.univ : Finset
          ((Fin 4 → ZMod M) → ZMod M)).card : ℝ)) := by
  show ∑ g ∈ s, (r393_pmf r396_uniformV β M) g = _
  calc ∑ g ∈ s, (r393_pmf r396_uniformV β M) g
      = ∑ _g ∈ s, ENNReal.ofReal
          (1 / ((Finset.univ : Finset
            ((Fin 4 → ZMod M) → ZMod M)).card : ℝ)) :=
        Finset.sum_congr rfl (fun g _ => r403_uniform_pmf_val β g)
    _ = (s.card : ℝ≥0∞) * ENNReal.ofReal
        (1 / ((Finset.univ : Finset
          ((Fin 4 → ZMod M) → ZMod M)).card : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-! ### 7. The σ-rider discharged -/

theorem r403_sigmaRider_uniform (β : ℝ) : r402_SigmaRider r396_uniformV β := by
  intro P _P a C hsub
  classical
  rcases Finset.eq_empty_or_nonempty a with ha | _
  · rw [ha]
    show (∑ g ∈ (∅ : Finset _), (r393_pmf r396_uniformV β P) g) ≤ _
    simp
  have hPpos : 0 < P := Nat.pos_of_ne_zero (NeZero.ne P)
  have hvol : ∀ i, 0 < C.vol i :=
    fun i => Nat.pos_of_ne_zero (C.ne i).out
  obtain ⟨K, hK⟩ := r403_finite_subcover a C hsub
  set Q := r403_lad P C.vol (K + 1) with hQdef
  have hQpos : 0 < Q := by
    rw [hQdef]
    exact r403_lad_pos P C.vol hPpos hvol (K + 1)
  have hNQ : NeZero Q := ⟨hQpos.ne'⟩
  have hPQ : P ∣ Q := by
    rw [hQdef]
    exact Nat.dvd_trans (r403_lad_base P C.vol)
      (r403_lad_mono P C.vol (Nat.zero_le (K + 1)))
  have hViQ : ∀ (i : ℕ) (_hlt : i < K + 1), C.vol i ∣ Q := by
    intro i hlt
    rw [hQdef]
    exact Nat.dvd_trans (r403_lad_vol P C.vol i)
      (r403_lad_mono P C.vol (by omega))
  have hFPQ : Fact (P ∣ Q) := ⟨hPQ⟩
  set A := Finset.univ.filter (fun z =>
      r394_cfgProj (L := P) (L' := Q) z ∈ a)
  set w : ℝ := 1 / ((Finset.univ : Finset
      ((Fin 4 → ZMod Q) → ZMod Q)).card : ℝ)
  set fibP := (Finset.univ.filter (fun z =>
      r394_cfgProj (L := P) (L' := Q) z = 0)).card
  have hcof' : ∀ M : ℕ, 0 < M → ∃ k,
      M ∣ r403_lad P C.vol (K + 1 + k) := by
    intro M hM
    obtain ⟨m, hm⟩ := r403_lad_cofinal P C.vol M hM
    refine ⟨max m (K + 1) - (K + 1), ?_⟩
    have h1 : r403_lad P C.vol m ∣ r403_lad P C.vol (max m (K + 1)) :=
      r403_lad_mono P C.vol (Nat.le_max_left m (K + 1))
    have h2 : r403_lad P C.vol (max m (K + 1)) ∣
        r403_lad P C.vol (K + 1 + (max m (K + 1) - (K + 1))) :=
      r403_lad_mono P C.vol (by omega)
    exact Nat.dvd_trans hm (Nat.dvd_trans h1 h2)
  have hext : ∀ z : ((Fin 4 → ZMod Q) → ZMod Q),
      ∃ t : r397_Thread, t.1 Q = z := by
    intro z
    have hpos' : ∀ n, 0 < r403_lad P C.vol (K + 1 + n) :=
      fun n => r403_lad_pos P C.vol hPpos hvol _
    have hch' : ∀ n, r403_lad P C.vol (K + 1 + n) ∣
        r403_lad P C.vol (K + 1 + (n + 1)) :=
      fun n => r403_lad_chain P C.vol _
    exact r403_thread_of_config (fun n => r403_lad P C.vol (K + 1 + n))
      hpos' hch' hcof' Q hQpos (by rw [hQdef]) z
  have hcover : ∀ z ∈ A, ∃ (i : ℕ) (hlt : i < K + 1),
      @r394_cfgProj (C.vol i) Q (C.ne i) hNQ
        (Fact.mk (hViQ i hlt)) z ∈ C.fam i := by
    intro z hzA
    obtain ⟨t, ht⟩ := hext z
    have hta : t ∈ r401_box P a := by
      show t.1 P ∈ a
      rw [← r403_thread_proj (L := P) (L' := Q) t, ht]
      exact (Finset.mem_filter.mp hzA).2
    obtain ⟨i, hi1, hi2⟩ := Set.mem_iUnion₂.mp (hK hta)
    have hlt : i < K + 1 := Finset.mem_range.mp hi1
    refine ⟨i, hlt, ?_⟩
    have : NeZero (C.vol i) := C.ne i
    have : Fact (C.vol i ∣ Q) := ⟨hViQ i hlt⟩
    rw [show @r394_cfgProj (C.vol i) Q (C.ne i) hNQ (Fact.mk (hViQ i hlt)) z
        = t.1 (C.vol i) from by
      rw [← ht]
      exact r403_thread_proj (L := C.vol i) (L' := Q) t]
    exact hi2
  set t : ℕ → Finset ((Fin 4 → ZMod Q) → ZMod Q) := fun i =>
    if hlt : i < K + 1 then
      Finset.univ.filter (fun z => @r394_cfgProj (C.vol i) Q
        (C.ne i) hNQ (Fact.mk (hViQ i hlt)) z ∈ C.fam i)
    else ∅ with htdef
  have htval : ∀ (i : ℕ) (hlt : i < K + 1),
      t i = Finset.univ.filter (fun z =>
        @r394_cfgProj (C.vol i) Q (C.ne i) hNQ
          (Fact.mk (hViQ i hlt)) z ∈ C.fam i) :=
    fun i hlt => by rw [htdef]; exact dite_eq_left_of_eq_true (eq_true hlt)
  have hAU : A ⊆ (Finset.range (K + 1)).biUnion t := by
    intro z hz
    obtain ⟨i, hlt, hzi⟩ := hcover z hz
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hlt, ?_⟩
    rw [htval i hlt]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzi⟩
  have hcardU : A.card ≤ ∑ i ∈ Finset.range (K + 1), (t i).card :=
    (Finset.card_le_card hAU).trans Finset.card_biUnion_le
  have hcardA : A.card = a.card * fibP :=
    r403_fiber_card (P := P) (Q := Q) a
  have htotQ : (Finset.univ : Finset ((Fin 4 → ZMod Q) → ZMod Q)).card
      = (Finset.univ : Finset ((Fin 4 → ZMod P) → ZMod P)).card * fibP :=
    r403_total_card (P := P) (Q := Q)
  have hcPpos : 0 < (Finset.univ : Finset
      ((Fin 4 → ZMod P) → ZMod P)).card :=
    Finset.card_pos.mpr ⟨0, Finset.mem_univ _⟩
  have hcQpos : 0 < (Finset.univ : Finset
      ((Fin 4 → ZMod Q) → ZMod Q)).card :=
    Finset.card_pos.mpr ⟨0, Finset.mem_univ _⟩
  have hwP : ENNReal.ofReal
      (1 / ((Finset.univ : Finset ((Fin 4 → ZMod P) → ZMod P)).card : ℝ))
      = (fibP : ℝ≥0∞) * ENNReal.ofReal w :=
    r403_ofReal_div htotQ hcPpos hcQpos
  have hper : ∀ (i : ℕ) (_hlt : i < K + 1),
      ((t i).card : ℝ≥0∞) * ENNReal.ofReal w
      = @r400_cylMass r396_uniformV β (C.vol i) (C.ne i) (C.fam i) := by
    intro i hlt
    have : NeZero (C.vol i) := C.ne i
    have : Fact (C.vol i ∣ Q) := ⟨hViQ i hlt⟩
    have hcardB : (t i).card = (C.fam i).card * (Finset.univ.filter (fun z =>
        r394_cfgProj (L := C.vol i) (L' := Q) z = 0)).card := by
      rw [htval i hlt]
      convert r403_fiber_card (P := C.vol i) (Q := Q) (C.fam i)
    have htotV : (Finset.univ : Finset ((Fin 4 → ZMod Q) → ZMod Q)).card
        = (Finset.univ : Finset ((Fin 4 → ZMod (C.vol i)) → ZMod (C.vol i))).card
          * (Finset.univ.filter (fun z =>
              r394_cfgProj (L := C.vol i) (L' := Q) z = 0)).card :=
      r403_total_card (P := C.vol i) (Q := Q)
    have hcVpos : 0 < (Finset.univ : Finset
        ((Fin 4 → ZMod (C.vol i)) → ZMod (C.vol i))).card :=
      Finset.card_pos.mpr ⟨0, Finset.mem_univ _⟩
    have hwV : ENNReal.ofReal
        (1 / ((Finset.univ : Finset
          ((Fin 4 → ZMod (C.vol i)) → ZMod (C.vol i))).card : ℝ))
        = ((Finset.univ.filter (fun z =>
            r394_cfgProj (L := C.vol i) (L' := Q) z = 0)).card : ℝ≥0∞)
          * ENNReal.ofReal w :=
      r403_ofReal_div htotV hcVpos hcQpos
    have hmassi : @r400_cylMass r396_uniformV β (C.vol i) (C.ne i) (C.fam i)
        = ((C.fam i).card : ℝ≥0∞) * ENNReal.ofReal
          (1 / ((Finset.univ : Finset
            ((Fin 4 → ZMod (C.vol i)) → ZMod (C.vol i))).card : ℝ)) :=
      r403_uniform_mass β (C.fam i)
    rw [hmassi, hcardB, Nat.cast_mul, mul_assoc, ← hwV]
  calc r400_cylMass r396_uniformV β a
      = (a.card : ℝ≥0∞) * ENNReal.ofReal
        (1 / ((Finset.univ : Finset
          ((Fin 4 → ZMod P) → ZMod P)).card : ℝ)) :=
        r403_uniform_mass β a
    _ = (A.card : ℝ≥0∞) * ENNReal.ofReal w := by
        rw [hwP, ← mul_assoc, ← Nat.cast_mul, ← hcardA]
    _ ≤ ∑ i ∈ Finset.range (K + 1),
        ((t i).card : ℝ≥0∞) * ENNReal.ofReal w := by
        have hlift : (A.card : ℝ≥0∞)
            ≤ ∑ i ∈ Finset.range (K + 1), ((t i).card : ℝ≥0∞) := by
          rw [← Nat.cast_sum]
          exact Nat.cast_le.mpr hcardU
        rw [← Finset.sum_mul]
        gcongr
    _ = ∑ i ∈ Finset.range (K + 1),
        @r400_cylMass r396_uniformV β (C.vol i) (C.ne i) (C.fam i) := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        exact hper i (Finset.mem_range.mp hi)
    _ ≤ ∑' i, @r400_cylMass r396_uniformV β (C.vol i) (C.ne i) (C.fam i) :=
        sum_le_tsum _
    _ = r401_coverSum r396_uniformV β C := rfl

/-! ### 8. The fiber rider, and the extension unconditional -/

theorem r403_uniform_fiber_sum {P Q : ℕ} [NeZero P] [NeZero Q] [Fact (P ∣ Q)]
    (β : ℝ) (m : ((Fin 4 → ZMod P) → ZMod P)) :
    ∑ k ∈ Finset.univ.filter
        (fun k => r394_cfgProj (L := P) (L' := Q) k = m),
      Real.exp (-(β * r396_uniformV Q k))
    = ((Finset.univ.filter
        (fun k => r394_cfgProj (L := P) (L' := Q) k = 0)).card : ℝ)
      * Real.exp (-(β * r396_uniformV P m)) := by
  have h1 := r396_fiber_card_eq (L := P) (L' := Q) m 0
  simp only [r396_uniformV, mul_zero, neg_zero, Real.exp_zero]
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, mul_one, h1]

theorem r403_fiberRider_uniform (β : ℝ) : r402_FiberRider r396_uniformV β := by
  intro P Q _P _Q _F
  refine ⟨((Finset.univ.filter
      (fun k => r394_cfgProj (L := P) (L' := Q) k = 0)).card : ℝ), ?_⟩
  intro m
  exact r403_uniform_fiber_sum β m

theorem r403_mu_box_eq (β : ℝ) {M : ℕ} [NeZero M]
    (s : Finset ((Fin 4 → ZMod M) → ZMod M)) :
    r402_mu r396_uniformV β (r401_box M s)
      = r400_cylMass r396_uniformV β s :=
  r402_mu_box_eq r396_uniformV β s
    (r403_sigmaRider_uniform β) (r403_fiberRider_uniform β)

theorem r403_mu_cyl_eq (β : ℝ) {L : ℕ} [NeZero L]
    (g : ((Fin 4 → ZMod L) → ZMod L)) :
    r402_mu r396_uniformV β (r398_cyl g)
      = r398_cylMass r396_uniformV β g :=
  r402_mu_cyl_eq r396_uniformV β g
    (r403_sigmaRider_uniform β) (r403_fiberRider_uniform β)

theorem r403_mu_univ (β : ℝ) :
    r402_mu r396_uniformV β (Set.univ : Set r397_Thread) = 1 := by
  have h := r403_mu_box_eq β
    (Finset.univ : Finset ((Fin 4 → ZMod 1) → ZMod 1))
  have hbox : (r401_box 1
      (Finset.univ : Finset ((Fin 4 → ZMod 1) → ZMod 1)))
      = Set.univ := by
    ext t
    exact ⟨fun _ => trivial, fun _ => Finset.mem_univ (t.1 1)⟩
  rw [hbox] at h
  exact h.trans (r402_mass_univ r396_uniformV β)

theorem r403_mu_unique (β : ℝ)
    (ν : @Measure r397_Thread r402_sigmaPos)
    (hν : ∀ (M : ℕ) [NeZero M]
      (s : Finset ((Fin 4 → ZMod M) → ZMod M)),
      ν (r401_box M s) = r400_cylMass r396_uniformV β s) :
    ∀ A, @MeasurableSet r397_Thread r402_sigmaPos A →
      ν A = r402_mu r396_uniformV β A :=
  r402_mu_unique r396_uniformV β
    (r403_sigmaRider_uniform β) (r403_fiberRider_uniform β) ν hν

end GaugeCylinderCompact
end
