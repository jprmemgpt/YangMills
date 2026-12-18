/-
  R402 — THE CARATHÉODORY MEASURE
  (THE SEVENTY-FIRST INFINITE-VOLUME STONE; 217TH MODULE.)

  0. THE RIDERS (§0): `r402_SigmaRider`, `r402_FiberRider`.
  1. THE INDEX PAIRING (§1): `r402_pos_decomp`, `r402_pos_decomp_unique`,
     `r402_dec`, `r402_dec_spec`, `r402_enc`, `r402_enc_dec`, `r402_dec_inj`.
  2. THE MERGE & SUBADDITIVITY (§2): `r402_mergeCover`, `r402_mergeCover_union`,
     `r402_mergeCover_sum`, `r402_le_of_forall_eps`, `r402_cascade`,
     `r402_outer_iUnion`.
  3. THE OUTER MEASURE BODY (§3): `r402_outer_union_le`, `r402_outerM`,
     `r402_outerM_apply`.
  4. THE CARATHÉODORY σ-ALGEBRA (§4): `r402_sigmaCarath`, `r402_box_carath`,
     `r402_cyl_carath`, `r402_cylFamilyPos`, `r402_sigmaPos`,
     `r402_sigmaPos_le`, `r402_sigmaPos_le_carath`.
  5. THE INDUCED MEASURE (§5): `r402_mu`, `r402_mu_apply`.
  6. THE EXTENSION AGREEMENT (§6): `r402_mu_box_eq`, `r402_mu_cyl_eq`.
  7. THE UNIQUENESS (§7): `r402_mass_univ`, `r402_mu_unique`.

  Baseline: 084ee06 (R401 GaugeCylinderOuter green, 216/216, 0 warnings,
  12/12 notary clean). Target: 217/217.
-/

import YangMills.DualBook.GaugeCylinderOuter
import Mathlib

noncomputable section
open scoped Classical ENNReal
namespace GaugeCylinderCaratheodory
open GaugeThread GaugeCylinderMarginal GaugeCylinderMeasure GaugeCylinderPremeasure
  GaugeCylinderAlgebra GaugeCylinderOuter MeasureTheory

/-! ### 0. The riders -/

def r402_SigmaRider
    (famV : (M : ℕ) → (((Fin 4 → ZMod M) → ZMod M) → ℝ)) (β : ℝ) : Prop :=
  ∀ (P : ℕ) [NeZero P] (a : Finset ((Fin 4 → ZMod P) → ZMod P))
    (C : r401_Cover), r401_box P a ⊆ r401_coverUnion C →
    r400_cylMass famV β a ≤ r401_coverSum famV β C

def r402_FiberRider
    (famV : (M : ℕ) → (((Fin 4 → ZMod M) → ZMod M) → ℝ)) (β : ℝ) : Prop :=
  ∀ (P Q : ℕ) [NeZero P] [NeZero Q] [Fact (P ∣ Q)],
    ∃ c : ℝ, ∀ m : ((Fin 4 → ZMod P) → ZMod P),
      ∑ k ∈ Finset.univ.filter
          (fun k => r394_cfgProj (L := P) (L' := Q) k = m),
        Real.exp (-(β * famV Q k)) = c * Real.exp (-(β * famV P m))

/-! ### 1. The index pairing -/

theorem r402_pos_decomp (n : ℕ) (hn : 0 < n) :
    ∃ p : ℕ × ℕ, n = 2 ^ p.1 * (2 * p.2 + 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.mod_two_eq_zero_or_one n with h2 | h2
    · have hn2 : 2 * (n / 2) = n := by
        have h := Nat.div_add_mod n 2
        omega
      rcases Nat.eq_zero_or_pos (n / 2) with h3 | h3
      · omega
      · obtain ⟨p, hp⟩ := ih (n / 2) (by omega) h3
        refine ⟨⟨p.1 + 1, p.2⟩, ?_⟩
        rw [← hn2, hp, Nat.pow_succ]
        ring
    · have hn2 : 2 * (n / 2) + 1 = n := by
        have h := Nat.div_add_mod n 2
        omega
      exact ⟨⟨0, n / 2⟩, by rw [Nat.pow_zero, one_mul, hn2]⟩

theorem r402_pos_decomp_unique {n : ℕ} {i j i' j' : ℕ}
    (h : n = 2 ^ i * (2 * j + 1)) (h' : n = 2 ^ i' * (2 * j' + 1)) :
    i = i' ∧ j = j' := by
  have key : ∀ k k' l l' : ℕ, k < k' →
      2 ^ k * (2 * l + 1) = 2 ^ k' * (2 * l' + 1) → False := by
    intro k k' l l' hlt heq
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt hlt
    rw [hm, Nat.add_assoc, Nat.pow_add, Nat.mul_assoc] at heq
    have hk : 0 < 2 ^ k := Nat.two_pow_pos k
    have hc : 2 * l + 1 = 2 ^ (m + 1) * (2 * l' + 1) :=
      Nat.mul_left_cancel hk heq
    rw [Nat.pow_succ', Nat.mul_assoc] at hc
    omega
  rcases Nat.lt_trichotomy i i' with hlt | hle | hgt
  · exact absurd (by rw [← h, h']) (key i i' j j' hlt)
  · subst hle
    have hk : 0 < 2 ^ i := Nat.two_pow_pos i
    have hc : 2 * j + 1 = 2 * j' + 1 :=
      Nat.mul_left_cancel hk (by rw [← h, h'])
    omega
  · exact absurd (by rw [← h, ← h']) (key i' i j' j hgt)

noncomputable def r402_dec (n : ℕ) : ℕ × ℕ :=
  Classical.choose (r402_pos_decomp (n + 1) (Nat.succ_pos n))

theorem r402_dec_spec (n : ℕ) :
    n + 1 = 2 ^ (r402_dec n).1 * (2 * (r402_dec n).2 + 1) :=
  Classical.choose_spec (r402_pos_decomp (n + 1) (Nat.succ_pos n))

def r402_enc (p : ℕ × ℕ) : ℕ := 2 ^ p.1 * (2 * p.2 + 1) - 1

theorem r402_enc_dec (p : ℕ × ℕ) : r402_dec (r402_enc p) = p := by
  have h1 : 0 < 2 ^ p.1 := Nat.two_pow_pos p.1
  have hN : 0 < 2 ^ p.1 * (2 * p.2 + 1) := Nat.mul_pos h1 (by omega)
  have hsub : r402_enc p + 1 = 2 ^ p.1 * (2 * p.2 + 1) := by
    unfold r402_enc
    omega
  have hspec := r402_dec_spec (r402_enc p)
  rw [hsub] at hspec
  exact Prod.ext
    (r402_pos_decomp_unique hspec rfl).1
    (r402_pos_decomp_unique hspec rfl).2

theorem r402_dec_inj {n n' : ℕ} (h : r402_dec n = r402_dec n') : n = n' := by
  have e1 := r402_dec_spec n
  have e2 := r402_dec_spec n'
  rw [h] at e1
  omega

/-! ### 2. The merge and the countable subadditivity -/

def r402_mergeCover (C : ℕ → r401_Cover) : r401_Cover where
  vol := fun n => (C (r402_dec n).1).vol (r402_dec n).2
  ne := fun n => (C (r402_dec n).1).ne (r402_dec n).2
  fam := fun n => (C (r402_dec n).1).fam (r402_dec n).2

theorem r402_mergeCover_union (C : ℕ → r401_Cover) :
    r401_coverUnion (r402_mergeCover C) = ⋃ i, r401_coverUnion (C i) := by
  ext t
  simp only [r401_coverUnion, Set.mem_iUnion]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨(r402_dec n).1, (r402_dec n).2, hn⟩
  · rintro ⟨i, j, hj⟩
    refine ⟨r402_enc ⟨i, j⟩, ?_⟩
    show t ∈ r401_box ((C (r402_dec (r402_enc ⟨i, j⟩)).1).vol (r402_dec (r402_enc ⟨i, j⟩)).2)
      ((C (r402_dec (r402_enc ⟨i, j⟩)).1).fam (r402_dec (r402_enc ⟨i, j⟩)).2)
    rw [r402_enc_dec ⟨i, j⟩]
    exact hj

theorem r402_mergeCover_sum
    (famV : (M : ℕ) → (((Fin 4 → ZMod M) → ZMod M) → ℝ)) (β : ℝ)
    (C : ℕ → r401_Cover) :
    r401_coverSum famV β (r402_mergeCover C)
      ≤ ∑' i, r401_coverSum famV β (C i) := by
  have hprefix : ∀ N : ℕ,
      ∑ n ∈ Finset.range N,
          @r400_cylMass famV β ((r402_mergeCover C).vol n)
            ((r402_mergeCover C).ne n) ((r402_mergeCover C).fam n)
        ≤ ∑' i, r401_coverSum famV β (C i) := by
    intro N
    have hinj : Set.InjOn r402_dec (Finset.range N : Set ℕ) := by
      intro a _ b _ hab
      exact r402_dec_inj hab
    set S : Finset (ℕ × ℕ) := (Finset.range N).image r402_dec with hS
    have hMaps : ∀ p ∈ S, p.1 ∈ S.image Prod.fst := fun p hp =>
      Finset.mem_image_of_mem Prod.fst hp
    have hinner : ∀ i ∈ S.image Prod.fst,
        ∑ p ∈ S.filter (fun p => p.1 = i),
            @r400_cylMass famV β ((C p.1).vol p.2) ((C p.1).ne p.2)
              ((C p.1).fam p.2)
          ≤ r401_coverSum famV β (C i) := by
      intro i _
      have hcol : ∀ p ∈ S.filter (fun p => p.1 = i),
          @r400_cylMass famV β ((C p.1).vol p.2) ((C p.1).ne p.2)
            ((C p.1).fam p.2)
            = @r400_cylMass famV β ((C i).vol p.2) ((C i).ne p.2)
              ((C i).fam p.2) := by
        intro p hp
        have hp1 : p.1 = i := (Finset.mem_filter.mp hp).2
        rw [hp1]
      have hinj2 : Set.InjOn Prod.snd
          (S.filter (fun p => p.1 = i) : Set (ℕ × ℕ)) := by
        intro p hp p' hp' hpv
        have hp1 : p.1 = i := (Finset.mem_filter.mp hp).2
        have hp1' : p'.1 = i := (Finset.mem_filter.mp hp').2
        exact Prod.ext (hp1.trans hp1'.symm) hpv
      calc ∑ p ∈ S.filter (fun p => p.1 = i),
            @r400_cylMass famV β ((C p.1).vol p.2) ((C p.1).ne p.2)
              ((C p.1).fam p.2)
          = ∑ p ∈ S.filter (fun p => p.1 = i),
              @r400_cylMass famV β ((C i).vol p.2) ((C i).ne p.2)
                ((C i).fam p.2) :=
            Finset.sum_congr rfl (fun p hp => hcol p hp)
        _ = ∑ j ∈ (S.filter (fun p => p.1 = i)).image Prod.snd,
              @r400_cylMass famV β ((C i).vol j) ((C i).ne j)
                ((C i).fam j) :=
            (Finset.sum_image (f := fun j =>
              @r400_cylMass famV β ((C i).vol j) ((C i).ne j) ((C i).fam j)) hinj2).symm
        _ ≤ ∑' j, @r400_cylMass famV β ((C i).vol j) ((C i).ne j)
              ((C i).fam j) :=
            sum_le_tsum _
        _ = r401_coverSum famV β (C i) := rfl
    calc ∑ n ∈ Finset.range N,
            @r400_cylMass famV β ((r402_mergeCover C).vol n)
              ((r402_mergeCover C).ne n) ((r402_mergeCover C).fam n)
        = ∑ p ∈ S,
            @r400_cylMass famV β ((C p.1).vol p.2) ((C p.1).ne p.2)
              ((C p.1).fam p.2) :=
          (Finset.sum_image (f := fun p : ℕ × ℕ =>
            @r400_cylMass famV β ((C p.1).vol p.2) ((C p.1).ne p.2)
              ((C p.1).fam p.2)) hinj).symm
      _ = ∑ i ∈ S.image Prod.fst,
            ∑ p ∈ S.filter (fun p => p.1 = i),
              @r400_cylMass famV β ((C p.1).vol p.2) ((C p.1).ne p.2)
                ((C p.1).fam p.2) :=
          (Finset.sum_fiberwise_of_maps_to hMaps
            (fun p =>
              @r400_cylMass famV β ((C p.1).vol p.2) ((C p.1).ne p.2)
                ((C p.1).fam p.2))).symm
      _ ≤ ∑ i ∈ S.image Prod.fst, r401_coverSum famV β (C i) :=
          Finset.sum_le_sum hinner
      _ ≤ ∑' i, r401_coverSum famV β (C i) :=
          sum_le_tsum _
  calc r401_coverSum famV β (r402_mergeCover C)
      = ∑' n, @r400_cylMass famV β ((r402_mergeCover C).vol n)
          ((r402_mergeCover C).ne n) ((r402_mergeCover C).fam n) := rfl
    _ = ⨆ N, ∑ n ∈ Finset.range N,
          @r400_cylMass famV β ((r402_mergeCover C).vol n)
            ((r402_mergeCover C).ne n) ((r402_mergeCover C).fam n) :=
        ENNReal.tsum_eq_iSup_nat
    _ ≤ ∑' i, r401_coverSum famV β (C i) := iSup_le hprefix

theorem r402_le_of_forall_eps {a b : ℝ≥0∞}
    (h : ∀ ε : ℝ≥0∞, 0 < ε → a ≤ b + ε) : a ≤ b :=
  ENNReal.le_of_forall_pos_le_add (fun ε hε _ => h ε (ENNReal.coe_pos.mpr hε))

theorem r402_cascade : ∑' i, (1 / 2 : ℝ≥0∞) ^ (i + 1) = 1 := by
  have hshift : ∑' i, (1 / 2 : ℝ≥0∞) ^ (i + 1)
      = (1 / 2 : ℝ≥0∞) * ∑' i, (1 / 2 : ℝ≥0∞) ^ i := by
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr (fun i => by rw [pow_succ', mul_comm])
  have hgeo : ∑' i, (1 / 2 : ℝ≥0∞) ^ i = 2 := by
    rw [ENNReal.tsum_geometric]
    norm_num
  rw [hshift, hgeo, one_div, mul_comm,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

theorem r402_outer_iUnion
    (famV : (M : ℕ) → (((Fin 4 → ZMod M) → ZMod M) → ℝ)) (β : ℝ)
    (f : ℕ → Set r397_Thread) :
    r401_outer famV β (⋃ i, f i) ≤ ∑' i, r401_outer famV β (f i) := by
  by_cases hinf : (∑' i, r401_outer famV β (f i)) = ⊤
  · rw [hinf]; exact le_top
  · have hfin : ∀ i, r401_outer famV β (f i) ≠ ⊤ := by
      intro i h
      exact hinf
        (top_le_iff.mp
          (le_trans (by rw [← h]) (le_tsum (fun i => r401_outer famV β (f i)) i)))
    suffices hε : ∀ ε : ℝ≥0∞, 0 < ε →
        r401_outer famV β (⋃ i, f i)
          ≤ (∑' i, r401_outer famV β (f i)) + ε by
      exact r402_le_of_forall_eps hε
    intro ε hε
    have hchoice : ∀ i, ∃ Cᵢ : r401_Cover,
        f i ⊆ r401_coverUnion Cᵢ ∧
        r401_coverSum famV β Cᵢ
          ≤ r401_outer famV β (f i) + ε * (1 / 2 : ℝ≥0∞) ^ (i + 1) := by
      intro i
      by_cases htop : r401_outer famV β (f i) = ⊤
      · exact absurd htop (hfin i)
      · have hpos : 0 < ε * (1 / 2 : ℝ≥0∞) ^ (i + 1) :=
          ENNReal.mul_pos hε.ne' (pow_ne_zero (i + 1) (by norm_num))
        have hlt : r401_outer famV β (f i)
            < r401_outer famV β (f i) + ε * (1 / 2 : ℝ≥0∞) ^ (i + 1) :=
          ENNReal.lt_add_right htop hpos.ne'
        obtain ⟨r, hr⟩ : ∃ r ∈ r401_coverSums famV β (f i),
            r < r401_outer famV β (f i)
              + ε * (1 / 2 : ℝ≥0∞) ^ (i + 1) := by
          by_contra hcon
          push Not at hcon
          have hlb := le_sInf hcon
          exact lt_irrefl _ (lt_of_le_of_lt hlb hlt)
        obtain ⟨⟨Cᵢ, hsub, rfl⟩, hr'⟩ := hr
        exact ⟨Cᵢ, hsub, le_of_lt hr'⟩
    choose C hC using hchoice
    have hcover : (⋃ i, f i) ⊆ r401_coverUnion (r402_mergeCover C) := by
      rw [r402_mergeCover_union]
      intro t ht
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ht
      exact Set.mem_iUnion.mpr ⟨i, (hC i).1 hi⟩
    have hchosen : ∑' i, r401_coverSum famV β (C i)
        ≤ (∑' i, r401_outer famV β (f i)) + ε := by
      calc ∑' i, r401_coverSum famV β (C i)
          ≤ ∑' i, (r401_outer famV β (f i)
              + ε * (1 / 2 : ℝ≥0∞) ^ (i + 1)) :=
            tsum_le_tsum (fun i => (hC i).2)
        _ = (∑' i, r401_outer famV β (f i))
              + ∑' i, ε * (1 / 2 : ℝ≥0∞) ^ (i + 1) :=
            tsum_add
        _ = (∑' i, r401_outer famV β (f i)) + ε * 1 := by
            rw [ENNReal.tsum_mul_left, r402_cascade]
        _ = (∑' i, r401_outer famV β (f i)) + ε := by rw [mul_one]
    exact le_trans (sInf_le
        ⟨r402_mergeCover C, hcover, rfl⟩)
      (le_trans (r402_mergeCover_sum famV β C) hchosen)

/-! ### 3. The outer measure body -/

theorem r402_outer_union_le
    (famV : (M : ℕ) → (((Fin 4 → ZMod M) → ZMod M) → ℝ)) (β : ℝ)
    (A B : Set r397_Thread) :
    r401_outer famV β (A ∪ B)
      ≤ r401_outer famV β A + r401_outer famV β B := by
  have h := r402_outer_iUnion famV β
    (fun n => if n = 0 then A else if n = 1 then B else ∅)
  have hU : (⋃ n, (if n = 0 then A else if n = 1 then B else ∅ :
      Set r397_Thread)) = A ∪ B := by
    ext t
    simp only [Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨n, hn⟩
      rcases n with _ | _ | n
      · exact Or.inl (by simpa using hn)
      · exact Or.inr (by simpa using hn)
      · exact absurd hn (by simp)
    · rintro (hA | hB)
      · exact ⟨0, by simpa using hA⟩
      · exact ⟨1, by simpa using hB⟩
  rw [hU] at h
  have hT : ∑' n, r401_outer famV β
      (if n = 0 then A else if n = 1 then B else ∅ : Set r397_Thread)
      = r401_outer famV β A + r401_outer famV β B := by
    have hsplit : ∀ n, r401_outer famV β
        (if n = 0 then A else if n = 1 then B else ∅ : Set r397_Thread)
        = (if n = 0 then r401_outer famV β A else 0)
          + (if n = 1 then r401_outer famV β B else 0) := by
      intro n
      rcases n with _ | _ | n
      · simp
      · simp
      · simp [r401_outer_empty famV β]
    rw [tsum_congr hsplit, tsum_add]
    have hc1 : ∑' n, (if n = 0 then r401_outer famV β A else 0 : ℝ≥0∞)
        = r401_outer famV β A := by simp
    have hc2 : ∑' n, (if n = 1 then r401_outer famV β B else 0 : ℝ≥0∞)
        = r401_outer famV β B := by simp
    rw [hc1, hc2]
  rw [hT] at h
  exact h

noncomputable def r402_outerM
    (famV : (M : ℕ) → (((Fin 4 → ZMod M) → ZMod M) → ℝ)) (β : ℝ) :
    OuterMeasure r397_Thread :=
  ⟨r401_outer famV β, r401_outer_empty famV β,
    fun {_ _} h => r401_outer_mono famV β h, fun s _ => r402_outer_iUnion famV β s⟩

theorem r402_outerM_apply
    (famV : (M : ℕ) → (((Fin 4 → ZMod M) → ZMod M) → ℝ)) (β : ℝ)
    (A : Set r397_Thread) :
    r402_outerM famV β A = r401_outer famV β A := rfl

/-! ### 4. The Carathéodory σ-algebra and the split theorem -/

@[instance_reducible]
def r402_sigmaCarath
    (famV : (M : ℕ) → (((Fin 4 → ZMod M) → ZMod M) → ℝ)) (β : ℝ) :
    MeasurableSpace r397_Thread :=
  (r402_outerM famV β).caratheodory

theorem r402_box_carath
    (famV : (M : ℕ) → (((Fin 4 → ZMod M) → ZMod M) → ℝ)) (β : ℝ)
    {M : ℕ} [NeZero M]
    (s : Finset ((Fin 4 → ZMod M) → ZMod M))
    (hFiber : r402_FiberRider famV β) :
    @MeasurableSet r397_Thread (r402_sigmaCarath famV β)
      (r401_box M s) := by
  rw [OuterMeasure.isCaratheodory_iff]
  intro t
  rw [r402_outerM_apply, r402_outerM_apply, r402_outerM_apply]
  have hle : r401_outer famV β t
      ≤ r401_outer famV β (t ∩ r401_box M s)
        + r401_outer famV β (t \ r401_box M s) := by
    conv_lhs => rw [← Set.inter_union_sdiff t (r401_box M s)]
    exact r402_outer_union_le famV β _ _
  refine le_antisymm hle ?_
  refine le_sInf ?_
  rintro r ⟨C, hsub, rfl⟩
  set P : ℕ → ℕ := fun k => C.vol k * M with hPdef
  have hPne : ∀ k, NeZero (P k) := fun k =>
    ⟨mul_ne_zero (C.ne k).out (NeZero.ne M)⟩
  have hPk : ∀ k, Fact (C.vol k ∣ P k) := fun k => ⟨⟨M, rfl⟩⟩
  have hMk : ∀ k, Fact (M ∣ P k) := fun k =>
    ⟨⟨C.vol k, (Nat.mul_comm M (C.vol k)).symm⟩⟩
  set F : (k : ℕ) → Finset ((Fin 4 → ZMod (P k)) → ZMod (P k)) :=
    fun k =>
      let := C.ne k; let := hPne k; let := hPk k
      Finset.univ.filter (fun p =>
        r394_cfgProj (L := C.vol k) (L' := P k) p ∈ C.fam k) with hFdef
  set G : (k : ℕ) → Finset ((Fin 4 → ZMod (P k)) → ZMod (P k)) :=
    fun k =>
      let := hPne k; letI := hMk k
      (F k).filter (fun p =>
        r394_cfgProj (L := M) (L' := P k) p ∈ s) with hGdef
  have hmass : ∀ k,
      @r400_cylMass famV β (P k) (hPne k) (G k)
        + @r400_cylMass famV β (P k) (hPne k) (F k \ G k)
        = @r400_cylMass famV β (P k) (hPne k) (F k) := by
    intro k
    let := hPne k
    have hdisj : Disjoint (G k) (F k \ G k) := by
      rw [Finset.disjoint_right]
      intro x hx' hx
      exact (Finset.mem_sdiff.mp hx').2 hx
    have hGF : G k ⊆ F k := fun x hx => (Finset.mem_filter.mp hx).1
    have hun : G k ∪ (F k \ G k) = F k := by
      ext x
      simp only [Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro (hGx | ⟨hFx, _⟩)
        · exact hGF hGx
        · exact hFx
      · intro hFx
        by_cases hxG : x ∈ G k
        · exact Or.inl hxG
        · exact Or.inr ⟨hFx, hxG⟩
    have h := r400_mass_disj_union famV β (G k) (F k \ G k) hdisj
    rw [hun] at h
    exact h.symm
  have href : ∀ k,
      @r400_cylMass famV β (P k) (hPne k) (F k)
        = @r400_cylMass famV β (C.vol k) (C.ne k) (C.fam k) := by
    intro k
    let := C.ne k; let := hPne k; let := hPk k
    obtain ⟨c, hc⟩ := hFiber (C.vol k) (P k)
    exact r400_mass_refinement famV β hc (C.fam k)
  have hcov1 : t ∩ r401_box M s ⊆ ⋃ k, r401_box (P k) (G k) := by
    intro x hx
    obtain ⟨hxt, hxs⟩ := hx
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hsub hxt)
    let := C.ne k; let := hPne k; let := hPk k; let := hMk k
    have hkvol : x.1 (C.vol k) ∈ C.fam k := hk
    refine Set.mem_iUnion.mpr ⟨k, ?_⟩
    show x.1 (P k) ∈ G k
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by rw [(x.2 (C.vol k) (P k))]; exact hkvol⟩,
        by rw [(x.2 M (P k))]; exact hxs⟩
  have hcov2 : t \ r401_box M s ⊆ ⋃ k, r401_box (P k) (F k \ G k) := by
    intro x hx
    obtain ⟨hxt, hxs⟩ := hx
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hsub hxt)
    let := C.ne k; let := hPne k; let := hPk k; let := hMk k
    have hkvol : x.1 (C.vol k) ∈ C.fam k := hk
    refine Set.mem_iUnion.mpr ⟨k, ?_⟩
    show x.1 (P k) ∈ F k \ G k
    have hFmem : x.1 (P k) ∈ F k :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [(x.2 (C.vol k) (P k))]; exact hkvol⟩
    have hGneg : x.1 (P k) ∉ G k := by
      intro hGmem
      have h : r394_cfgProj (L := M) (L' := P k) (x.1 (P k)) ∈ s :=
        (Finset.mem_filter.mp hGmem).2
      rw [x.2 M (P k)] at h
      exact hxs h
    exact Finset.mem_sdiff.mpr ⟨hFmem, hGneg⟩
  have e1 : r401_outer famV β (t ∩ r401_box M s)
      ≤ ∑' k, @r400_cylMass famV β (P k) (hPne k) (G k) :=
    sInf_le ⟨⟨P, hPne, G⟩, hcov1, rfl⟩
  have e2 : r401_outer famV β (t \ r401_box M s)
      ≤ ∑' k, @r400_cylMass famV β (P k) (hPne k) (F k \ G k) :=
    sInf_le ⟨⟨P, hPne, fun k => F k \ G k⟩, hcov2, rfl⟩
  calc r401_outer famV β (t ∩ r401_box M s)
        + r401_outer famV β (t \ r401_box M s)
      ≤ (∑' k, @r400_cylMass famV β (P k) (hPne k) (G k))
        + ∑' k, @r400_cylMass famV β (P k) (hPne k) (F k \ G k) :=
          add_le_add e1 e2
    _ = ∑' k, (@r400_cylMass famV β (P k) (hPne k) (G k)
        + @r400_cylMass famV β (P k) (hPne k) (F k \ G k)) :=
          tsum_add.symm
    _ = ∑' k, @r400_cylMass famV β (P k) (hPne k) (F k) :=
          tsum_congr (fun k => hmass k)
    _ = ∑' k, @r400_cylMass famV β (C.vol k) (C.ne k) (C.fam k) :=
          tsum_congr (fun k => href k)
    _ = r401_coverSum famV β C := rfl

theorem r402_cyl_carath
    (famV : (M : ℕ) → (((Fin 4 → ZMod M) → ZMod M) → ℝ)) (β : ℝ)
    {L : ℕ} [NeZero L]
    (g : ((Fin 4 → ZMod L) → ZMod L)) (hFiber : r402_FiberRider famV β) :
    @MeasurableSet r397_Thread (r402_sigmaCarath famV β) (r398_cyl g) := by
  rw [r401_cyl_eq_box g]
  exact r402_box_carath famV β {g} hFiber

def r402_cylFamilyPos : Set (Set r397_Thread) :=
  {A : Set r397_Thread | ∃ (L : ℕ) (g : ((Fin 4 → ZMod L) → ZMod L)),
    0 < L ∧ A = {t : r397_Thread | t.1 L = g}}

@[instance_reducible]
def r402_sigmaPos : MeasurableSpace r397_Thread :=
  MeasurableSpace.generateFrom r402_cylFamilyPos

theorem r402_sigmaPos_le :
    r402_sigmaPos ≤ r401_sigma := by
  refine MeasurableSpace.generateFrom_le ?_
  rintro A ⟨L, g, _, rfl⟩
  exact MeasurableSpace.measurableSet_generateFrom ⟨L, g, rfl⟩

theorem r402_sigmaPos_le_carath
    (famV : (M : ℕ) → (((Fin 4 → ZMod M) → ZMod M) → ℝ)) (β : ℝ)
    (hFiber : r402_FiberRider famV β) :
    r402_sigmaPos ≤ r402_sigmaCarath famV β := by
  refine MeasurableSpace.generateFrom_le ?_
  rintro A ⟨L, g, hLpos, rfl⟩
  have : NeZero L := ⟨by omega⟩
  exact r402_cyl_carath famV β g hFiber

/-! ### 5. The induced measure -/

noncomputable def r402_mu
    (famV : (M : ℕ) → (((Fin 4 → ZMod M) → ZMod M) → ℝ)) (β : ℝ) :
    @Measure r397_Thread (r402_sigmaCarath famV β) :=
  @OuterMeasure.toMeasure r397_Thread (r402_sigmaCarath famV β) (r402_outerM famV β) le_rfl

theorem r402_mu_apply
    (famV : (M : ℕ) → (((Fin 4 → ZMod M) → ZMod M) → ℝ)) (β : ℝ)
    (A : Set r397_Thread)
    (h : @MeasurableSet r397_Thread (r402_sigmaCarath famV β) A) :
    r402_mu famV β A = r401_outer famV β A :=
  @toMeasure_apply r397_Thread (r402_sigmaCarath famV β) (r402_outerM famV β) le_rfl A h

/-! ### 6. The extension agreement -/

theorem r402_mu_box_eq
    (famV : (M : ℕ) → (((Fin 4 → ZMod M) → ZMod M) → ℝ)) (β : ℝ)
    {M : ℕ} [NeZero M]
    (s : Finset ((Fin 4 → ZMod M) → ZMod M))
    (hσ : r402_SigmaRider famV β) (hFiber : r402_FiberRider famV β) :
    r402_mu famV β (r401_box M s) = r400_cylMass famV β s := by
  rw [r402_mu_apply famV β _ (r402_box_carath famV β s hFiber)]
  exact r401_outer_box_eq famV β s hσ

theorem r402_mu_cyl_eq
    (famV : (M : ℕ) → (((Fin 4 → ZMod M) → ZMod M) → ℝ)) (β : ℝ)
    {L : ℕ} [NeZero L]
    (g : ((Fin 4 → ZMod L) → ZMod L))
    (hσ : r402_SigmaRider famV β) (hFiber : r402_FiberRider famV β) :
    r402_mu famV β (r398_cyl g) = r398_cylMass famV β g := by
  rw [r401_cyl_eq_box g, ← r400_mass_cyl famV β g]
  exact r402_mu_box_eq famV β ({g} : Finset ((Fin 4 → ZMod L) → ZMod L)) hσ hFiber

/-! ### 7. The uniqueness -/

theorem r402_mass_univ
    (famV : (M : ℕ) → (((Fin 4 → ZMod M) → ZMod M) → ℝ)) (β : ℝ) :
    r400_cylMass famV β
      (Finset.univ : Finset ((Fin 4 → ZMod 1) → ZMod 1)) = 1 := by
  have h1 : ∑' g : ((Fin 4 → ZMod 1) → ZMod 1),
      (r393_pmf famV β 1) g = 1 :=
    PMF.tsum_coe (r393_pmf famV β 1)
  rw [tsum_fintype] at h1
  exact h1

theorem r402_mu_unique
    (famV : (M : ℕ) → (((Fin 4 → ZMod M) → ZMod M) → ℝ)) (β : ℝ)
    (hσ : r402_SigmaRider famV β) (hFiber : r402_FiberRider famV β)
    (ν : @Measure r397_Thread r402_sigmaPos)
    (hν : ∀ (M : ℕ) [NeZero M]
      (s : Finset ((Fin 4 → ZMod M) → ZMod M)),
      ν (r401_box M s) = r400_cylMass famV β s) :
    ∀ A, @MeasurableSet r397_Thread r402_sigmaPos A →
      ν A = r402_mu famV β A := by
  have hbox1 : (r401_box 1
      (Finset.univ : Finset ((Fin 4 → ZMod 1) → ZMod 1))) = Set.univ := by
    ext t
    exact ⟨fun _ => trivial, fun _ => Finset.mem_univ (t.1 1)⟩
  have hνuniv : ν Set.univ = 1 := by
    rw [← hbox1, hν 1 Finset.univ]
    exact r402_mass_univ famV β
  have hμuniv : r402_mu famV β Set.univ = 1 := by
    rw [← hbox1, r402_mu_box_eq famV β Finset.univ hσ hFiber]
    exact r402_mass_univ famV β
  have hνle : ∀ A, @MeasurableSet r397_Thread r402_sigmaPos A →
      ν A ≤ r402_mu famV β A := by
    intro A hAmeas
    have hcov : ∀ r ∈ r401_coverSums famV β A, ν A ≤ r := by
      rintro r ⟨C, hsub, rfl⟩
      refine le_trans (measure_mono hsub) ?_
      refine le_trans (measure_iUnion_le (fun i => r401_box (C.vol i) (C.fam i))) ?_
      show (∑' i, ν (r401_box (C.vol i) (C.fam i))) ≤ r401_coverSum famV β C
      exact (tsum_congr (fun i => @hν (C.vol i) (C.ne i) (C.fam i))).le
    refine le_trans (le_sInf hcov) ?_
    exact (r402_mu_apply famV β A
      (r402_sigmaPos_le_carath famV β hFiber A hAmeas)).symm.le
  intro A hAmeas
  refine le_antisymm (hνle A hAmeas) ?_
  have hAc : @MeasurableSet r397_Thread r402_sigmaPos Aᶜ := hAmeas.compl
  have hμA : @MeasurableSet r397_Thread (r402_sigmaCarath famV β) A :=
    r402_sigmaPos_le_carath famV β hFiber A hAmeas
  have hνadd : ν A + ν Aᶜ = 1 := by
    rw [← hνuniv]
    exact @measure_add_measure_compl r397_Thread r402_sigmaPos ν A hAmeas
  have hμadd : r402_mu famV β A + r402_mu famV β Aᶜ = 1 := by
    rw [← hμuniv]
    exact @measure_add_measure_compl r397_Thread (r402_sigmaCarath famV β)
      (r402_mu famV β) A hμA
  have hνc := hνle Aᶜ hAc
  by_contra hcon
  push Not at hcon
  have hfinμ : r402_mu famV β Aᶜ ≠ ⊤ := by
    have hle : r402_mu famV β Aᶜ ≤ r402_mu famV β Set.univ :=
      measure_mono (Set.subset_univ _)
    rw [hμuniv] at hle
    exact fun h => by rw [h] at hle; exact absurd hle (by simp)
  have hlow : (1 : ℝ≥0∞) ≤ ν A + r402_mu famV β Aᶜ := by
    rw [← hνadd]
    exact add_le_add (le_refl _) hνc
  have hhigh : ν A + r402_mu famV β Aᶜ < 1 := by
    have hlt := ENNReal.add_lt_add_right hfinμ hcon
    rw [hμadd] at hlt
    exact hlt
  exact absurd (lt_of_le_of_lt hlow hhigh) (lt_irrefl (1 : ℝ≥0∞))

end GaugeCylinderCaratheodory
end
