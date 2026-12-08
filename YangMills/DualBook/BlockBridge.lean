/-
YangMills/DualBook/BlockBridge.lean — namespace BlockBridge — baseline d7aedc5
(R300, 116/116 green, notary 27/27 clean) — +1 import to FullComposite expecting 117/117.

R301 — THE TOLL-ROOT CRT / BLOCK-DECOMPOSITION BRIDGE (Gemini's honest border #1,
discharged): the multi-root kernel classified. `dwin L u = 0` forces the explicit
`bsum` block form — `hblk` in `r300_mixed_contraction` / `r300_uniform_in_L`
walks out of the statement as a carried hypothesis and comes back as a theorem.

THE ROUTE, most irreducible: no polynomial operator algebra, no linear algebra —
the POINTWISE DEPTH-1 BEZOUT PEEL. One ring identity
`ddmu q.1 u k - ddmu p.1 u k = (p.1 - q.1) * u k` splits the voice between the
first two live roots; each half is annihilated by the list with the other root's
multiplicity reduced IN PLACE (the head through dwin's own recursion, the second
root through R300's green order law, one swap). The recursion measure is
`tot L + L.length` — every recursive call drops it by EXACTLY ONE. The leaves:
R298's toll form at the nonzero roots, the delta-block at the zero root at depth
one (the nilpotent scope, R300's honest border #2, carried named). The witness
amplitudes are STRENGTHENED — zero-padded at their own range edges — so the
peel's assembly is PURE ADDITION; the module carries one Classical if per
strip-lift and nothing else.

The load-bearing hypothesis is named and priced: the toll roots pairwise
DISTINCT (`List.Pairwise` on the roots). Without it the theorem is FALSE — the
kernel of `[(8, 1), (8, 1)]` holds `k * 8 ^ k`, no block form does — and the
preflight prices the counterexample exactly.

Teeth, all symbolic (no decide sweeps): the both-blocks witness
(`L301w = [(2, 2), (8, 3)]`, the spans (1, 4) at 2 and (2, 3, 5) at 8 — the
window kills it and the block form holds it), the nilpotent delta-block tooth,
the dead-entry strip tooth. Verification: Monty `python3 build_fast.py`
expecting 117/117 from 116/116 at d7aedc5, notary 25/25 on
[propext, Classical.choice, Quot.sound].
-/
import YangMills.DualBook.MultiRootToll

namespace BlockBridge

open CompanionSpectrum MultiToll

/-! ## Section A — the window calculus (first principles, over a ring) -/

section Calculus

variable {R : Type*} [CommRing R]

/-- Pointwise scalar linearity of the one-step root-shifted difference. -/
theorem ddmu_smul (mu : R) (a : R) (f : ℕ → R) (k : ℕ) :
    TollLadder.ddmu mu (fun k => a * f k) k = a * TollLadder.ddmu mu f k := by
  show a * f (k + 1) - mu * (a * f k) = a * (f (k + 1) - mu * f k)
  ring

/-- Pointwise scalar linearity of the iterated root-shifted window. -/
theorem ddmum_smul (mu : R) (a : R) : ∀ (m : ℕ) (f : ℕ → R) (k : ℕ),
    TollLadder.ddmum mu m (fun k => a * f k) k
      = a * TollLadder.ddmum mu m f k := by
  intro m
  induction m with
  | zero => intro f k; rfl
  | succ n ih =>
      intro f k
      have hf : TollLadder.ddmu mu (fun k => a * f k)
          = fun k => a * TollLadder.ddmu mu f k :=
        funext (fun k => ddmu_smul mu a f k)
      show TollLadder.ddmum mu n (TollLadder.ddmu mu (fun k => a * f k)) k
          = a * TollLadder.ddmum mu n (TollLadder.ddmu mu f) k
      rw [hf, ih (TollLadder.ddmu mu f) k]

/-- Pointwise scalar linearity of the list window. -/
theorem dwin_smul : ∀ (L : List (R × ℕ)) (a : R) (f : ℕ → R) (k : ℕ),
    MultiToll.dwin L (fun k => a * f k) k = a * MultiToll.dwin L f k := by
  intro L
  induction L with
  | nil => intro a f k; rfl
  | cons p ps ih =>
      intro a f k
      have hf : TollLadder.ddmum p.1 p.2 (fun k => a * f k)
          = fun k => a * TollLadder.ddmum p.1 p.2 f k :=
        funext (fun k => ddmum_smul p.1 a p.2 f k)
      show MultiToll.dwin ps (TollLadder.ddmum p.1 p.2 (fun k => a * f k)) k
          = a * MultiToll.dwin ps (TollLadder.ddmum p.1 p.2 f) k
      rw [hf, ih a (TollLadder.ddmum p.1 p.2 f) k]

/-- THE POINTWISE DEPTH-1 BEZOUT PEEL: two one-step windows at distinct roots
differ by exactly the root gap times the voice — the whole CRT engine, one ring. -/
theorem ddmu_bezout (p q : R × ℕ) (u : ℕ → R) (k : ℕ) :
    TollLadder.ddmu q.1 u k - TollLadder.ddmu p.1 u k = (p.1 - q.1) * u k := by
  show (u (k + 1) - q.1 * u k) - (u (k + 1) - p.1 * u k) = (p.1 - q.1) * u k
  ring

/-- The one-step window kills the zero voice. -/
theorem ddmu_zero_fn (mu : R) :
    TollLadder.ddmu mu (fun _ => (0 : R)) = fun _ => (0 : R) := by
  funext k
  show (0 : R) - mu * (0 : R) = (0 : R)
  ring

/-- The iterated window kills the zero voice. -/
theorem ddmum_zero_fn (mu : R) : ∀ (m : ℕ),
    TollLadder.ddmum mu m (fun _ => (0 : R)) = fun _ => (0 : R) := by
  intro m
  induction m with
  | zero => rfl
  | succ n ih =>
      funext k
      rw [TollLadder.ddmum_succ, ddmu_zero_fn, ih]

/-- THE HEAD PEEL, one multiplicity deep: the head root's last difference can
be pulled out of the window — the identity that feeds the p-side of the CRT
recursion (pure def-unfold, no commutation needed). -/
theorem dwin_peel_head (mu : R) (m : ℕ) (ps : List (R × ℕ)) (u : ℕ → R) (k : ℕ) :
    MultiToll.dwin ((mu, m + 1) :: ps) u k
      = MultiToll.dwin ((mu, m) :: ps) (TollLadder.ddmu mu u) k := rfl

/-- A zero-multiplicity entry is a no-op: the window skips it (pure def-unfold). -/
theorem dwin_skip (mu : R) (ps : List (R × ℕ)) (f : ℕ → R) (k : ℕ) :
    MultiToll.dwin ((mu, 0) :: ps) f k = MultiToll.dwin ps f k := rfl

/-- THE SWAP: the first two roots of the window commute (R300's order law, one
instance) — the identity that feeds the q-side of the CRT recursion. -/
theorem dwin_swap (p q : R × ℕ) (rest : List (R × ℕ)) (f : ℕ → R) (k : ℕ) :
    MultiToll.dwin (p :: q :: rest) f k
      = MultiToll.dwin (q :: p :: rest) f k := by
  show MultiToll.dwin rest (TollLadder.ddmum q.1 q.2 (TollLadder.ddmum p.1 p.2 f)) k
      = MultiToll.dwin rest (TollLadder.ddmum p.1 p.2 (TollLadder.ddmum q.1 q.2 f)) k
  rw [MultiToll.ddmum_comm q.1 p.1 q.2 p.2 f]

end Calculus

/-! ## Section B — the block-sum calculus (over the complexes) -/

/-- The total multiplicity of a list — one half of the recursion's measure. -/
def tot : List (ℂ × ℕ) → ℕ
  | [] => 0
  | p :: ps => p.2 + tot ps

/-- The empty list carries nothing. -/
theorem tot_nil : tot [] = 0 := rfl

/-- The head's multiplicity rides the recursion (stated over the explicit
pair so every measure rewrite feeds omega clean atoms, no projections). -/
theorem tot_cons (mu : ℂ) (m : ℕ) (ps : List (ℂ × ℕ)) :
    tot ((mu, m) :: ps) = m + tot ps := rfl

/-- AGREEMENT ON THE RANGES: two amplitude functions that agree on each entry's
own range give the same block sum — the only agreement the lifts ever need (off
the ranges the amplitudes are free, and the vacuous zero-multiplicity case is
carried by the range emptiness itself). -/
theorem bsum_agree_range : ∀ (L : List (ℂ × ℕ)) (b b' : ℂ × ℕ → ℕ → ℂ) (k : ℕ),
    (∀ r ∈ L, ∀ j, j < r.2 → b r j = b' r j) →
    MultiToll.bsum b L k = MultiToll.bsum b' L k := by
  intro L
  induction L with
  | nil => intro b b' k _; rfl
  | cons p ps ih =>
      intro b b' k h
      show p.1 ^ k * ∑ j ∈ Finset.range p.2, b p j * TollLadder.bino j k
          + MultiToll.bsum b ps k
          = p.1 ^ k * ∑ j ∈ Finset.range p.2, b' p j * TollLadder.bino j k
          + MultiToll.bsum b' ps k
      have hp : ∀ j ∈ Finset.range p.2, b p j * TollLadder.bino j k
          = b' p j * TollLadder.bino j k := by
        intro j hj
        rw [h p List.mem_cons_self j (Finset.mem_range.1 hj)]
      rw [Finset.sum_congr rfl hp,
        ih b b' k (fun r hr j hj => h r (List.mem_cons_of_mem _ hr) j hj)]

/-- The block sum distributes over amplitude addition. -/
theorem bsum_add : ∀ (L : List (ℂ × ℕ)) (b b' : ℂ × ℕ → ℕ → ℂ) (k : ℕ),
    MultiToll.bsum (fun r j => b r j + b' r j) L k
      = MultiToll.bsum b L k + MultiToll.bsum b' L k := by
  intro L
  induction L with
  | nil => intro b b' k; simp [MultiToll.bsum]
  | cons p ps ih =>
      intro b b' k
      show p.1 ^ k * ∑ j ∈ Finset.range p.2, (b p j + b' p j) * TollLadder.bino j k
          + MultiToll.bsum (fun r j => b r j + b' r j) ps k
          = (p.1 ^ k * ∑ j ∈ Finset.range p.2, b p j * TollLadder.bino j k
          + MultiToll.bsum b ps k)
          + (p.1 ^ k * ∑ j ∈ Finset.range p.2, b' p j * TollLadder.bino j k
          + MultiToll.bsum b' ps k)
      have hdist : ∀ j ∈ Finset.range p.2,
          (b p j + b' p j) * TollLadder.bino j k
            = b p j * TollLadder.bino j k + b' p j * TollLadder.bino j k := by
        intro j _; ring
      rw [Finset.sum_congr rfl hdist, Finset.sum_add_distrib, ih b b' k]
      ring

/-- THE STRIP LIFT: a dead (zero-multiplicity) entry at the head contributes
nothing to the block sum, whatever its amplitudes — the empty range kills them. -/
theorem bsum_strip_head (z : ℂ × ℕ) (hz : z.2 = 0) (ps : List (ℂ × ℕ))
    (b : ℂ × ℕ → ℕ → ℂ) (k : ℕ) :
    MultiToll.bsum (fun r j => if r = z then 0 else b r j) (z :: ps) k
      = MultiToll.bsum b ps k := by
  classical
  have htail : MultiToll.bsum (fun r j => if r = z then 0 else b r j) ps k
      = MultiToll.bsum b ps k :=
    bsum_agree_range ps (fun r j => if r = z then 0 else b r j) b k
      (fun r hr j hj => by
        by_cases hrz : r = z
        · rw [hrz, hz] at hj
          exact absurd hj (Nat.not_lt_zero j)
        · show (if r = z then 0 else b r j) = b r j
          simp [hrz])
  show z.1 ^ k * ∑ j ∈ Finset.range z.2,
        (if z = z then 0 else b z j) * TollLadder.bino j k
      + MultiToll.bsum (fun r j => if r = z then 0 else b r j) ps k
      = MultiToll.bsum b ps k
  rw [hz, Finset.range_zero, Finset.sum_empty, mul_zero, zero_add, htail]

/-- THE DEAD-ENTRY INSERTION: a dead entry at the second position is free —
the block sum of `p :: z :: rest` with zeroed `z`-amplitudes is the block sum
of `p :: rest`. -/
theorem bsum_insert_zero (z : ℂ × ℕ) (hz : z.2 = 0) (p : ℂ × ℕ)
    (rest : List (ℂ × ℕ)) (b : ℂ × ℕ → ℕ → ℂ) (k : ℕ) (hp : p ≠ z)
    (_hr : ∀ r ∈ rest, r ≠ z) :
    MultiToll.bsum (fun r j => if r = z then 0 else b r j) (p :: z :: rest) k
      = MultiToll.bsum b (p :: rest) k := by
  classical
  have hstripped : MultiToll.bsum (fun r j => if r = z then 0 else b r j) (z :: rest) k
      = MultiToll.bsum b rest k :=
    bsum_strip_head z hz rest b k
  have htp : ∀ j ∈ Finset.range p.2,
      (if p = z then 0 else b p j) * TollLadder.bino j k
        = b p j * TollLadder.bino j k := by
    intro j _; simp [hp]
  show p.1 ^ k * ∑ j ∈ Finset.range p.2, (if p = z then 0 else b p j)
        * TollLadder.bino j k
      + MultiToll.bsum (fun r j => if r = z then 0 else b r j) (z :: rest) k
      = p.1 ^ k * ∑ j ∈ Finset.range p.2, b p j * TollLadder.bino j k
      + MultiToll.bsum b rest k
  rw [hstripped, Finset.sum_congr rfl htp]

/-- THE KEY-SHIFT LIFT (the CRT assembly's workhorse): reducing the head's
multiplicity in place shifts the amplitude KEY — the lift copies the reduced
key's amplitudes up to the full key, zero at the range edge, and leaves every
other key untouched. -/
theorem bsum_lift_shift (mu : ℂ) (m : ℕ) (ps : List (ℂ × ℕ))
    (b : ℂ × ℕ → ℕ → ℂ) (k : ℕ)
    (hd : ∀ r ∈ ps, r ≠ ((mu : ℂ), m + 1)) :
    MultiToll.bsum
      (fun r j => if r = ((mu : ℂ), m + 1) then (if j = m then 0 else b (mu, m) j)
        else b r j) ((mu, m + 1) :: ps) k
      = MultiToll.bsum b ((mu, m) :: ps) k := by
  classical
  have hhead : ∑ j ∈ Finset.range (m + 1),
      (if j = m then 0 else b (mu, m) j) * TollLadder.bino j k
      = ∑ j ∈ Finset.range m, b (mu, m) j * TollLadder.bino j k := by
    have hcongr : ∑ j ∈ Finset.range m,
        (if j = m then 0 else b (mu, m) j) * TollLadder.bino j k
        = ∑ j ∈ Finset.range m, b (mu, m) j * TollLadder.bino j k :=
      Finset.sum_congr rfl (fun j hjmem => by
        have hjm : j ≠ m := (Finset.mem_range.1 hjmem).ne
        simp [hjm])
    rw [Finset.sum_range_succ, hcongr]
    simp
  have htail : MultiToll.bsum
      (fun r j => if r = ((mu : ℂ), m + 1) then (if j = m then 0 else b (mu, m) j)
        else b r j) ps k
      = MultiToll.bsum b ps k :=
    bsum_agree_range ps
      (fun r j => if r = ((mu : ℂ), m + 1) then (if j = m then 0 else b (mu, m) j)
        else b r j) b k
      (fun r hr j _ => by
        show (if r = ((mu : ℂ), m + 1) then (if j = m then 0 else b (mu, m) j)
            else b r j) = b r j
        simp [hd r hr])
  show mu ^ k * ∑ j ∈ Finset.range (m + 1),
        (if ((mu : ℂ), m + 1) = ((mu : ℂ), m + 1) then (if j = m then 0 else b (mu, m) j)
          else b ((mu : ℂ), m + 1) j) * TollLadder.bino j k
      + MultiToll.bsum (fun r j => if r = ((mu : ℂ), m + 1) then (if j = m then 0 else b (mu, m) j)
        else b r j) ps k
      = mu ^ k * ∑ j ∈ Finset.range m, b (mu, m) j * TollLadder.bino j k
      + MultiToll.bsum b ps k
  rw [Finset.sum_congr rfl (fun j _ => by
        show (if ((mu : ℂ), m + 1) = ((mu : ℂ), m + 1) then (if j = m then 0 else b (mu, m) j)
            else b ((mu : ℂ), m + 1) j) * TollLadder.bino j k
            = (if j = m then 0 else b (mu, m) j) * TollLadder.bino j k
        simp),
    hhead, htail]

/-! ## Section C — the kernel classification (the toll-root CRT) -/

/-- THE MULTI-ROOT KERNEL CLASSIFICATION (the toll-root CRT, R300's honest
border #1 discharged): any voice killed by the whole list window decomposes
into the explicit `bsum` block form, with the amplitudes zero-padded at their
own range edges (the strengthened witness that makes the peel's assembly pure
addition). The toll roots must be pairwise DISTINCT — the hypothesis is
load-bearing: at a repeated root the kernel is strictly bigger than the block
form (the preflight prices the counterexample `k * 8 ^ k` at `[(8, 1), (8, 1)]`).
The nilpotent scope (each root nonzero, or held at most once) is R300's honest
border #2, carried named, not hidden. Induction on `tot L + L.length` — every
recursive call drops the measure by exactly one: the peel reduces one
multiplicity in place, the strips drop one dead entry. -/
theorem r301_kernel_blocks : ∀ (M : ℕ) (L : List (ℂ × ℕ)) (u : ℕ → ℂ),
    tot L + L.length = M →
    L.Pairwise (fun p q => p.1 ≠ q.1) →
    (∀ p ∈ L, p.1 ≠ 0 ∨ p.2 ≤ 1) →
    (∀ k, MultiToll.dwin L u k = 0) →
    ∃ b : ℂ × ℕ → ℕ → ℂ,
      (∀ p ∈ L, ∀ j, p.2 ≤ j → b p j = 0) ∧
      (∀ k, u k = MultiToll.bsum b L k) := by
  classical
  intro M
  induction M with
  | zero =>
      intro L u hM _ _ hwind
      cases L with
      | nil =>
          refine ⟨fun _ _ => 0, fun p hp => ?_, fun k => ?_⟩
          · cases hp
          · show u k = 0
            exact hwind k
      | cons p ps =>
          rcases p with ⟨pmu, pm⟩
          rw [tot_cons, List.length_cons] at hM
          omega
  | succ M ih =>
      intro L u hM hpw hnil hwind
      cases L with
      | nil => rw [tot_nil, List.length_nil] at hM; omega
      | cons p ps =>
      rcases p with ⟨pmu, pm⟩
      cases ps with
      | nil =>
          -- THE LEAF: one entry, the window is the single root's toll ladder
          have hu : ∀ k, TollLadder.ddmum pmu pm u k = 0 := fun k => hwind k
          by_cases hp0 : pmu = 0
          · -- the nilpotent leaf: the delta-block, R300's honest border #2
            rcases hnil (pmu, pm) List.mem_cons_self with h1 | h2
            · exact absurd hp0 h1
            have hp2 : pm ≤ 1 := h2
            cases pm with
            | zero =>
              -- depth zero: the window is the identity, the voice is zero
              have hpu : ∀ k, u k = 0 := fun k => hu k
              refine ⟨fun _ _ => 0, ?_, fun k => ?_⟩
              · intro r hr j _
                rcases List.mem_cons.1 hr with rfl | hr0
                · rfl
                · cases hr0
              · have h0 := hpu k
                show u k = pmu ^ k * ∑ j ∈ Finset.range 0,
                    0 * TollLadder.bino j k + 0
                rw [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
                exact h0
            | succ pm' =>
              -- depth one at the zero root: the delta-block at the head
              have hpm'0 : pm' = 0 := by omega
              subst hpm'0
              have hpu : ∀ k, u (k + 1) = 0 := by
                intro k
                have h0 : u (k + 1) - pmu * u k = 0 := hu k
                rw [hp0, zero_mul, sub_eq_zero] at h0
                exact h0
              refine ⟨fun _ j => if j = 0 then u 0 else 0, ?_, fun k => ?_⟩
              · intro r hr j hj
                rcases List.mem_cons.1 hr with rfl | hr0
                · have hj1 : (1 : ℕ) ≤ j := hj
                  cases j with
                  | zero => exact absurd hj1 (by omega)
                  | succ j' => simp
                · cases hr0
              · show u k = pmu ^ k * ∑ j ∈ Finset.range (0 + 1),
                    (if j = 0 then u 0 else 0) * TollLadder.bino j k + 0
                rw [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
                  TollLadder.bino_zero]
                simp only [↓reduceIte, zero_add]
                cases k with
                | zero =>
                    show u 0 = pmu ^ 0 * (u 0 * 1) + 0
                    rw [pow_zero]
                    ring
                | succ k' =>
                    show u (k' + 1) = pmu ^ (k' + 1) * (u 0 * 1) + 0
                    rw [hpu k', hp0, zero_pow (Nat.succ_ne_zero k')]
                    ring
          · -- the nonzero leaf: R298's toll form, zero-padded up to the range
            obtain ⟨c, hc⟩ := TollLadder.r298_toll_form pmu hp0 pm u hu
            refine ⟨fun _ j => if j < pm then c j else 0, ?_, fun k => ?_⟩
            · intro r hr j hj
              rcases List.mem_cons.1 hr with rfl | hr0
              · have hj' : pm ≤ j := hj
                show (if j < pm then c j else 0) = 0
                simp [Nat.not_lt.mpr hj']
              · cases hr0
            · have hsum : ∑ j ∈ Finset.range pm, (if j < pm then c j else 0)
                    * TollLadder.bino j k
                    = ∑ j ∈ Finset.range pm, c j * TollLadder.bino j k :=
                Finset.sum_congr rfl (fun j hj => by
                  show (if j < pm then c j else 0) * TollLadder.bino j k
                      = c j * TollLadder.bino j k
                  simp [Finset.mem_range.1 hj])
              calc u k = pmu ^ k * ∑ j ∈ Finset.range pm, c j * TollLadder.bino j k :=
                    hc k
                _ = pmu ^ k * ∑ j ∈ Finset.range pm,
                    (if j < pm then c j else 0) * TollLadder.bino j k := by rw [hsum]
                _ = (pmu ^ k * ∑ j ∈ Finset.range pm,
                    (if j < pm then c j else 0) * TollLadder.bino j k) + 0 := by ring
                _ = MultiToll.bsum (fun _ j => if j < pm then c j else 0)
                    [(pmu, pm)] k := rfl
      | cons q rest =>
      rcases q with ⟨qmu, qm⟩
      rcases List.pairwise_cons.1 hpw with ⟨hhead, hpw'⟩
      rcases List.pairwise_cons.1 hpw' with ⟨hqhead, hpw''⟩
      by_cases hp0m : pm = 0
      · -- STRIP THE DEAD HEAD: a zero-multiplicity entry is a window no-op
        subst hp0m
        have hwind' : ∀ k, MultiToll.dwin ((qmu, qm) :: rest) u k = 0 := by
          intro k
          have h0 := hwind k
          rw [MultiToll.dwin_cons] at h0
          show MultiToll.dwin ((qmu, qm) :: rest) u k = 0
          exact h0
        have hM' : tot ((qmu, qm) :: rest) + ((qmu, qm) :: rest).length = M := by
          rw [tot_cons, List.length_cons]
          rw [tot_cons, tot_cons, List.length_cons, List.length_cons] at hM
          omega
        have hPw' : ((qmu, qm) :: rest).Pairwise (fun p q => p.1 ≠ q.1) :=
          List.Pairwise.cons hqhead hpw''
        have hnil' : ∀ r ∈ (qmu, qm) :: rest, r.1 ≠ 0 ∨ r.2 ≤ 1 :=
          fun r hr => hnil r (List.mem_cons_of_mem _ hr)
        obtain ⟨b', hpad', hsum'⟩ := ih ((qmu, qm) :: rest) u hM' hPw' hnil' hwind'
        refine ⟨fun r j => if r = ((pmu : ℂ), 0) then 0 else b' r j, ?_, fun k => ?_⟩
        · intro r hr j hj
          rcases List.mem_cons.1 hr with rfl | hr'
          · show (if ((pmu : ℂ), 0) = ((pmu : ℂ), 0) then 0
                else b' ((pmu : ℂ), 0) j) = 0
            simp
          · have hne : r ≠ ((pmu : ℂ), 0) := fun hreq =>
              hhead r hr' (congrArg Prod.fst hreq).symm
            simp [hne, hpad' r hr' j hj]
        · have hagree : MultiToll.bsum (fun r j => if r = ((pmu : ℂ), 0) then 0
                else b' r j) ((qmu, qm) :: rest) k
              = MultiToll.bsum b' ((qmu, qm) :: rest) k :=
            bsum_agree_range _ _ b' k (fun r hr j _ => by
              show (if r = ((pmu : ℂ), 0) then 0 else b' r j) = b' r j
              have hne : r ≠ ((pmu : ℂ), 0) := by
                intro hreq
                exact hhead r hr (congrArg Prod.fst hreq).symm
              simp [hne])
          show u k = pmu ^ k * ∑ j ∈ Finset.range 0,
              (if ((pmu : ℂ), 0) = ((pmu : ℂ), 0) then 0
                else b' ((pmu : ℂ), 0) j) * TollLadder.bino j k
              + MultiToll.bsum (fun r j => if r = ((pmu : ℂ), 0) then 0
                  else b' r j) ((qmu, qm) :: rest) k
          rw [Finset.range_zero, Finset.sum_empty, mul_zero, zero_add, hagree,
            hsum' k]
      · -- the head is live; check the second entry
        by_cases hq0m : qm = 0
        · -- STRIP THE DEAD SECOND: swap it to the head, then a no-op
          subst hq0m
          have hwind' : ∀ k, MultiToll.dwin ((pmu, pm) :: rest) u k = 0 := by
            intro k
            have h0 := hwind k
            rw [MultiToll.dwin_cons, MultiToll.dwin_cons] at h0
            show MultiToll.dwin ((pmu, pm) :: rest) u k = 0
            exact h0
          have hM' : tot ((pmu, pm) :: rest) + ((pmu, pm) :: rest).length = M := by
            rw [tot_cons, List.length_cons]
            rw [tot_cons, tot_cons, List.length_cons, List.length_cons] at hM
            omega
          have hPw' : ((pmu, pm) :: rest).Pairwise (fun p q => p.1 ≠ q.1) :=
            List.Pairwise.cons (fun x hx => hhead x (List.mem_cons_of_mem _ hx)) hpw''
          have hnil' : ∀ r ∈ (pmu, pm) :: rest, r.1 ≠ 0 ∨ r.2 ≤ 1 := by
            intro r hr
            rcases List.mem_cons.1 hr with rfl | hr'
            · exact hnil (pmu, pm) List.mem_cons_self
            · exact hnil r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr'))
          obtain ⟨b', hpad', hsum'⟩ := ih ((pmu, pm) :: rest) u hM' hPw' hnil' hwind'
          have hpne : ((pmu : ℂ), pm) ≠ ((qmu : ℂ), 0) := by
            intro h
            exact hhead (qmu, 0) List.mem_cons_self (congrArg Prod.fst h)
          have hrne : ∀ r ∈ rest, r ≠ ((qmu : ℂ), 0) := fun r hr =>
            fun h => hqhead r hr (congrArg Prod.fst h).symm
          refine ⟨fun r j => if r = ((qmu : ℂ), 0) then 0 else b' r j, ?_, fun k => ?_⟩
          · intro r hr j hj
            rcases List.mem_cons.1 hr with rfl | hr'
            · show (if ((pmu : ℂ), pm) = ((qmu : ℂ), 0) then 0
                  else b' ((pmu : ℂ), pm) j) = 0
              simp [hpne]
              exact hpad' (pmu, pm) List.mem_cons_self j hj
            · rcases List.mem_cons.1 hr' with rfl | hr''
              · show (if ((qmu : ℂ), 0) = ((qmu : ℂ), 0) then 0
                    else b' ((qmu : ℂ), 0) j) = 0
                simp
              · simp [hrne r hr'', hpad' r (List.mem_cons_of_mem _ hr'') j hj]
          · have hlift := bsum_insert_zero ((qmu : ℂ), 0) rfl (pmu, pm) rest b' k
              hpne hrne
            show u k = MultiToll.bsum (fun r j => if r = ((qmu : ℂ), 0) then 0
                else b' r j) ((pmu, pm) :: (qmu, 0) :: rest) k
            rw [hlift, hsum' k]
        · -- THE PEEL: both live roots, the pointwise depth-1 Bezout split
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp0m
          obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq0m
          rw [tot_cons, tot_cons, List.length_cons, List.length_cons] at hM
          have hd0 : pmu - qmu ≠ 0 := by
            intro h
            exact hhead (qmu, n + 1) List.mem_cons_self (sub_eq_zero.1 h)
          -- the two half-voices are annihilated by the reduced lists
          have hkillp : ∀ k, MultiToll.dwin ((pmu, m) :: (qmu, n + 1) :: rest)
              (fun k => -((pmu - qmu)⁻¹) * TollLadder.ddmu pmu u k) k = 0 := by
            intro k
            have h1 := dwin_smul ((pmu, m) :: (qmu, n + 1) :: rest)
              (-((pmu - qmu)⁻¹)) (TollLadder.ddmu pmu u) k
            have h3 : MultiToll.dwin ((pmu, m) :: (qmu, n + 1) :: rest)
                (TollLadder.ddmu pmu u) k = 0 := by
              rw [← dwin_peel_head pmu m ((qmu, n + 1) :: rest) u k]
              exact hwind k
            rw [h1, h3, mul_zero]
          have hkillq : ∀ k, MultiToll.dwin ((qmu, n) :: (pmu, m + 1) :: rest)
              (fun k => (pmu - qmu)⁻¹ * TollLadder.ddmu qmu u k) k = 0 := by
            intro k
            have h1 := dwin_smul ((qmu, n) :: (pmu, m + 1) :: rest)
              ((pmu - qmu)⁻¹) (TollLadder.ddmu qmu u) k
            have h3 : MultiToll.dwin ((qmu, n) :: (pmu, m + 1) :: rest)
                (TollLadder.ddmu qmu u) k = 0 := by
              rw [← dwin_peel_head qmu n ((pmu, m + 1) :: rest) u k,
                ← dwin_swap (pmu, m + 1) (qmu, n + 1) rest u k]
              exact hwind k
            rw [h1, h3, mul_zero]
          -- the two recursions (the measure drops by exactly one each)
          have hMLp : tot ((pmu, m) :: (qmu, n + 1) :: rest)
              + ((pmu, m) :: (qmu, n + 1) :: rest).length = M := by
            rw [tot_cons, tot_cons, List.length_cons, List.length_cons]
            omega
          have hMLq : tot ((qmu, n) :: (pmu, m + 1) :: rest)
              + ((qmu, n) :: (pmu, m + 1) :: rest).length = M := by
            rw [tot_cons, tot_cons, List.length_cons, List.length_cons]
            omega
          have hPwp : ((pmu, m) :: (qmu, n + 1) :: rest).Pairwise
              (fun p q => p.1 ≠ q.1) :=
            List.Pairwise.cons (fun x hx => hhead x hx) hpw'
          have hpne : ((pmu : ℂ), m + 1) ≠ ((qmu : ℂ), n + 1) := by
            intro h
            exact hhead (qmu, n + 1) List.mem_cons_self (congrArg Prod.fst h)
          have hPwq : ((qmu, n) :: (pmu, m + 1) :: rest).Pairwise
              (fun p q => p.1 ≠ q.1) :=
            List.Pairwise.cons (fun x hx => by
              rcases List.mem_cons.1 hx with rfl | hx'
              · exact (hhead (qmu, n + 1) List.mem_cons_self).symm
              · exact hqhead x hx')
              (List.Pairwise.cons (fun x hx => hhead x (List.mem_cons_of_mem _ hx))
                hpw'')
          have hnilp : ∀ r ∈ (pmu, m) :: (qmu, n + 1) :: rest,
              r.1 ≠ 0 ∨ r.2 ≤ 1 := by
            intro r hr
            rcases List.mem_cons.1 hr with rfl | hr'
            · rcases hnil (pmu, m + 1) List.mem_cons_self with h | h
              · exact Or.inl h
              · have hm1 : m ≤ 1 := by omega
                exact Or.inr hm1
            · rcases List.mem_cons.1 hr' with rfl | hr''
              · exact hnil (qmu, n + 1) (List.mem_cons_of_mem _ List.mem_cons_self)
              · exact hnil r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr''))
          have hnilq : ∀ r ∈ (qmu, n) :: (pmu, m + 1) :: rest,
              r.1 ≠ 0 ∨ r.2 ≤ 1 := by
            intro r hr
            rcases List.mem_cons.1 hr with rfl | hr'
            · rcases hnil (qmu, n + 1) (List.mem_cons_of_mem _ List.mem_cons_self) with h | h
              · exact Or.inl h
              · have hn1 : n ≤ 1 := by omega
                exact Or.inr hn1
            · rcases List.mem_cons.1 hr' with rfl | hr''
              · exact hnil (pmu, m + 1) List.mem_cons_self
              · exact hnil r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr''))
          obtain ⟨b₁, hpad₁, hsum₁⟩ := ih ((pmu, m) :: (qmu, n + 1) :: rest)
            (fun k => -((pmu - qmu)⁻¹) * TollLadder.ddmu pmu u k) hMLp hPwp hnilp
            hkillp
          obtain ⟨b₂, hpad₂, hsum₂⟩ := ih ((qmu, n) :: (pmu, m + 1) :: rest)
            (fun k => (pmu - qmu)⁻¹ * TollLadder.ddmu qmu u k) hMLq hPwq hnilq
            hkillq
          -- the key-shift lifts (one Classical if each)
          have hd1 : ∀ r ∈ (qmu, n + 1) :: rest, r ≠ ((pmu : ℂ), m + 1) := by
            intro r hr hreq
            exact hhead r hr (congrArg Prod.fst hreq).symm
          have hd2 : ∀ r ∈ (pmu, m + 1) :: rest, r ≠ ((qmu : ℂ), n + 1) := by
            intro r hr hreq
            rcases List.mem_cons.1 hr with rfl | hr'
            · exact hpne hreq
            · exact hqhead r hr' (congrArg Prod.fst hreq).symm
          have hE1 : ∀ k, MultiToll.bsum
              (fun r j => if r = ((pmu : ℂ), m + 1) then (if j = m then 0
                else b₁ (pmu, m) j) else b₁ r j)
              ((pmu, m + 1) :: (qmu, n + 1) :: rest) k
              = MultiToll.bsum b₁ ((pmu, m) :: (qmu, n + 1) :: rest) k :=
            fun k => bsum_lift_shift pmu m ((qmu, n + 1) :: rest) b₁ k hd1
          have hE2 : ∀ k, MultiToll.bsum
              (fun r j => if r = ((qmu : ℂ), n + 1) then (if j = n then 0
                else b₂ (qmu, n) j) else b₂ r j)
              ((pmu, m + 1) :: (qmu, n + 1) :: rest) k
              = MultiToll.bsum b₂ ((qmu, n) :: (pmu, m + 1) :: rest) k := by
            intro k
            have hshift := bsum_lift_shift qmu n rest b₂ k
              (fun r hr => hd2 r (List.mem_cons_of_mem _ hr))
            have hsump : ∑ j ∈ Finset.range (m + 1),
                (if ((pmu : ℂ), m + 1) = ((qmu : ℂ), n + 1) then (if j = n then 0
                  else b₂ (qmu, n) j) else b₂ ((pmu : ℂ), m + 1) j)
                * TollLadder.bino j k
                = ∑ j ∈ Finset.range (m + 1),
                b₂ ((pmu : ℂ), m + 1) j * TollLadder.bino j k :=
              Finset.sum_congr rfl (fun j _ => by
                show (if ((pmu : ℂ), m + 1) = ((qmu : ℂ), n + 1) then (if j = n
                    then 0 else b₂ (qmu, n) j) else b₂ ((pmu : ℂ), m + 1) j)
                    * TollLadder.bino j k
                    = b₂ ((pmu : ℂ), m + 1) j * TollLadder.bino j k
                simp [hpne])
            have htaileq : MultiToll.bsum
                (fun r j => if r = ((qmu : ℂ), n + 1) then (if j = n then 0
                  else b₂ (qmu, n) j) else b₂ r j) ((qmu, n + 1) :: rest) k
                = MultiToll.bsum b₂ ((qmu, n) :: rest) k := hshift
            have hbq : MultiToll.bsum b₂ ((qmu, n) :: rest) k
                = qmu ^ k * ∑ j ∈ Finset.range n, b₂ (qmu, n) j
                  * TollLadder.bino j k + MultiToll.bsum b₂ rest k := rfl
            have hbr : MultiToll.bsum b₂ ((qmu, n) :: (pmu, m + 1) :: rest) k
                = qmu ^ k * ∑ j ∈ Finset.range n, b₂ (qmu, n) j
                  * TollLadder.bino j k
                  + (pmu ^ k * ∑ j ∈ Finset.range (m + 1),
                    b₂ ((pmu : ℂ), m + 1) j * TollLadder.bino j k
                  + MultiToll.bsum b₂ rest k) := rfl
            calc MultiToll.bsum (fun r j => if r = ((qmu : ℂ), n + 1) then (if j = n
                  then 0 else b₂ (qmu, n) j) else b₂ r j)
                  ((pmu, m + 1) :: (qmu, n + 1) :: rest) k
                = pmu ^ k * ∑ j ∈ Finset.range (m + 1),
                    (if ((pmu : ℂ), m + 1) = ((qmu : ℂ), n + 1) then (if j = n
                      then 0 else b₂ (qmu, n) j) else b₂ ((pmu : ℂ), m + 1) j)
                    * TollLadder.bino j k
                  + MultiToll.bsum (fun r j => if r = ((qmu : ℂ), n + 1) then (if j
                      = n then 0 else b₂ (qmu, n) j) else b₂ r j)
                    ((qmu, n + 1) :: rest) k := rfl
              _ = pmu ^ k * ∑ j ∈ Finset.range (m + 1),
                    b₂ ((pmu : ℂ), m + 1) j * TollLadder.bino j k
                  + MultiToll.bsum (fun r j => if r = ((qmu : ℂ), n + 1) then (if j
                      = n then 0 else b₂ (qmu, n) j) else b₂ r j)
                    ((qmu, n + 1) :: rest) k := by rw [hsump]
              _ = pmu ^ k * ∑ j ∈ Finset.range (m + 1),
                    b₂ ((pmu : ℂ), m + 1) j * TollLadder.bino j k
                  + MultiToll.bsum b₂ ((qmu, n) :: rest) k := by rw [htaileq]
              _ = MultiToll.bsum b₂ ((qmu, n) :: (pmu, m + 1) :: rest) k := by
                  rw [hbq, hbr]
                  ring
          -- assemble: pure addition of the two lifted block forms
          refine ⟨fun r j =>
              (if r = ((pmu : ℂ), m + 1) then (if j = m then 0 else b₁ (pmu, m) j)
                else b₁ r j)
              + (if r = ((qmu : ℂ), n + 1) then (if j = n then 0 else b₂ (qmu, n) j)
                else b₂ r j), ?_, fun k => ?_⟩
          · -- the padding: at each key both lifts give padded zero past the range
            intro r hr j hj
            rcases List.mem_cons.1 hr with rfl | hr'
            · -- the p-key
              have hj1 : m + 1 ≤ j := hj
              have hjm : j ≠ m := by omega
              have hmj : m ≤ j := by omega
              have h1 : b₁ (pmu, m) j = 0 :=
                hpad₁ (pmu, m) List.mem_cons_self j hmj
              have h2 : b₂ (pmu, m + 1) j = 0 :=
                hpad₂ (pmu, m + 1) (List.mem_cons_of_mem _ List.mem_cons_self) j hj
              show (if ((pmu : ℂ), m + 1) = ((pmu : ℂ), m + 1) then (if j = m then 0
                    else b₁ (pmu, m) j) else b₁ ((pmu : ℂ), m + 1) j)
                  + (if ((pmu : ℂ), m + 1) = ((qmu : ℂ), n + 1) then (if j = n then 0
                    else b₂ (qmu, n) j) else b₂ ((pmu : ℂ), m + 1) j) = 0
              simp [hjm, h1, hpne, h2]
            · rcases List.mem_cons.1 hr' with rfl | hr''
              · -- the q-key
                have hj1 : n + 1 ≤ j := hj
                have hjn : j ≠ n := by omega
                have hnj : n ≤ j := by omega
                have h2 : b₂ (qmu, n) j = 0 :=
                  hpad₂ (qmu, n) List.mem_cons_self j hnj
                have h1 : b₁ (qmu, n + 1) j = 0 :=
                  hpad₁ (qmu, n + 1) (List.mem_cons_of_mem _ List.mem_cons_self) j hj
                show (if ((qmu : ℂ), n + 1) = ((pmu : ℂ), m + 1) then (if j = m
                      then 0 else b₁ (pmu, m) j) else b₁ ((qmu : ℂ), n + 1) j)
                    + (if ((qmu : ℂ), n + 1) = ((qmu : ℂ), n + 1) then (if j = n
                      then 0 else b₂ (qmu, n) j) else b₂ ((qmu : ℂ), n + 1) j) = 0
                simp [hpne.symm, h1, hjn, h2]
              · -- the tail: both lifts inherit the padded amplitudes
                have h1 : b₁ r j = 0 :=
                  hpad₁ r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr'')) j hj
                have h2 : b₂ r j = 0 :=
                  hpad₂ r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr'')) j hj
                show (if r = ((pmu : ℂ), m + 1) then (if j = m then 0
                      else b₁ (pmu, m) j) else b₁ r j)
                    + (if r = ((qmu : ℂ), n + 1) then (if j = n then 0
                      else b₂ (qmu, n) j) else b₂ r j) = 0
                have hpnr : r ≠ ((pmu : ℂ), m + 1) := fun h =>
                  hhead r (List.mem_cons_of_mem _ hr'')
                    (congrArg Prod.fst h).symm
                have hqnr : r ≠ ((qmu : ℂ), n + 1) := fun h =>
                  hqhead r hr'' (congrArg Prod.fst h).symm
                simp [hpnr, hqnr, h1, h2]
          · -- the sum: Bezout splits, the lifts align, addition assembles
            have hcol : (pmu - qmu)⁻¹ * TollLadder.ddmu qmu u k
                + -((pmu - qmu)⁻¹) * TollLadder.ddmu pmu u k
                = (pmu - qmu)⁻¹ * ((pmu - qmu) * u k) := by
              have hb : TollLadder.ddmu qmu u k - TollLadder.ddmu pmu u k
                  = (pmu - qmu) * u k :=
                ddmu_bezout (pmu, m + 1) (qmu, n + 1) u k
              rw [← hb]
              ring
            have hu' : u k = (pmu - qmu)⁻¹ * TollLadder.ddmu qmu u k
                + -((pmu - qmu)⁻¹) * TollLadder.ddmu pmu u k := by
              rw [hcol, ← mul_assoc, inv_mul_cancel₀ hd0, one_mul]
            calc u k = (pmu - qmu)⁻¹ * TollLadder.ddmu qmu u k
                  + -((pmu - qmu)⁻¹) * TollLadder.ddmu pmu u k := hu'
              _ = MultiToll.bsum b₂ ((qmu, n) :: (pmu, m + 1) :: rest) k
                  + MultiToll.bsum b₁ ((pmu, m) :: (qmu, n + 1) :: rest) k := by
                  rw [hsum₂ k, hsum₁ k]
              _ = MultiToll.bsum b₁ ((pmu, m) :: (qmu, n + 1) :: rest) k
                  + MultiToll.bsum b₂ ((qmu, n) :: (pmu, m + 1) :: rest) k :=
                  add_comm _ _
              _ = MultiToll.bsum (fun r j => if r = ((pmu : ℂ), m + 1) then (if j = m
                    then 0 else b₁ (pmu, m) j) else b₁ r j)
                    ((pmu, m + 1) :: (qmu, n + 1) :: rest) k
                  + MultiToll.bsum (fun r j => if r = ((qmu : ℂ), n + 1) then (if j = n
                    then 0 else b₂ (qmu, n) j) else b₂ r j)
                    ((pmu, m + 1) :: (qmu, n + 1) :: rest) k := by
                  rw [← hE1 k, ← hE2 k]
              _ = MultiToll.bsum (fun r j =>
                    (if r = ((pmu : ℂ), m + 1) then (if j = m then 0
                      else b₁ (pmu, m) j) else b₁ r j)
                    + (if r = ((qmu : ℂ), n + 1) then (if j = n then 0
                      else b₂ (qmu, n) j) else b₂ r j))
                    ((pmu, m + 1) :: (qmu, n + 1) :: rest) k :=
                  (bsum_add _ _ _ k).symm

/-- THE DERIVED BLOCK HYPOTHESIS (the seam cut): R300's `hblk` is a theorem.
Under the multi-root annihilation book with pairwise-distinct toll roots, the
mixed voice splits — R294's closed form carries the clean half, the kernel
classification carries the toll half — so the explicit `bsum` block form exists
unconditionally. The two hypotheses R300 did not need and this derivation does
(distinct roots, nilpotent scope) are named here, exactly where they are
load-bearing. -/
theorem r301_derived_hblk (c : ℕ → ℂ) (d : ℕ) (L : List (ℂ × ℕ)) (f : ℕ → ℂ)
    (v : Fin d → ℂ)
    (hroots : ∀ i : Fin d, v i ^ d + ∑ j ∈ Finset.range d, c j * v i ^ j = 0)
    (hdist : ∀ i j : Fin d, i ≠ j → v i ≠ v j)
    (hν : ∀ (i : Fin d) (p : ℂ × ℕ), p ∈ L → p.1 ≠ v i)
    (hf : MultiAnnM c d L f)
    (hpr : L.Pairwise (fun p q => p.1 ≠ q.1))
    (hnil : ∀ p ∈ L, p.1 ≠ 0 ∨ p.2 ≤ 1) :
    ∃ (a : Fin d → ℂ) (b : ℂ × ℕ → ℕ → ℂ),
      ∀ k, f k = (∑ i : Fin d, a i * v i ^ k) + MultiToll.bsum b L k := by
  obtain ⟨g, u, hg, hu, hsplit⟩ := r300_mixed_split c d L f v hroots hdist hν hf
  obtain ⟨a, ha⟩ := r294_closed_form c v hroots hdist g hg
  obtain ⟨b, -, hbu⟩ := r301_kernel_blocks (tot L + L.length) L u rfl hpr hnil hu
  refine ⟨a, b, fun k => ?_⟩
  rw [hsplit k, ha k, hbu k]

/-- R300's mixed contraction with the seam cut: `hblk` is no longer a
hypothesis — it is derived from the annihilation book, the distinct-root law,
and the nilpotent scope. Everything below the seam is R300's green statement,
untouched. -/
theorem r301_mixed_contraction (c : ℕ → ℂ) (d : ℕ) (L : List (ℂ × ℕ))
    (f : ℕ → ℂ) (v : Fin d → ℂ)
    (hroots : ∀ i : Fin d, v i ^ d + ∑ j ∈ Finset.range d, c j * v i ^ j = 0)
    (hdist : ∀ i j : Fin d, i ≠ j → v i ≠ v j)
    (hν : ∀ (i : Fin d) (p : ℂ × ℕ), p ∈ L → p.1 ≠ v i)
    (hf : MultiAnnM c d L f)
    (hpr : L.Pairwise (fun p q => p.1 ≠ q.1))
    (hnil : ∀ p ∈ L, p.1 ≠ 0 ∨ p.2 ≤ 1)
    (ρ : ℝ) (hρ : 0 < ρ)
    (hmu : ∀ p ∈ L, ‖p.1‖ ≤ ρ)
    (hρv : ∀ i : Fin d, ‖v i‖ ≤ ρ)
    (M : ℕ) (hM : ∀ p ∈ L, p.2 ≤ M) :
    ∃ C : ℝ, ∀ k, ‖f k‖
      ≤ C * ((k : ℝ) + 1) ^ (M - 1) * ρ ^ k :=
  r300_mixed_contraction c d L f v hroots hdist
    (r301_derived_hblk c d L f v hroots hdist hν hf hpr hnil) ρ hρ hmu hρv M hM

/-- R300's fused uniformity-in-L capstone with the seam cut: the block
decomposition at every scale is now a theorem of the book, not a per-family
hypothesis. Everything below the seam is R300's green statement, untouched. -/
theorem r301_uniform_in_L {ι : Type*} (d : ι → ℕ) (M : ι → ℕ) (c : ι → ℕ → ℂ)
    (L : ι → List (ℂ × ℕ)) (v : ∀ i, Fin (d i) → ℂ) (f : ι → ℕ → ℂ)
    (ρ : ℝ) (hρ : 0 < ρ)
    (hroots : ∀ i (j : Fin (d i)),
      v i j ^ (d i) + ∑ r ∈ Finset.range (d i), c i r * v i j ^ r = 0)
    (hdist : ∀ i (j j' : Fin (d i)), j ≠ j' → v i j ≠ v i j')
    (hν : ∀ i (j : Fin (d i)) (p : ℂ × ℕ), p ∈ L i → p.1 ≠ v i j)
    (hf : ∀ i, MultiAnnM (c i) (d i) (L i) (f i))
    (hpr : ∀ i, (L i).Pairwise (fun p q => p.1 ≠ q.1))
    (hnil : ∀ i, ∀ p ∈ L i, p.1 ≠ 0 ∨ p.2 ≤ 1)
    (hmu : ∀ i, ∀ p ∈ L i, ‖p.1‖ ≤ ρ)
    (hρv : ∀ i (j : Fin (d i)), ‖v i j‖ ≤ ρ)
    (hM : ∀ i, ∀ p ∈ L i, p.2 ≤ M i) :
    ∃ C : ι → ℝ, ∀ i k, ‖f i k‖
      ≤ C i * ((k : ℝ) + 1) ^ (M i - 1) * ρ ^ k :=
  r300_uniform_in_L d M c L v f ρ hρ hroots hdist
    (fun i => r301_derived_hblk (c i) (d i) (L i) (f i) (v i) (hroots i) (hdist i)
      (hν i) (hf i) (hpr i) (hnil i))
    hmu hρv hM

/-! ## Section D — the witness and the teeth (all symbolic, no decide) -/

/-- THE WITNESS LIST: the depth-2 root 2 beside the depth-3 root 8 — two
distinct toll roots over the complexes, the smallest honest multi-root window. -/
def L301w : List (ℂ × ℕ) := [(2, 2), (8, 3)]

/-- THE WITNESS AMPLITUDES: (1, 4) at the root 2, (2, 3, 5) at the root 8 —
keyed computably by the multiplicity and the index; the witness list's two
entries are the only keys the teeth ever touch. -/
def b301 : ℂ × ℕ → ℕ → ℂ :=
  fun r j => match r.2, j with
    | 2, 0 => 1
    | 2, 1 => 4
    | 3, 0 => 2
    | 3, 1 => 3
    | 3, 2 => 5
    | _, _ => 0

/-- The depth-2 block at the root 2: the span (1, 4). -/
def block2 : ℕ → ℂ :=
  fun k => (2 : ℂ) ^ k * ∑ j ∈ Finset.range 2, b301 (2, 2) j * TollLadder.bino j k

/-- The depth-3 block at the root 8: the span (2, 3, 5). -/
def block8 : ℕ → ℂ :=
  fun k => (8 : ℂ) ^ k * ∑ j ∈ Finset.range 3, b301 (8, 3) j * TollLadder.bino j k

/-- THE BOTH-BLOCKS WITNESS: the sum of the two toll blocks — no clean voice. -/
def w301 : ℕ → ℂ := fun k => block2 k + block8 k

/-- THE FORM TOOTH: the witness is its own block sum — the classification's
conclusion, executed on data. -/
theorem r301_witness_bsum (k : ℕ) :
    w301 k = MultiToll.bsum b301 L301w k := by
  show block2 k + block8 k
      = (2 : ℂ) ^ k * ∑ j ∈ Finset.range 2, b301 ((2 : ℂ), 2) j * TollLadder.bino j k
      + ((8 : ℂ) ^ k * ∑ j ∈ Finset.range 3, b301 ((8 : ℂ), 3) j * TollLadder.bino j k
      + 0)
  rw [add_zero]; rfl

/-- THE WINDOW TOOTH: the list window kills the both-blocks witness — the
classification's hypothesis, executed on data (R300's block annihilation, one
order law, one addition law). -/
theorem r301_witness_window (k : ℕ) :
    MultiToll.dwin L301w w301 k = 0 := by
  have hz2 : ∀ j, TollLadder.ddmum (2 : ℂ) 2 block2 j = 0 :=
    r300_block_ann (2 : ℂ) 2 (fun j => b301 (2, 2) j)
  have hz8 : TollLadder.ddmum (8 : ℂ) 3 block8 = fun _ => (0 : ℂ) :=
    funext (r300_block_ann (8 : ℂ) 3 (fun j => b301 (8, 3) j))
  have hsplit : TollLadder.ddmum (2 : ℂ) 2 w301
      = TollLadder.ddmum (2 : ℂ) 2 block8 := by
    funext j
    have h := MixedToll.ddmum_add (2 : ℂ) 2 block2 block8 j
    show TollLadder.ddmum (2 : ℂ) 2 (fun k => block2 k + block8 k) j
        = TollLadder.ddmum (2 : ℂ) 2 block8 j
    rw [h, hz2 j]
    ring
  show TollLadder.ddmum (8 : ℂ) 3 (TollLadder.ddmum (2 : ℂ) 2 w301) k = 0
  rw [hsplit, MultiToll.ddmum_comm (8 : ℂ) 2 3 2 block8, hz8, ddmum_zero_fn]

/-- THE NILPOTENT TOOTH (window): the delta-block at the zero root, depth one —
the smallest voice the nilpotent scope's delta-leaf prices. -/
def del301 : ℕ → ℂ := fun k => if k = 0 then (5 : ℂ) else 0

theorem r301_nilpotent_window (k : ℕ) :
    MultiToll.dwin [(0, 1)] del301 k = 0 := by
  show (if k + 1 = 0 then (5 : ℂ) else 0)
      - (0 : ℂ) * (if k = 0 then (5 : ℂ) else 0) = 0
  simp

/-- THE NILPOTENT TOOTH (form): the delta-block is its own block sum — the
kernel classification executed at the smallest nilpotent scale. -/
theorem r301_nilpotent_bsum (k : ℕ) :
    del301 k = MultiToll.bsum (fun _ j => if j = 0 then (5 : ℂ) else 0) [(0, 1)] k := by
  show (if k = 0 then (5 : ℂ) else 0)
      = (0 : ℂ) ^ k * ∑ j ∈ Finset.range 1, (if j = 0 then (5 : ℂ) else 0)
        * TollLadder.bino j k + 0
  rw [Finset.range_one, Finset.sum_singleton, TollLadder.bino_zero]
  cases k with
  | zero =>
      show (5 : ℂ) = (0 : ℂ) ^ 0 * ((5 : ℂ) * 1) + 0
      rw [pow_zero]
      ring
  | succ k' =>
      show (if k' + 1 = 0 then (5 : ℂ) else 0)
          = (0 : ℂ) ^ (k' + 1) * ((5 : ℂ) * 1) + 0
      simp

/-- THE STRIP TOOTH: a zero-multiplicity entry is a no-op — the window of
`[(8, 0), (2, 1)]` is the window of the root 2 alone, and the depth-1 block
`5 * 2 ^ k` rides through untouched. -/
theorem r301_strip_window (k : ℕ) :
    MultiToll.dwin [(8, 0), (2, 1)] (fun k => (5 : ℂ) * (2 : ℂ) ^ k) k = 0 := by
  show (5 : ℂ) * (2 : ℂ) ^ (k + 1) - (2 : ℂ) * ((5 : ℂ) * (2 : ℂ) ^ k) = 0
  rw [pow_succ]
  ring


#print axioms ddmu_smul
#print axioms ddmum_smul
#print axioms dwin_smul
#print axioms ddmu_bezout
#print axioms ddmu_zero_fn
#print axioms ddmum_zero_fn
#print axioms dwin_peel_head
#print axioms dwin_skip
#print axioms dwin_swap
#print axioms tot_nil
#print axioms tot_cons
#print axioms bsum_agree_range
#print axioms bsum_add
#print axioms bsum_strip_head
#print axioms bsum_insert_zero
#print axioms bsum_lift_shift
#print axioms r301_kernel_blocks
#print axioms r301_derived_hblk
#print axioms r301_mixed_contraction
#print axioms r301_uniform_in_L
#print axioms r301_witness_bsum
#print axioms r301_witness_window
#print axioms r301_nilpotent_window
#print axioms r301_nilpotent_bsum
#print axioms r301_strip_window

end BlockBridge
