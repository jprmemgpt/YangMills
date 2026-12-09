/-
R311 — THE OUTER WIRE (the 276th-ask window)

THE SEAM (Gemini's green handoff, the first door named): "closing the outer
R301 → R310 wire (feeding r301_uniform_in_L's ι-uniform conclusion directly
into GeneralVolume so the full multi-scale annihilator stack drives
infinite-volume convergence in one theorem)."

ONE THEOREM. The whole constructive stack in a single breath: every scale of
a multi-root annihilated family (the R294–R301 block-decomposition stack —
clean CRT voices plus toll blocks, pairwise-distinct toll roots, the
nilpotent scope) carries the spectral-dominance bound
    |f i k| ≤ C i · (k+1)^(M i − 1) · ρ^k
with ONE shared 0 < ρ < 1; the R310 general engine then drives the fused
book's finite-volume truncations to the infinite-volume sum.

THE LIFT: r301_uniform_in_L is instantiated at ι = Fin n — exactly the
engine's window i < n. The per-scale constants it hands over (existential on
the R301 side) become the engine's explicit letter constants, lifted by a
dite at the window edge (C ⟨i, h⟩ inside, 0 outside — invisible to the
engine, which only reads i < n); the exponent lift is ℕ-honest (me i =
M i − 1, truncated subtraction, a scale with M i = 0 reads exponent 0 and
the bound still holds); mstar is the true sup of the family's exponents.

THE CONVERGENCE OBJECT is the engine's own: the fused book
r310_g n f k = ∑_{i<n} |f i k| against its depth-j truncation r310_book —
the multi-scale annihilator stack's own infinite volume.

HONEST BORDERS (named, never hidden):
1. The hypothesis list is R301's own (hroots hdist hν hf hpr hnil hmu hρv
   hM), restricted to the engine window i < n — nothing else enters; the
   nilpotent scope and the pairwise-distinct-root law are load-bearing
   exactly as R301 priced them.
2. 0 < ρ < 1 explicit and load-bearing (R302's P9: ρ = 1 diverges).
3. The per-scale constants C i are R301's existentials, obtained once and
   lifted; the engine's D = ∑_{i<n} |C i| is explicit from them — no new
   existential anywhere inside the engine pass (the conclusion's ∃ J is
   the interchange form; the address form r310_explicit carries the closed
   cut for these same lifted constants).
4. mstar is the true sup of the family's exponents over Fin n.
5. R285 torus configuration-count identification HELD (r310_tsum_eq is the
   identity it will one day ride; this wire does not touch it).
6. Zero decide, zero sorry, standard axioms only (notary below).
-/
import YangMills.DualBook.BlockBridge
import YangMills.DualBook.GeneralVolume

namespace OuterWire

open MultiToll BlockBridge GeneralVolume

/-- THE OUTER WIRE, CLOSED: the full multi-scale annihilator stack (R294–R301)
drives infinite-volume convergence in one theorem. Every scale i < n of the
family is multi-root mixed with pairwise-distinct toll roots in the nilpotent
scope, all spectral parts bounded by one shared ρ < 1; the fused book's
depth-j truncations then converge to the infinite-volume sum. This is the
R301 uniform capstone feeding the R310 general engine — Phase 1 through
Phase 3 in one statement. -/
theorem r311_wire (n : ℕ) (d : ℕ → ℕ) (M : ℕ → ℕ) (c : ℕ → ℕ → ℂ)
    (L : ℕ → List (ℂ × ℕ)) (v : ∀ i, Fin (d i) → ℂ) (f : ℕ → ℕ → ℂ)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρlt : ρ < 1)
    (hroots : ∀ i, i < n → ∀ j : Fin (d i),
      v i j ^ (d i) + ∑ r ∈ Finset.range (d i), c i r * v i j ^ r = 0)
    (hdist : ∀ i, i < n → ∀ j j' : Fin (d i), j ≠ j' → v i j ≠ v i j')
    (hν : ∀ i, i < n → ∀ j : Fin (d i), ∀ p ∈ L i, p.1 ≠ v i j)
    (hf : ∀ i, i < n → MultiAnnM (c i) (d i) (L i) (f i))
    (hpr : ∀ i, i < n → (L i).Pairwise (fun p q => p.1 ≠ q.1))
    (hnil : ∀ i, i < n → ∀ p ∈ L i, p.1 ≠ 0 ∨ p.2 ≤ 1)
    (hmu : ∀ i, i < n → ∀ p ∈ L i, ‖p.1‖ ≤ ρ)
    (hρv : ∀ i, i < n → ∀ j : Fin (d i), ‖v i j‖ ≤ ρ)
    (hM : ∀ i, i < n → ∀ p ∈ L i, p.2 ≤ M i)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
      |∑' k, r310_g n f k - ∑' k, r310_book n f j k| < ε := by
  -- The stack speaks: every scale of the family carries the uniform
  -- spectral-dominance bound, one shared ρ, constants obtained once.
  obtain ⟨C, hC⟩ :=
    r301_uniform_in_L (fun i : Fin n => d i.val) (fun i : Fin n => M i.val)
      (fun i : Fin n => c i.val) (fun i : Fin n => L i.val)
      (fun i : Fin n => v i.val) (fun i : Fin n => f i.val) ρ hρ0
      (fun i => hroots i.val i.isLt) (fun i => hdist i.val i.isLt)
      (fun i => hν i.val i.isLt) (fun i => hf i.val i.isLt)
      (fun i => hpr i.val i.isLt) (fun i => hnil i.val i.isLt)
      (fun i => hmu i.val i.isLt) (fun i => hρv i.val i.isLt)
      (fun i => hM i.val i.isLt)
  -- The window lift: Fin n is the engine's i < n; the dite carries the
  -- obtained constants across the window edge (zero outside, unread).
  have hb : ∀ i k, i < n → ‖f i k‖
      ≤ (fun i => if h : i < n then C ⟨i, h⟩ else 0) i
        * (((k : ℝ) + 1) ^ ((fun i => M i - 1) i)) * ρ ^ k := by
    intro i k hi
    show ‖f i k‖
      ≤ (if h : i < n then C ⟨i, h⟩ else 0)
        * (((k : ℝ) + 1) ^ (M i - 1)) * ρ ^ k
    simp only [hi, ↓reduceDIte]
    exact hC ⟨i, hi⟩ k
  -- The exponent cap is the family's true sup over Fin n.
  have hmax : ∀ i, i < n → (fun i => M i - 1) i
      ≤ Finset.univ.sup (fun i : Fin n => M i.val - 1) := by
    intro i hi
    exact Finset.le_sup (f := fun i : Fin n => M i.val - 1) (Finset.mem_univ ⟨i, hi⟩)
  -- The general engine closes the wire.
  exact r310_interchange n f (fun i => if h : i < n then C ⟨i, h⟩ else 0)
    (fun i => M i - 1) ρ hρ0 hρlt hb
    (Finset.univ.sup (fun i : Fin n => M i.val - 1)) hmax ε hε

#print axioms r311_wire

end OuterWire
