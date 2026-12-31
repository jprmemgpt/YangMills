import YangMills.DualBook.SUOSContinuumWightman

/-!
# SUOSCertSO4 — Room 3: Constructor for `EuclideanSO4Certificate`

Upgrades rung-by-rung exact or asymptotic symmetry along `S.B n → Binf` into
an `EuclideanSO4Certificate` on `Binf`.
-/

open MeasureTheory Filter Topology YangMills RunningCoupling

namespace YangMills.DualBook

noncomputable section

/-- If an action preserves `B_n` along a sequence converging pointwise to `Binf`,
    it preserves `Binf` and yields an `EuclideanSO4Certificate`. -/
def mkSO4CertOfPointwiseLimit {N : ℕ}
    (Bseq : ℕ → PosCylSpace N → PosCylSpace N → ℝ)
    (Binf : PosCylSpace N → PosCylSpace N → ℝ)
    (htend : ∀ x y, Tendsto (fun n => Bseq n x y) atTop (𝓝 (Binf x y)))
    (act : PosCylSpace N → PosCylSpace N)
    (hinv_n : ∀ n x y, Bseq n (act x) (act y) = Bseq n x y) :
    EuclideanSO4Certificate Binf where
  act := act
  invariant x y := by
    have h1 := htend (act x) (act y)
    have h2 := htend x y
    have heq : (fun n => Bseq n (act x) (act y)) = (fun n => Bseq n x y) :=
      funext fun n => hinv_n n x y
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2

end

end YangMills.DualBook
