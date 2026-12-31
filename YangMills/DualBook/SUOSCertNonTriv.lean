import YangMills.DualBook.SUOSContinuumWightman

/-!
# SUOSCertNonTriv — Room 4: Constructor for `NonTrivialityCertificate`

Upgrades a rung-uniform positive lower bound `0 < c ≤ B_n x₀ x₀` along a
sequence converging pointwise to `Binf` into a `NonTrivialityCertificate`.
-/

open MeasureTheory Filter Topology YangMills RunningCoupling

namespace YangMills.DualBook

noncomputable section

/-- A uniform positive lower bound `0 < c ≤ Bseq n x₀ x₀` survives the pointwise
    limit `Bseq n → Binf`, yielding a `NonTrivialityCertificate`. -/
def mkNonTrivCertOfLowerBound {N : ℕ}
    (Bseq : ℕ → PosCylSpace N → PosCylSpace N → ℝ)
    (Binf : PosCylSpace N → PosCylSpace N → ℝ)
    (htend : ∀ x y, Tendsto (fun n => Bseq n x y) atTop (𝓝 (Binf x y)))
    (x₀ : PosCylSpace N) (c : ℝ) (hc : 0 < c)
    (hlb : ∀ n, c ≤ Bseq n x₀ x₀) :
    NonTrivialityCertificate Binf where
  x₀ := x₀
  pos_norm := by
    have hle : c ≤ Binf x₀ x₀ :=
      ge_of_tendsto (htend x₀ x₀) (Eventually.of_forall hlb)
    exact lt_of_lt_of_le hc hle

end

end YangMills.DualBook
