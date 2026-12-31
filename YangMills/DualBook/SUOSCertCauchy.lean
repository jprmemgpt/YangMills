import YangMills.DualBook.SUOSContinuumWightman

/-!
# SUOSCertCauchy — Room 2: Constructor for `PhysicalCauchyCertificate`

Builds a `PhysicalCauchyCertificate` from a geometric step bound
`|(S.B (k + 1)).B x y - (S.B k).B x y| ≤ A * r^k` with `0 ≤ r < 1`
(matching a block-spin Jacobian spectral radius contraction candidate `r < 1`).
-/

open MeasureTheory Filter Topology YangMills RunningCoupling

namespace YangMills.DualBook

noncomputable section

/-- Geometric telescoping tail: if consecutive rungs contract by `r ∈ [0, 1)`,
    all pairs `m ≤ n` stay within `(A / (1 - r)) * r^m`. -/
theorem geom_cauchy_tail (f : ℕ → ℝ) (A r : ℝ) (hA : 0 ≤ A) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hstep : ∀ k, |f (k + 1) - f k| ≤ A * r ^ k) :
    ∀ m n, m ≤ n → |f n - f m| ≤ (A / (1 - r)) * r ^ m := by
  intro m n hmn
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hind : ∀ d : ℕ, |f (m + d) - f m| ≤ A * r ^ m * ((1 - r ^ d) / (1 - r)) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have htri : |f (m + (d + 1)) - f m| ≤
          |f (m + d + 1) - f (m + d)| + |f (m + d) - f m| := by
        simpa [add_assoc] using abs_sub_le (f (m + d + 1)) (f (m + d)) (f m)
      have hs := hstep (m + d)
      calc
        |f (m + (d + 1)) - f m|
            ≤ A * r ^ (m + d) + A * r ^ m * ((1 - r ^ d) / (1 - r)) :=
              le_trans htri (add_le_add hs ih)
        _ = A * r ^ m * ((1 - r ^ (d + 1)) / (1 - r)) := by
              rw [pow_add, pow_succ]
              field_simp [h1r.ne']
              ring
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  refine le_trans (hind d) ?_
  have hnum : 1 - r ^ d ≤ 1 := by linarith [pow_nonneg hr0 d]
  have hfrac : (1 - r ^ d) / (1 - r) ≤ 1 / (1 - r) :=
    div_le_div_of_nonneg_right hnum h1r.le
  calc
    A * r ^ m * ((1 - r ^ d) / (1 - r))
        ≤ A * r ^ m * (1 / (1 - r)) :=
          mul_le_mul_of_nonneg_left hfrac (mul_nonneg hA (pow_nonneg hr0 m))
    _ = (A / (1 - r)) * r ^ m := by ring

/-- Build a `PhysicalCauchyCertificate` from a geometric contraction bound `r ∈ [0, 1)`. -/
def mkGeomCauchyCertificate {N : ℕ} [NeZero N]
    (a0 : ℝ) (ha0 : 0 < a0)
    (beta0 : ℝ) (hbeta0 : 0 < beta0)
    (νseq : ℕ → ProbabilityMeasure (IOSCfg N))
    (φ : ℕ → ℕ → ℕ)
    (hφ : ∀ n, StrictMono (φ n))
    (hconv : ∀ n, Tendsto (fun k => iv2_nuM_seq N (r421_beta beta0 (oneLoopB N) n) (φ n k))
      atTop (𝓝 (νseq n)))
    (A : PosCylSpace N → PosCylSpace N → ℝ) (hA : ∀ x y, 0 ≤ A x y)
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hstep : ∀ x y k,
      let S := mkPhysicalScalingSequence a0 ha0 beta0 hbeta0 νseq φ hφ hconv
      |(S.B (k + 1)).B x y - (S.B k).B x y| ≤ A x y * r ^ k) :
    PhysicalCauchyCertificate a0 ha0 beta0 hbeta0 νseq φ hφ hconv where
  eps x y m := (A x y / (1 - r)) * r ^ m
  heps_tendsto x y := by
    have hpow : Tendsto (fun m : ℕ => r ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
    simpa using hpow.const_mul (A x y / (1 - r))
  hdiff x y m n hmn :=
    geom_cauchy_tail
      (fun k => (mkPhysicalScalingSequence a0 ha0 beta0 hbeta0 νseq φ hφ hconv).B k |>.B x y)
      (A x y) r (hA x y) hr0 hr1 (hstep x y) m n hmn

end

end YangMills.DualBook
