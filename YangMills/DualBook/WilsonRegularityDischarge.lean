import YangMills.DualBook.NonabelianWilson

/-! # Bucket A Discharges: `WilsonRegularity.invariant` & `WilsonRegularity.continuous` -/

namespace YangMills.DualBook
open NonabelianWilson

abbrev wilson_trace_invariant := @NonabelianWilson.r325_trace_gauge
abbrev wilson_action_invariant := @NonabelianWilson.r325_action_gauge
abbrev wilson_boltzmann_invariant := @NonabelianWilson.r325_boltzmann_gauge

private abbrev LinkCfg (L N : ℕ) :=
  (Fin 4 → ZMod L) → Fin 4 → Matrix (Fin N) (Fin N) ℂ

private theorem cont_sum {α ι β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι) (f : ι → α → β)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    convert (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))) using 1
    ext x; simp [Finset.sum_insert ha]

private theorem cont_trace {N : ℕ} :
    Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M.trace) := by
  change Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => ∑ i : Fin N, M i i)
  exact cont_sum Finset.univ (fun i (M : Matrix (Fin N) (Fin N) ℂ) => M i i) (fun i _ =>
    (continuous_apply i).comp (continuous_apply i))

theorem wilson_plaq_continuous {L N : ℕ} (x : Fin 4 → ZMod L) (μ ν : Fin 4) :
    Continuous (fun p : LinkCfg L N × LinkCfg L N => plaq p.1 p.2 x μ ν) := by
  unfold plaq
  have h1 := (continuous_apply μ).comp ((continuous_apply x).comp (continuous_fst : Continuous (Prod.fst : LinkCfg L N × LinkCfg L N → _)))
  have h2 := (continuous_apply ν).comp ((continuous_apply (shift x μ)).comp (continuous_fst : Continuous (Prod.fst : LinkCfg L N × LinkCfg L N → _)))
  have h3 := (continuous_apply μ).comp ((continuous_apply (shift x ν)).comp (continuous_snd : Continuous (Prod.snd : LinkCfg L N × LinkCfg L N → _)))
  have h4 := (continuous_apply ν).comp ((continuous_apply x).comp (continuous_snd : Continuous (Prod.snd : LinkCfg L N × LinkCfg L N → _)))
  exact ((h1.mul h2).mul h3).mul h4

theorem wilson_plaq_trace_re_continuous {L N : ℕ} (x : Fin 4 → ZMod L) (μ ν : Fin 4) :
    Continuous (fun p : LinkCfg L N × LinkCfg L N => (plaq p.1 p.2 x μ ν).trace.re) :=
  Complex.continuous_re.comp (cont_trace.comp (wilson_plaq_continuous x μ ν))

theorem wilson_action_continuous {L : ℕ} [NeZero L] {N : ℕ} (β : ℝ) :
    Continuous (fun p : LinkCfg L N × LinkCfg L N => action p.1 p.2 β) := by
  unfold action
  refine continuous_const.mul (cont_sum Finset.univ _ (fun x _ => ?_))
  refine cont_sum planes _ (fun q _ => ?_)
  exact continuous_const.sub (wilson_plaq_trace_re_continuous x q.1 q.2)

theorem wilson_boltzmann_continuous {L : ℕ} [NeZero L] {N : ℕ} (β : ℝ) :
    Continuous (fun p : LinkCfg L N × LinkCfg L N => Real.exp (-(action p.1 p.2 β))) :=
  Real.continuous_exp.comp (wilson_action_continuous β).neg

end YangMills.DualBook
