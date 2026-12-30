import YangMills.DualBook.RunningCoupling
import YangMills.DualBook.TwoLoopCorrection

/-! # Bucket A Half of A/B Seam: `WilsonRegularity.running` (Perturbative 1-Loop & 2-Loop) -/

namespace YangMills.DualBook

/-! ### 1-Loop Running Coupling (R421) -/
abbrev wilson_running_beta_closed := @RunningCoupling.r421_beta_closed
abbrev wilson_running_beta_mono   := @RunningCoupling.r421_beta_mono
abbrev wilson_running_g_decr      := @RunningCoupling.r421_g_decr
abbrev wilson_running_g_uv        := @RunningCoupling.r421_g_uv
abbrev wilson_running_rate_bound  := @RunningCoupling.r421_rate_bound
abbrev wilson_running_uv_prefix   := @RunningCoupling.r421_uv_prefix
abbrev wilson_running_su2_window  := @RunningCoupling.r421_su2_window

/-! ### 2-Loop Correction (R422) -/
abbrev wilson_running_twoloop_step      := @TwoLoopCorrection.r422_step_signed
abbrev wilson_running_twoloop_uv_prefix := @TwoLoopCorrection.r422_uv_prefix
abbrev wilson_running_twoloop_su2       := @TwoLoopCorrection.r422_su2_window

end YangMills.DualBook
