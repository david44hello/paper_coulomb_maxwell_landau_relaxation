-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SevenCombine

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau


theorem seven_base (sob : SevenSobolev) : SevenBase := by
  intro g hg D hD hq
  have := gas_probability 5
  have he := eta_data hg.2.2 (smooth_finite hg)
  have hp : Continuous (fun x => g x ^ ((17:ℝ)/(17-2))) :=
    hg.1.continuous.rpow_const (fun _ => Or.inr (by norm_num))
  have hi : Integrable (fun x => g x ^ ((17:ℝ)/(17-2))) (πN 5) :=
    (shell_bounded hp 1).integrable le_rfl
  have hs := sob g hg (3*D) (by positivity) hq
  have hst := sphere_stam hg.2.2 hg.2.1 he.1 (d := 17) (J := 4*21/(17*15)*(3*D))
    (by norm_num) (by positivity) hi (by rw [show (17:ℝ)-2 = 15 by norm_num]; exact hs)
  rw [he.2.2] at hst
  refine hst.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact Real.log_le_log (by positivity) (by linarith)

end Landau
