-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SmoothKernel

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff Convolution
open ContinuousLinearMap
namespace Mollify
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem local_bound {u v : Field n} {G : Gas n → Gas n} {R : ℝ} (k : ℕ)
    (he : ∀ x ∈ Metric.ball (0 : Gas n) R,
      avg k (truncJet R u G) x = (v x, grad v x)) :
    (∫⁻ x in Metric.ball (0 : Gas n) R,
        ‖((v x, grad v x) - (u x, G x) : ℝ × Gas n)‖ₑ ^ 2 ∂flatVol n) ≤
    ∫⁻ x, ‖avg k (truncJet R u G) x - truncJet R u G x‖ₑ ^ 2 ∂flatVol n := by
  calc
    _ = ∫⁻ x in Metric.ball (0 : Gas n) R,
        ‖avg k (truncJet R u G) x - truncJet R u G x‖ₑ ^ 2 ∂flatVol n := by
      apply lintegral_congr_ae
      have hs : MeasurableSet (Metric.ball (0 : Gas n) R) :=
        Metric.isOpen_ball.measurableSet
      filter_upwards [ae_restrict_mem (μ := flatVol n) hs] with x hx
      have hx' : x ∈ Metric.ball (0 : Gas n) (R + 1) :=
        Metric.mem_ball.mpr
          (lt_trans (Metric.mem_ball.mp hx) (lt_add_of_pos_right R zero_lt_one))
      have ht : truncJet R u G x = (u x, G x) := by
        unfold truncJet
        rw [Set.indicator_of_mem hx']
      rw [he x hx, ht]
    _ ≤ ∫⁻ x in Set.univ,
        ‖avg k (truncJet R u G) x - truncJet R u G x‖ₑ ^ 2 ∂flatVol n :=
      lintegral_mono_set (Set.subset_univ _)
    _ = _ := by rw [Measure.restrict_univ]

end Mollify

end Landau
