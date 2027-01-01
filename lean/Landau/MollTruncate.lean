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

theorem trunc_mem {u : Field n} {G : Gas n → Gas n} (h : WeakGas u G) (R : ℝ) :
    Integrable (truncJet R u G) (flatVol n) ∧
    Integrable (sizeSq (truncJet R u G)) (flatVol n) := by
  have hj := TraceL2.jet_mem h (R+1)
  have hfin : flatVol n (Metric.ball (0 : Gas n) (R+1)) < ⊤ := measure_ball_lt_top
  haveI : IsFiniteMeasure ((flatVol n).restrict (Metric.ball (0 : Gas n) (R+1))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  have hball : MeasurableSet (Metric.ball (0 : Gas n) (R+1)) :=
    Metric.isOpen_ball.measurableSet
  have hi : Integrable (fun x => (u x, G x))
      ((flatVol n).restrict (Metric.ball (0 : Gas n) (R+1))) :=
    MemLp.integrable one_le_two hj
  have hq : Integrable (fun x => ‖(u x, G x)‖ ^ 2)
      ((flatVol n).restrict (Metric.ball (0 : Gas n) (R+1))) :=
    hj.norm.integrable_sq
  have hs : sizeSq (truncJet R u G) =
      (Metric.ball (0 : Gas n) (R+1)).indicator (fun x => ‖(u x, G x)‖ ^ 2) := by
    funext x
    by_cases hx : x ∈ Metric.ball (0 : Gas n) (R+1)
    · simp only [sizeSq, truncJet, Set.indicator_of_mem hx]
    · simp [sizeSq, truncJet, Set.indicator_of_notMem hx]
  refine ⟨?_, ?_⟩
  · unfold truncJet
    exact (integrable_indicator_iff hball).2 hi
  · rw [hs]
    exact (integrable_indicator_iff hball).2 hq

end Mollify

end Landau
