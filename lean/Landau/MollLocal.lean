-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.MollNeg

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff Convolution
open ContinuousLinearMap
namespace Mollify
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Square integrability on all centered balls gives local integrability. -/
private lemma local_of_balls {F : Type} [NormedAddCommGroup F] {f : Gas n → F}
    (hf : ∀ R : ℝ, MemLp f 2 ((flatVol n).restrict (Metric.ball (0 : Gas n) R))) :
    LocallyIntegrable f (flatVol n) := by
  intro x
  have hx : x ∈ Metric.ball (0 : Gas n) (‖x‖ + 1) := by
    rw [mem_ball_zero_iff]
    exact lt_add_one _
  have hfin : flatVol n (Metric.ball (0 : Gas n) (‖x‖ + 1)) ≠ ⊤ :=
    measure_ball_lt_top.ne
  haveI : IsFiniteMeasure ((flatVol n).restrict (Metric.ball (0 : Gas n) (‖x‖ + 1))) :=
    isFiniteMeasure_restrict.mpr hfin
  have hint : Integrable f ((flatVol n).restrict (Metric.ball (0 : Gas n) (‖x‖ + 1))) :=
    (hf (‖x‖ + 1)).integrable one_le_two
  exact ⟨Metric.ball (0 : Gas n) (‖x‖ + 1), Metric.isOpen_ball.mem_nhds hx, hint⟩

theorem local_data {u : Field n} {G : Gas n → Gas n} (h : WeakGas u G) :
    LocallyIntegrable u (flatVol n) ∧ LocallyIntegrable (fun x => (u x, G x)) (flatVol n) := by
  exact ⟨local_of_balls h.1, local_of_balls (fun R => TraceL2.jet_mem h R)⟩

end Mollify

end Landau
