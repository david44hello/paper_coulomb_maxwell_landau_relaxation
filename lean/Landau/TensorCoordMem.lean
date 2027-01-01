-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BlockDiss

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Tensor

variable {n : ℕ} {f : V → ℝ} {g : V → V} {R : ℝ} {φ : Field n}

theorem mem_coord {G : Gas n → V}
    (hG : MemLp G 2 ((flatVol n).restrict (Metric.ball (0:Gas n) R))) (j : Fin 3) :
    MemLp (fun x => G x j) 2 ((flatVol n).restrict (Metric.ball (0:Gas n) R)) := by
  apply hG.mono
  · have hc : Continuous (fun v : V => v j) := by fun_prop
    exact hc.comp_aestronglyMeasurable hG.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x => PiLp.norm_apply_le (G x) j

end Tensor

end Landau
