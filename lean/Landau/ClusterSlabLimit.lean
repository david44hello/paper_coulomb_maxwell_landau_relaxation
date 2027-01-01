-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterProjection

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Cluster

variable {n m : ℕ} {R δ a α k ε Z : ℝ} {A : Finset (Idx n)} {u : Field n}
open Peel
variable {f : V → ℝ} {r : Frame A m} {ν : Measure (Data A)}

theorem limited_singular (ha : 0 < α) (ha' : α ≤ 1) (he : 0 < ε) (v w : V) :
    singular α ε v w ∈ Icc (0:ℝ) (ε^(-α/2)) := by
  unfold singular
  constructor
  · exact Real.rpow_nonneg (add_nonneg (sq_nonneg _) he.le) _
  · exact Real.rpow_le_rpow_of_nonpos he
      (le_add_of_nonneg_left (sq_nonneg _)) (by linarith)

theorem singular_far (ha : 0 < α) (ha' : α ≤ 1) (he : 0 < ε)
    {v w : V} (h : 1 ≤ ‖v-w‖) : singular α ε v w ≤ 1 := by
  unfold singular
  have hb : 1 ≤ ‖v-w‖^2 + ε := by
    nlinarith [sq_nonneg (‖v-w‖ - 1)]
  calc
    (‖v-w‖^2 + ε)^(-α/2) ≤ (1:ℝ)^(-α/2) :=
      Real.rpow_le_rpow_of_nonpos zero_lt_one hb (by linarith)
    _ = 1 := Real.one_rpow _

end Cluster

end Landau
