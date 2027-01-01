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

theorem aspect_choice {K D c : ℝ} (hK : 128 ≤ K) (hD : 0 < D) (hc : 0 < c) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1/4 ∧ K*a ≤ 1 ∧ D*a ≤ c/2 := by
  have hKpos : 0 < K := by linarith
  have h2D : 0 < 2 * D := by positivity
  let a : ℝ := min (1/4) (min (1/K) (c/(2*D)))
  have hmin : a ≤ min (1/K) (c/(2*D)) := min_le_right _ _
  have haK : a ≤ 1/K := hmin.trans (min_le_left _ _)
  have haD : a ≤ c/(2*D) := hmin.trans (min_le_right _ _)
  refine ⟨a, ?_, min_le_left _ _, ?_, ?_⟩
  · exact lt_min (by norm_num)
      (lt_min (div_pos one_pos hKpos) (div_pos hc h2D))
  · rw [mul_comm K a]
    exact (le_div_iff₀ hKpos).mp haK
  · have h : a * (2 * D) ≤ c := (le_div_iff₀ h2D).mp haD
    linarith only [h]

end Cluster

end Landau
