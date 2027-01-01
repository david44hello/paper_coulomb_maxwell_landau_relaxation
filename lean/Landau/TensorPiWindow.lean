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

theorem pi_window (n : ℕ) (R : ℝ) :
    (flatVol n).restrict (Metric.ball (0:Gas n) R) =
      Measure.pi (fun _ : Idx n => (volume : Measure V).restrict (Metric.ball (0:V) R)) := by
  have hball : Metric.ball (0 : Gas n) R =
      Set.pi Set.univ (fun _ : Idx n => Metric.ball (0 : V) R) := by
    ext x
    simp only [Set.mem_pi, Metric.mem_ball, dist_zero_right]
    constructor
    · intro hx i _
      exact lt_of_le_of_lt (norm_le_pi_norm x i) hx
    · intro hx
      obtain ⟨i, _, hi⟩ := Finset.exists_max_image
        (Finset.univ : Finset (Idx n)) (fun j => ‖x j‖)
        ⟨0, Finset.mem_univ _⟩
      refine lt_of_le_of_lt ?_ (hx i (Set.mem_univ i))
      exact (pi_norm_le_iff_of_nonneg (norm_nonneg (x i))).2
        (fun j => hi j (Finset.mem_univ j))
  rw [flatVol, hball, Measure.restrict_pi_pi]
  all_goals measurability

end Tensor

end Landau
