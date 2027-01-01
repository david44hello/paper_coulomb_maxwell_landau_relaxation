-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SmoothApprox
public import Landau.NormalDensity

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace TraceL2
variable {n : ℕ}

theorem shell_cover (z : Parameters) :
    ∃ k : ℕ, ∀ x ∈ shell n, affineTest z x ∈ Metric.ball (0 : Gas n) ((k:ℝ)+1) := by
  have ha : Continuous (affineTest (n := n) z) := by
    unfold affineTest affine
    apply continuous_pi
    intro i
    have hi : Continuous (fun x : Gas n => x i) := continuous_apply i
    have hs : Continuous (fun _ : Gas n => √z.2) := continuous_const
    have hu : Continuous (fun _ : Gas n => z.1) := continuous_const
    exact hu.add (hs.smul hi)
  obtain ⟨B, hB⟩ := ((shell_compact n).image ha.norm).bddAbove
  obtain ⟨k, hk⟩ := exists_nat_gt B
  refine ⟨k, ?_⟩
  intro x hx
  rw [Metric.mem_ball, dist_zero_right]
  have h : ‖affineTest z x‖ ≤ B := hB ⟨x, hx, rfl⟩
  linarith only [h, hk]

end TraceL2

end Landau
