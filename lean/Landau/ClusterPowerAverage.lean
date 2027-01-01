-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterProjection
public import Landau.NormalDensity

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

theorem moment_average (hu : ContDiff ℝ ∞ u) (hk : 5 ≤ k) :
    shellTest u (meanPower k) =
      (∑ i, shellTest u (fun x => ‖x i‖^(2*k))) / Count n := by
  have hp : 0 ≤ 2 * k := by linarith
  have hi : ∀ i : Idx n,
      Integrable (fun x : Gas n => u x ^ 2 * ‖x i‖ ^ (2*k)) (πN n) := by
    intro i
    have hev : Continuous (fun x : Gas n => x i) := continuous_apply i
    have hpow : Continuous (fun x : Gas n => ‖x i‖ ^ (2*k)) :=
      hev.norm.rpow_const (fun _ => Or.inr hp)
    have hc : Continuous (fun x : Gas n => u x ^ 2 * ‖x i‖ ^ (2*k)) :=
      (hu.continuous.pow 2).mul hpow
    exact memLp_one_iff_integrable.mp (shell_bounded hc 1)
  unfold shellTest meanPower
  simp only [← mul_div_assoc, Finset.mul_sum]
  rw [integral_div, integral_finsetSum]
  intro i _
  exact hi i

end Cluster

end Landau
