-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterDefs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Cluster

variable {n m : ℕ} {R δ a α k ε Z : ℝ} {A : Finset (Idx n)} {u : Field n}

theorem drift_perm (γ ε : ℝ) (φ : ℝ → ℝ) (e : Equiv.Perm (Idx n)) (x : Gas n) :
    drift γ ε φ (x ∘ e) = drift γ ε φ x := by
  unfold drift
  refine congrArg (fun s : ℝ => s / (2 * Count n * (Count n - 1))) ?_
  calc
    _ = ∑ i : Idx n, ∑ j : Idx n, pairQ γ ε φ (x (e i)) (x j) := by
      apply Finset.sum_congr rfl
      intro i _
      exact Equiv.sum_comp e (fun j => pairQ γ ε φ (x (e i)) (x j))
    _ = _ := Equiv.sum_comp e (fun i => ∑ j : Idx n, pairQ γ ε φ (x i) (x j))

theorem power_perm (k : ℝ) (e : Equiv.Perm (Idx n)) (x : Gas n) :
    meanPower k (x ∘ e) = meanPower k x := by
  unfold meanPower
  exact congrArg (fun s : ℝ => s / Count n)
    (Equiv.sum_comp e (fun i => ‖x i‖ ^ (2 * k)))

end Cluster

end Landau
