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

theorem cluster_size (ha : 0 < α) (ha' : α ≤ 1) (hk : kStar α < k) :
    5 < k ∧ ∀ R : ℝ, 100 ≤ R →
      1 ≤ R^(2*k-2) ∧ R^(2*k) = R^(2*k-2)*R^2 := by
  have hfour : (4 : ℝ) ≤ 4 / α := by
    apply (le_div_iff₀ ha).2
    linarith
  unfold kStar at hk
  have hk5 : 5 < k := by linarith
  refine ⟨hk5, ?_⟩
  intro R hR
  have hr : 1 ≤ R := by linarith
  have hr0 : 0 < R := by linarith
  constructor
  · exact Real.one_le_rpow hr (by linarith)
  · rw [← Real.rpow_two R, ← Real.rpow_add hr0, sub_add_cancel]

end Cluster

end Landau
