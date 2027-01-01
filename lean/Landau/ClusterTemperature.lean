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

theorem bulk_range (r : Frame A m) (hc : Count n ≤ 2 * Count m)
    (hg : 16 * A.card ≤ n+2) {y : Data A} (h : observed y ≤ Count n/8) :
    used m y ≤ Count n ∧ Peel.variance m y ∈ Icc (1/2:ℝ) 2 := by
  have hn : 0 < Count n := by unfold Count; positivity
  have hm : 0 < 3 * Count m := by unfold Count; positivity
  have h₁ := used_upper r hg y
  have h₂ := (observed_nonneg y).trans (observed_le m y)
  exact ⟨by linarith, (le_div_iff₀ hm).mpr (by linarith [r.count,Nat.cast_nonneg (α:=ℝ) A.card]),
    (div_le_iff₀ hm).mpr (by linarith)⟩

end Cluster

end Landau
