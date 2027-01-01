-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterProjection
public import Landau.SoftRateFinite
public import Landau.CostLimit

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

theorem cost_from_pairs {γ C : ℝ} (hg : γ ≤ 0) (hu : ContDiff ℝ ∞ u)
    (h : ∀ ε : ℝ, 0 < ε →
      2 / (Count n * (Count n-1)) *
        (∑ i, ∑ j, ∫ x, softCoeff γ ε i j x * ‖rotation u i j x‖^2 ∂πN n) ≤ C) :
    cost γ (rotation u) ≤ ENNReal.ofReal C := by
  have hmem : ∀ i j, MemLp (rotation u i j) 2 (πN n) :=
    fun i j => shell_bounded (rotation_cont hu i j) 2
  rw [cost_limit (g := rotation u) hg hmem]
  apply iSup_le
  intro l
  have he : 0 < ((l : ℝ) + 1)⁻¹ := by positivity
  rw [(Soft.smooth_rate_real hu γ he).2]
  exact ENNReal.ofReal_le_ofReal (h _ he)

end Cluster

end Landau
