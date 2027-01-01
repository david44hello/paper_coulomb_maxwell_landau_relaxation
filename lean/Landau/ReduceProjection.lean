-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.EnergyContraction

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
variable {n : ℕ}

theorem projection_by_rows (hn : 2 ≤ n) {P : CovarianceLaw n}
    (hk : PreservesMatrices P) (hc : RowContraction P) : P.transfer := by
  apply projected_of_contraction P hn
  intro f T h
  refine contract_integrated hn hk hc h ?_
  have hs := (P.marginal f h.1).1
  rcases h.2.2 with rfl | ⟨rfl,hp⟩
  · exact hs
  · apply hs.sqrt
    intro x
    have := P.prob x
    exact (positive_integral (P.integrable x f h.1.continuous) hp).ne'

theorem index_component_bound {e : V} {b : Row n} (hb : ‖b‖ ≤ 1) {U : ParticleOp n}
    (hu : labelOrthogonal U) (z : Gas n) :
    inner ℝ (U b) (spatialRow z e) ^ 2 ≤ component e z := by
  have h := abs_real_inner_le_norm (U b) (spatialRow z e)
  rw [hu.1] at h
  have hh := h.trans (mul_le_of_le_one_left (norm_nonneg _) hb)
  rw [spatial_component]
  exact sq_le_sq.mpr (hh.trans (le_abs_self _))

end Landau
