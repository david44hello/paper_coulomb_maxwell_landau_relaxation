-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.OrthogonalAction

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

/-- The second moment in direction `e`, with the inner product in either order. -/
private lemma sum_inner_eq_component {n : ℕ} (z : Gas n) (e : V) :
    (∑ i, inner ℝ (z i) e ^ 2) = component e z := by
  unfold component
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [real_inner_comm e (z i)]

/-- A norm preserving action on labels preserves every directional second moment. -/
private lemma component_act {n : ℕ} (U : ParticleOp n) (h : labelOrthogonal U)
    (x : Gas n) (e : V) : component e (act U x) = component e x := by
  have hnorm : ‖U (spatialRow x e)‖ = ‖spatialRow x e‖ := h.1 (spatialRow x e)
  rw [spatial_component (act U x) e, spatial_component x e, act_spatial U x e, hnorm]

theorem act_covariance {n : ℕ} (U : ParticleOp n) (h : labelOrthogonal U)
    (x : Gas n) (e : V) :
    (∑ i, inner ℝ (act U x i) e ^ 2) / Count n =
      (∑ i, inner ℝ (x i) e ^ 2) / Count n := by
  rw [sum_inner_eq_component (act U x) e, sum_inner_eq_component x e,
    component_act U h x e]

end Landau
