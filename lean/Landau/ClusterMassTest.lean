-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterOnSlab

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

theorem slab_test (h : Regime R δ a) (i : ↥A)
    {C : ℝ} (hb : volume.real (Metric.ball (pole R) (3*δ)) ≤ C) :
    admissibleTest R δ a C i (fun y => onSlab R δ a (y i)) := by
  have hs := slab_meas R δ a
  have hsub : slab R δ a ⊆ Metric.ball (pole R) (3*δ) := by
    intro v hv
    rw [Metric.mem_ball, dist_eq_norm]
    have hv' : ‖v - pole R‖ ≤ 2*δ := hv.1
    linarith [h.thin]
  have hfin : volume (Metric.ball (pole R) (3*δ)) < ⊤ := by
    apply lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
    exact (isCompact_closedBall (pole R) (3*δ)).measure_lt_top
  refine ⟨?_, ⟨1, ?_⟩, ?_, ?_⟩
  · have hm : Measurable (onSlab R δ a) := by
      exact (measurable_const : Measurable (fun _ : V => (1 : ℝ))).indicator hs
    have hi : Measurable (fun y : Data A => y i) := measurable_pi_apply i
    exact hm.comp hi
  · intro y
    by_cases hy : y i ∈ slab R δ a
    · simp [onSlab, hy, Set.mem_Icc]
    · simp [onSlab, hy, Set.mem_Icc]
  · intro y hy
    simp [onSlab, hy]
  · intro y
    simp only [Function.update_self, onSlab]
    rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one]
    exact (ENNReal.toReal_mono hfin.ne (measure_mono hsub)).trans hb

end Cluster

end Landau
