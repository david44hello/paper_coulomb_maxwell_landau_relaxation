-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.TicketAffine
public import Landau.ClusterSlabLimit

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

theorem affine_singular (ha : 0 < α) (ha' : α ≤ 1) (he : 0 < ε)
    {T : ℝ} (ht : T ∈ Icc (1/2:ℝ) 2) (v u : V)
    {C : ℝ} (hc : ∀ z, (∫ w in Metric.ball z 1, singular α ε w z) ≤ C) :
    let g := (Metric.ball v 1).indicator (fun w => singular α ε w v)
    (∫ y : V, g (u + √T • y)) ≤ 8*C ∧ Integrable (fun y : V => g (u + √T • y)) volume := by
  intro g
  have hT : 6 ≤ 21 * T := by
    linarith [ht.1]
  have hm : Measurable (fun w : V => singular α ε w v) := by
    unfold singular
    fun_prop
  have hg : Measurable g := hm.indicator measurableSet_ball
  have hp : ∀ w, 0 ≤ g w := by
    intro w
    by_cases hw : w ∈ Metric.ball v 1
    · simpa only [g, Set.indicator_of_mem hw] using (limited_singular ha ha' he w v).1
    · simp [g, hw]
  have hi : Integrable g volume := by
    unfold g
    rw [integrable_indicator_iff measurableSet_ball]
    letI : IsFiniteMeasure (volume.restrict (Metric.ball v 1)) :=
      ⟨by
        rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
        exact lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
          (isCompact_closedBall v 1).measure_lt_top⟩
    have hb : Integrable (fun _ : V => ε ^ (-α / 2))
        (volume.restrict (Metric.ball v 1)) :=
      integrable_const _
    refine hb.mono' hm.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (limited_singular ha ha' he w v).1]
      exact (limited_singular ha ha' he w v).2
  have hC : (∫ w : V, g w) ≤ C := by
    unfold g
    rw [integral_indicator measurableSet_ball]
    exact hc v
  obtain ⟨hint, hle⟩ := projected_affine u T hT g hg hp hi
  exact ⟨hle.trans (mul_le_mul_of_nonneg_left hC (by norm_num)), hint⟩

end Cluster

end Landau
