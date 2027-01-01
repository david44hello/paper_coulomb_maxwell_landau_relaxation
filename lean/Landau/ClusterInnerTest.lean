-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterSlabLimit
public import Landau.ClusterOnSlab
public import Landau.ClusterGeometry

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

private lemma inner_singular_continuous {X : Type*} [TopologicalSpace X]
    (α : ℝ) (he : 0 < ε) {v w : X → V}
    (hv : Continuous v) (hw : Continuous w) :
    Continuous (fun x => singular α ε (v x) (w x)) := by
  have hb : Continuous (fun x => ‖v x - w x‖ ^ 2 + ε) := by
    fun_prop
  unfold singular
  apply hb.rpow_const
  intro x
  left
  exact ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) he)

private lemma inner_slab_integral (ha : 0 < α) (ha' : α ≤ 1)
    (he : 0 < ε) (h : Regime R δ a) {w : V} (hw : w ∈ slab R δ a) :
    (∫ v, onSlab R δ a v * singular α ε v w) ≤
      ∫ v in Metric.ball w (5*δ), singular α ε v w := by
  have hc : Continuous (fun v : V => singular α ε v w) :=
    inner_singular_continuous α he continuous_id continuous_const
  have hclosed : IntegrableOn (fun v => singular α ε v w)
      (Metric.closedBall w (5*δ)) volume :=
    hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hint : IntegrableOn (fun v => singular α ε v w)
      (Metric.ball w (5*δ)) volume :=
    hclosed.mono_set Metric.ball_subset_closedBall
  have hsub : slab R δ a ⊆ Metric.ball w (5*δ) := by
    intro v hv
    rw [Metric.mem_ball, dist_eq_norm]
    exact lt_of_le_of_lt (slab_pair h hv hw).1 (by linarith [h.thin])
  have heq : (fun v => onSlab R δ a v * singular α ε v w) =
      (slab R δ a).indicator (fun v => singular α ε v w) := by
    funext v
    by_cases hv : v ∈ slab R δ a <;> simp [onSlab, Set.indicator, hv]
  rw [heq, integral_indicator (slab_meas R δ a)]
  refine setIntegral_mono_set hint ?_ ?_
  · exact Filter.Eventually.of_forall fun v =>
      (limited_singular ha ha' he v w).1
  · exact Filter.Eventually.of_forall fun v hv => hsub hv

theorem inner_test (ha : 0 < α) (ha' : α ≤ 1) (he : 0 < ε)
    (h : Regime R δ a) {C : ℝ}
    (hball : ∀ z : V, (∫ v in Metric.ball z (5*δ), singular α ε v z) ≤ C)
    (i j : ↥A) (hij : i ≠ j) :
    admissibleTest R δ a C i (fun y => onSlab R δ a (y j) * innerKernel α ε R δ a i j y) := by
  have hm : Measurable (onSlab R δ a) := by
    unfold onSlab
    exact measurable_const.indicator (slab_meas R δ a)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hi : Continuous (fun y : Data A => y i) := continuous_apply i
    have hj : Continuous (fun y : Data A => y j) := continuous_apply j
    unfold innerKernel
    exact (hm.comp hj.measurable).mul
      ((hm.comp hi.measurable).mul
        (inner_singular_continuous α he hi hj).measurable)
  · refine ⟨ε ^ (-α/2), ?_⟩
    intro y
    have hs := limited_singular ha ha' he (y i) (y j)
    have hzero : (0 : ℝ) ∈ Icc 0 (ε ^ (-α/2)) :=
      ⟨le_rfl, hs.1.trans hs.2⟩
    by_cases hj : y j ∈ slab R δ a
    · by_cases hi : y i ∈ slab R δ a
      · simpa [innerKernel, onSlab, Set.indicator, hi, hj] using hs
      · simpa [innerKernel, onSlab, Set.indicator, hi, hj] using hzero
    · simpa [onSlab, Set.indicator, hj] using hzero
  · intro y hy
    simp [innerKernel, onSlab, Set.indicator, hy]
  · intro y
    simp only [innerKernel, Function.update_self, Function.update_of_ne hij.symm]
    by_cases hj : y j ∈ slab R δ a
    · have hone : onSlab R δ a (y j) = 1 := by
        simp [onSlab, Set.indicator, hj]
      simp only [hone, one_mul]
      exact (inner_slab_integral ha ha' he h hj).trans (hball (y j))
    · have hC : 0 ≤ C := by
        refine le_trans ?_ (hball (y j))
        exact integral_nonneg fun v => (limited_singular ha ha' he v (y j)).1
      have hzero : onSlab R δ a (y j) = 0 := by
        simp [onSlab, Set.indicator, hj]
      simp [hzero, hC]

end Cluster

end Landau
