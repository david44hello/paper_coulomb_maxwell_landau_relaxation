-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterSlabLimit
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

private lemma close_singular_continuous {X : Type*} [TopologicalSpace X]
    {v w : X → V} (hv : Continuous v) (hw : Continuous w)
    (α : ℝ) (he : 0 < ε) :
    Continuous (fun x => singular α ε (v x) (w x)) := by
  have hb : Continuous (fun x => ‖v x - w x‖ ^ 2 + ε) := by
    fun_prop
  unfold singular
  apply hb.rpow_const
  intro x
  left
  exact ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) he)

private lemma close_integral_le (ha : 0 < α) (ha' : α ≤ 1) (he : 0 < ε)
    (z : V) (d : ℝ) :
    (∫ v in Metric.ball z d, onSlab R δ a v * singular α ε v z) ≤
      ∫ v in Metric.ball z d, singular α ε v z := by
  have hc : Continuous (fun v : V => singular α ε v z) :=
    close_singular_continuous (v := fun v : V => v) (w := fun _ => z)
      continuous_id continuous_const α he
  have hclosed : IntegrableOn (fun v : V => singular α ε v z)
      (Metric.closedBall z d) volume :=
    hc.continuousOn.integrableOn_compact (isCompact_closedBall z d)
  have hint : Integrable (fun v : V => singular α ε v z)
      (volume.restrict (Metric.ball z d)) :=
    hclosed.mono_set Metric.ball_subset_closedBall
  have hslab : (fun v : V => onSlab R δ a v * singular α ε v z) =
      (slab R δ a).indicator (fun v => singular α ε v z) := by
    funext v
    by_cases hv : v ∈ slab R δ a
    · simp [onSlab, hv]
    · simp [onSlab, hv]
  rw [hslab]
  apply integral_mono (hint.indicator (slab_meas R δ a)) hint
  intro v
  by_cases hv : v ∈ slab R δ a
  · simp [hv]
  · rw [Set.indicator_of_notMem hv]
    exact (limited_singular ha ha' he v z).1

theorem close_test (ha : 0 < α) (ha' : α ≤ 1) (he : 0 < ε)
    (h : Regime R δ a) {d C : ℝ} (hd : 0 < d)
    (hball : ∀ z : V, (∫ v in Metric.ball z d, singular α ε v z) ≤ C)
    (i j : ↥A) (hij : i ≠ j) :
    admissibleTest R δ a C i (closeKernel α ε R δ a d i j) := by
  let S : Set (Data A) :=
    {y | y i ∈ Metric.ball (y j) d ∧ y i ∈ slab R δ a}
  have hk : closeKernel α ε R δ a d i j =
      S.indicator (fun y => singular α ε (y i) (y j)) := by
    funext y
    by_cases hb : y i ∈ Metric.ball (y j) d
    · rw [closeKernel, Set.indicator_of_mem hb]
      by_cases hs : y i ∈ slab R δ a
      · have hy : y ∈ S := ⟨hb, hs⟩
        rw [Set.indicator_of_mem hy, onSlab, Set.indicator_of_mem hs, one_mul]
      · have hy : y ∉ S := fun h' => hs h'.2
        rw [Set.indicator_of_notMem hy, onSlab, Set.indicator_of_notMem hs, zero_mul]
    · have hy : y ∉ S := fun h' => hb h'.1
      rw [closeKernel, Set.indicator_of_notMem hb, Set.indicator_of_notMem hy]
  refine ⟨?_, ⟨ε ^ (-α / 2), ?_⟩, ?_, ?_⟩
  · have hi : Continuous (fun y : Data A => y i) := continuous_apply i
    have hj : Continuous (fun y : Data A => y j) := continuous_apply j
    have hb : MeasurableSet {y : Data A | dist (y i) (y j) < d} :=
      (isOpen_lt (hi.dist hj) continuous_const).measurableSet
    have hS : MeasurableSet S :=
      hb.inter ((slab_meas R δ a).preimage hi.measurable)
    rw [hk]
    exact (close_singular_continuous hi hj α he).measurable.indicator hS
  · intro y
    rw [hk]
    have hs := limited_singular ha ha' he (y i) (y j)
    by_cases hy : y ∈ S
    · rw [Set.indicator_of_mem hy]
      exact hs
    · rw [Set.indicator_of_notMem hy]
      exact ⟨le_rfl, hs.1.trans hs.2⟩
  · intro y hy
    have hS : y ∉ S := fun h' => hy h'.2
    rw [hk, Set.indicator_of_notMem hS]
  · intro y
    simp only [closeKernel, Function.update_self, Function.update_of_ne hij.symm]
    rw [integral_indicator measurableSet_ball]
    exact (close_integral_le (R := R) (δ := δ) (a := a)
      ha ha' he (y j) d).trans (hball (y j))

end Cluster

end Landau
