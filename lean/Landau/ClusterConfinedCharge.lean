-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterJointBorel
public import Landau.ClusterOnSlab
public import Landau.ClusterCoordinates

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

theorem bounded_without (hf : Profile R δ a f) (i : ↥A) :
    let w := fun y => without f i y * onSlab R δ a (y i)
    Measurable w ∧ (∀ y, w y ∈ Icc (0:ℝ) 1) ∧
    (∀ y, w y ≠ 0 → confined R δ a y) ∧
    ∀ x, w (readout A x) = residue A f i.val x * onSlab R δ a (x i.val) := by
  dsimp only
  obtain ⟨_, _, hmeas, hbound, hsupp⟩ := joint_data hf i
  have hon : Measurable (onSlab R δ a) := by
    unfold onSlab
    exact measurable_const.indicator (slab_meas R δ a)
  have hi : Measurable (fun y : Data A => y i) := measurable_pi_apply i
  refine ⟨hmeas.mul (hon.comp hi), ?_, ?_, ?_⟩
  · intro y
    by_cases hy : y i ∈ slab R δ a
    · simpa only [onSlab, Set.indicator_of_mem hy, mul_one] using hbound y
    · simp [onSlab, hy, Set.mem_Icc]
  · intro y hw j
    by_cases hj : j = i
    · subst j
      by_contra hy
      apply hw
      simp [onSlab, hy]
    · refine hsupp y ?_ j hj
      intro hz
      apply hw
      rw [hz, zero_mul]
  · intro x
    exact congrArg (fun z : ℝ => z * onSlab R δ a (x i.val))
      (data_residue A f i x).symm

end Cluster

end Landau
