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

theorem data_core_volume (A : Finset (Idx n)) {U : Set V} (hu : MeasurableSet U)
    (hfin : volume U ≠ ⊤) :
    MeasurableSet {y : Data A | ∀ i, y i ∈ U} ∧
    volume.real {y : Data A | ∀ i, y i ∈ U} = (volume.real U)^A.card := by
  constructor
  · have he : {y : Data A | ∀ i, y i ∈ U} =
        ⋂ i : ↥A, {y : Data A | y i ∈ U} := by
      ext y
      simp only [Set.mem_setOf_eq, Set.mem_iInter]
    rw [he]
    exact MeasurableSet.iInter fun i =>
      hu.preimage (show Measurable (fun y : Data A => y i) from measurable_pi_apply i)
  · have he : {y : Data A | ∀ i, y i ∈ U} =
        Set.pi Set.univ (fun _ : ↥A => U) := by
      ext y
      simp [Set.mem_pi]
    rw [he]
    change ((Measure.pi (fun _ : ↥A => (volume : Measure V)))
      (Set.pi Set.univ (fun _ : ↥A => U))).toReal = (volume U).toReal ^ A.card
    rw [Measure.pi_pi, ENNReal.toReal_prod]
    simp [Finset.prod_const]

end Cluster

end Landau
