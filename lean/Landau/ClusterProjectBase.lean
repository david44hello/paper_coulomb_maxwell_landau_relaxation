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

theorem project_test (hp : Polar r ν) {g : Data A → ℝ} (hm : Measurable g)
    (hi : Integrable (fun x => g (readout A x)) (πN n)) :
    Integrable (fun y => reference m y * g y) volume ∧
    (∫ x, g (readout A x) ∂πN n) = ∫ y, reference m y * g y := by
  haveI : IsProbabilityMeasure (πN m) := gas_probability m
  have havg : avg r (fun x => g (readout A x)) = g := by
    funext y
    simp [avg, r.read_fill, integral_const]
  obtain ⟨hint, heq⟩ := hp.formula (fun x => g (readout A x))
    (hm.comp (readout_meas A)) hi
  rw [havg] at hint heq
  obtain ⟨href, hvol⟩ := hp.density hint
  exact ⟨href, heq.trans hvol.symm⟩

end Cluster

end Landau
