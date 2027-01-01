-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterCoordinates
public import Landau.ClusterProjectBase
public import Landau.ClusterJointBorel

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

theorem kernel_integral (hp : Polar r ν) (hf : Profile R δ a f)
    (i : ↥A) {D : ℝ} {t : Data A → ℝ} (ht : admissibleTest R δ a D i t) :
    Integrable (kernelTest m f i t) volume ∧
    (∫ x : Gas n, residue A f i.val x * t (readout A x) ∂πN n) =
      ∫ y, kernelTest m f i t y := by
  obtain ⟨_, _, hw, hb, _⟩ := joint_data hf i
  obtain ⟨C, hC⟩ := ht.2.1
  have hg : Boxed (fun y => without f i y * t y) C := by
    refine ⟨hw.mul ht.1, ?_⟩
    intro y
    refine ⟨mul_nonneg (hb y).1 (hC y).1, ?_⟩
    calc
      without f i y * t y ≤ 1 * t y :=
        mul_le_mul_of_nonneg_right (hb y).2 (hC y).1
      _ = t y := one_mul _
      _ ≤ C := (hC y).2
  letI : IsProbabilityMeasure (πN n) := gas_probability n
  have hi : Integrable
      (fun x => without f i (readout A x) * t (readout A x)) (πN n) :=
    (hg.precomp (readout_meas A)).integrable
  have heq : kernelTest m f i t =
      fun y => reference m y * (without f i y * t y) := by
    funext y
    exact mul_assoc _ _ _
  simp only [heq, data_residue A f i]
  exact project_test (g := fun y => without f i y * t y) hp hg.meas hi

end Cluster

end Landau
