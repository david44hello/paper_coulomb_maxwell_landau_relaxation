-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.RowWork

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

variable {n : ℕ}

/-- One row of the ambient particle vector, expressed in a spatial basis. -/
def spatialRow (z : Gas n) (e : V) : Row n :=
  WithLp.toLp 2 fun i => inner ℝ e (z i)

def frameGradient (C : Spectrum) (z : Gas n) (i : Fin 3) : Row n := spatialRow z (C.e i)

theorem spatial_center {z : Gas n} (hz : ∑ i, z i = 0) (e : V) :
    ∑ i, spatialRow z e i = 0 := by
  change (∑ i, inner ℝ e (z i)) = 0
  rw [← inner_sum,hz,inner_zero_right]

theorem spatial_component (z : Gas n) (e : V) :
    component e z = ‖spatialRow z e‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl

theorem spatial_energy (z : Gas n) (C : Spectrum) :
    energy z = ‖frameGradient C z 0‖^2 + ‖frameGradient C z 1‖^2 + ‖frameGradient C z 2‖^2 := by
  unfold frameGradient
  simp only [← spatial_component,component,energy,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => orthogonal_energy C (z i)

theorem spatial_work (C : Spectrum) (z : Gas n) (u v w : Row n) :
    (∑ i, inner ℝ (z i) (assemble C u v w i)) =
      √(Count n) * (√C.first * inner ℝ u (frameGradient C z 0) +
        √C.second * inner ℝ v (frameGradient C z 1) +
        √C.third * inner ℝ w (frameGradient C z 2)) := by
  have hm := count_pos n
  rw [work_identity]
  simp only [rowWork,Real.sqrt_mul hm.le]
  simp only [frameGradient,spatialRow,PiLp.inner_apply,RCLike.inner_apply,conj_trivial,mul_comm]
  ring

end Landau
