-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SphereData

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace SphereCalculus
variable {n : ℕ} {x u v : Gas n} {q g : Field n} {b : ℝ → ℝ}
variable {ι : Type} [Fintype ι] {w : ι → Gas n}

theorem orthogonal_part (hu : ZeroMean u) (hv : ZeroMean v) (hh : 0 < dot u u) :
    ∃ z : Gas n, ZeroMean z ∧ dot u z = 0 ∧ wedge u z = wedge u v := by
  let a : ℝ := dot u v / dot u u
  refine ⟨v - a • u, ?_, ?_, ?_⟩
  · unfold ZeroMean at hu hv ⊢
    simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_sub_distrib,
      ← Finset.smul_sum, hu, hv, smul_zero, sub_zero]
  · have h : dot u (v - a • u) = dot u v - a * dot u u := by
      simp [dot, inner_sub_right, inner_smul_right, Finset.sum_sub_distrib,
        Finset.mul_sum]
    rw [h]
    exact sub_eq_zero.mpr (div_mul_cancel₀ (dot u v) hh.ne').symm
  · apply ContinuousLinearMap.ext
    intro y
    change dot u y • (v - a • u) - dot (v - a • u) y • u =
      dot u y • v - dot v y • u
    have h : dot (v - a • u) y = dot v y - a * dot u y := by
      simp [dot, inner_sub_left, inner_smul_left, Finset.sum_sub_distrib,
        Finset.mul_sum]
    rw [h]
    module

end SphereCalculus

end Landau
