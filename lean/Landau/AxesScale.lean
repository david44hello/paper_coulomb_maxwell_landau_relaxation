-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SampleAxes

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem axes_radial {n : ℕ} {x : Gas n} (A : Axes (center x)) :
    Nonempty (Axes (gasRadial x)) := by
  have henergy : 0 < energy (center x) := by
    by_contra! h
    have hz (i : Idx n) : center x i = 0 := by
      have hi : ‖center x i‖ ^ 2 ≤ energy (center x) := by
        unfold energy
        exact Finset.single_le_sum (f := fun j : Idx n => ‖center x j‖ ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      by_contra hne
      exact (not_lt_of_ge (hi.trans h)) (pow_pos (norm_pos_iff.mpr hne) 2)
    have hfull := A.full
    rw [← spatial_component] at hfull
    simp [component, hz] at hfull
  let c : ℝ := √(3 * Count n) / √(energy (center x))
  have hc : 0 < c :=
    div_pos (Real.sqrt_pos.mpr (mul_pos (by norm_num) (count_pos n)))
      (Real.sqrt_pos.mpr henergy)
  have hrow (e : V) :
      spatialRow (gasRadial x) e = c • spatialRow (center x) e := by
    ext i
    change inner ℝ e (c • center x i) = c * inner ℝ e (center x i)
    rw [inner_smul_right]
  have hsq (e : V) :
      ‖spatialRow (gasRadial x) e‖ ^ 2 =
        c ^ 2 * ‖spatialRow (center x) e‖ ^ 2 := by
    rw [hrow, norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_pow]
  refine ⟨⟨A.e, A.ortho, ?_, ?_, ?_⟩⟩
  · intro a b hab
    change ‖spatialRow (gasRadial x) (A.e b)‖ ^ 2 <
      ‖spatialRow (gasRadial x) (A.e a)‖ ^ 2
    rw [hsq, hsq]
    exact mul_lt_mul_of_pos_left (A.desc hab) (pow_pos hc 2)
  · rw [hsq]
    exact mul_pos (pow_pos hc 2) A.full
  · intro a b hab
    rw [hrow, hrow, inner_smul_right, inner_smul_left, A.diag a b hab,
      mul_zero, mul_zero]

end Landau
