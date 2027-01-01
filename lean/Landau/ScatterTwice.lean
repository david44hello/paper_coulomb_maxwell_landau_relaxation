-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.EigenInputs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem scatter_twice {n : ℕ}
    (hd : ∀ (x z : Gas n) (a b : V),
      fderiv ℝ (fun y => scatter y a b) x z = mixed x z a b)
    (x z : Gas n) (a : V) :
    secondAlong (fun y => scatter y a a) x z = 2 * component a z := by
  let L : Gas n →ₗ[ℝ] ℝ :=
    { toFun := fun y => mixed y z a a
      map_add' := by
        intro u v
        unfold mixed
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        simp only [Pi.add_apply, inner_add_right]
        ring
      map_smul' := by
        intro t u
        change mixed (t • u) z a a = t * mixed u z a a
        unfold mixed
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        simp only [Pi.smul_apply, inner_smul_right]
        ring }
  let D : Gas n →L[ℝ] ℝ := ⟨L, L.continuous_of_finiteDimensional⟩
  have hD : (fun y : Gas n => fderiv ℝ (fun w => scatter w a a) y z) = ⇑D := by
    funext y
    exact hd y z a a
  unfold secondAlong
  rw [hD, D.hasFDerivAt.fderiv]
  change mixed z z a a = 2 * component a z
  simp only [mixed, component, Finset.mul_sum, pow_two, two_mul]

end Landau
