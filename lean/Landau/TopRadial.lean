-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.TopVariation

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem top_radial {n : ℕ} {x : Gas n} (A : Principal x)
    (hg : grad topSquare x = (2:ℝ) • axproj (A.e 0) x)
    (hh : ∀ z : Gas n, secondAlong topSquare x z = 2 * (component (A.e 0) z +
      mixed x z (A.e 0) (A.e 1) ^ 2 / (A.L - A.B) +
      mixed x z (A.e 0) (A.e 2) ^ 2 / (A.L - A.C))) :
    (∑ i, inner ℝ (x i) (grad topSquare x i)) = 2*A.L ∧
      secondAlong topSquare x x = 2*A.L := by
  have hm (j : Fin 3) (hj : (0 : Fin 3) ≠ j) :
      mixed x x (A.e 0) (A.e j) = 0 := by
    unfold mixed
    rw [Finset.sum_add_distrib, A.orth 0 j hj, A.orth j 0 (Ne.symm hj), add_zero]
  constructor
  · rw [hg, ← A.val₀]
    unfold component
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Pi.smul_apply, inner_smul_right]
    unfold axproj
    rw [inner_smul_right, pow_two, real_inner_comm (x i) (A.e 0)]
  · rw [hh x, A.val₀, hm 1 (by decide), hm 2 (by decide)]
    simp

end Landau
