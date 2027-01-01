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

theorem steer_norm (hu : 0 < dot u u) (huv : dot u v = 0) (t : ℝ) :
    dot (steer u v t) (steer u v t) ≠ 0 := by
  have hv : 0 ≤ dot v v := by
    unfold dot
    apply Finset.sum_nonneg
    intro i _
    rw [real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  have hvu : dot v u = 0 := by
    calc
      dot v u = dot u v := by
        unfold dot
        apply Finset.sum_congr rfl
        intro i _
        exact real_inner_comm _ _
      _ = 0 := huv
  have hl (a : ℝ) (z : Gas n) :
      dot (u + a • v) z = dot u z + a * dot v z := by
    simp only [dot, Pi.add_apply, Pi.smul_apply, inner_add_left,
      real_inner_smul_left, Finset.sum_add_distrib, Finset.mul_sum]
  have hr (a : ℝ) (z : Gas n) :
      dot z (u + a • v) = dot z u + a * dot z v := by
    simp only [dot, Pi.add_apply, Pi.smul_apply, inner_add_right,
      inner_smul_right, Finset.sum_add_distrib, Finset.mul_sum]
  unfold steer
  rw [hl, hr, hr, huv, hvu, mul_zero, add_zero, zero_add,
    ← mul_assoc, ← sq]
  exact ne_of_gt (add_pos_of_pos_of_nonneg hu (mul_nonneg (sq_nonneg _) hv))

end SphereCalculus

end Landau
