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

theorem axis_pair (i : Idx n) (a : V) (z : Gas n) :
    dot (axisStep i a) z = inner ℝ a (center z i) := by
  have hi : ∑ j, inner ℝ ((Pi.single i a : Gas n) j) (z j) = inner ℝ a (z i) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      rw [Pi.single_eq_of_ne hji,inner_zero_left]
    · simp
  simp only [dot,axisStep,center,inner_sub_left,Finset.sum_sub_distrib,hi,real_inner_smul_left,
    ← Finset.mul_sum,← inner_sum,inner_sub_right,real_inner_smul_right]
  simp

end SphereCalculus

end Landau
