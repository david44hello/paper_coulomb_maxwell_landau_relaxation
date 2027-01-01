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

private lemma dot_swap (a c : Gas n) : dot a c = dot c a := by
  unfold dot
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_comm]

private lemma dot_center_right (a p : Gas n) (ha : (∑ i, a i) = 0) :
    dot a (center p) = dot a p := by
  simp only [dot, center, inner_sub_right, Finset.sum_sub_distrib]
  rw [← sum_inner, ha, inner_zero_left, sub_zero]

private lemma dot_tangent_right (a x r : Gas n) :
    dot a (tangentPart x r) =
      dot a (center r) - (dot x r / (3 * Count n)) * dot a x := by
  simp only [dot, tangentPart, inner_sub_right, inner_smul_right,
    Finset.sum_sub_distrib, Finset.mul_sum]

theorem tangent_inner (hx : x ∈ shell n) (p r : Gas n) :
    (3 * Count n) * dot (tangentPart x p) (tangentPart x r) =
      (3 * Count n) * dot p (center r) - dot p x * dot r x := by
  have ht := project_tangent hx r
  have hz : dot (tangentPart x r) x = 0 := by
    rw [dot_swap]
    exact ht.2
  have he : dot (tangentPart x p) (tangentPart x r) =
      dot p (tangentPart x r) := by
    rw [dot_swap, dot_tangent_right, hz, mul_zero, sub_zero,
      dot_center_right (tangentPart x r) p ht.1, dot_swap]
  have hd : 3 * Count n ≠ 0 :=
    (mul_pos (by norm_num : (0 : ℝ) < 3) (count_pos n)).ne'
  rw [he, dot_tangent_right, dot_swap x r, mul_sub, ← mul_assoc,
    mul_comm (3 * Count n) (dot r x / (3 * Count n)),
    div_mul_cancel₀ _ hd, mul_comm (dot r x)]

end SphereCalculus

end Landau
