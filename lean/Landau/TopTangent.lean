-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.TopVariation

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem top_tangent {n : ℕ} {x : Gas n} (hx : x ∈ shell n) (A : Principal x)
    (hg : grad topSquare x = (2:ℝ) • axproj (A.e 0) x)
    {u : ℝ} (hu : A.L = 3*Count n*(1-u)) :
    sphereGrad topSquare x = fun i => (2:ℝ) • (axproj (A.e 0) x i - (1-u) • x i) := by
  have hxsum : (∑ i, x i) = 0 := hx.2
  have hproj : (∑ i, axproj (A.e 0) x i) = 0 := by
    simp only [axproj]
    rw [← Finset.sum_smul, ← inner_sum, hxsum, inner_zero_right, zero_smul]
  have hsum : (∑ i, grad topSquare x i) = 0 := by
    rw [hg]
    simp only [Pi.smul_apply]
    rw [← Finset.smul_sum, hproj, smul_zero]
  have hrad : (∑ i, inner ℝ (x i) (grad topSquare x i)) = 2 * A.L := by
    rw [hg, ← A.val₀]
    unfold component
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    simp only [Pi.smul_apply, axproj, inner_smul_right, pow_two]
    rw [real_inner_comm (x i) (A.e 0)]
  have hden : (3 : ℝ) * Count n ≠ 0 :=
    ne_of_gt (mul_pos (by norm_num) (count_pos n))
  have hcoeff : 2 * A.L / (3 * Count n) = 2 * (1-u) := by
    apply (div_eq_iff hden).2
    rw [hu]
    ring
  funext i
  simp only [sphereGrad, tangentPart, center, hsum, smul_zero, sub_zero, hrad, hcoeff]
  rw [hg, Pi.smul_apply, smul_sub, smul_smul]

end Landau
