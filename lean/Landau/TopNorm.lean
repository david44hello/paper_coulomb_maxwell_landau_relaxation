-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.TopVariation

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private lemma top_norm_term (e v : V) (he : ‖e‖ = 1) (t : ℝ) :
    ‖(2 : ℝ) • (inner ℝ e v • e - t • v)‖ ^ 2 =
      4 * (inner ℝ e v ^ 2 - 2 * t * inner ℝ e v ^ 2 + t ^ 2 * ‖v‖ ^ 2) := by
  have hinner (a b : ℝ) (y z : V) :
      inner ℝ (a • y) (b • z) = b * (a * inner ℝ y z) := by
    rw [inner_smul_right, real_inner_comm, inner_smul_right, real_inner_comm]
  rw [norm_smul, mul_pow, norm_sub_sq_real, hinner]
  simp only [norm_smul, he, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

theorem top_norm {n : ℕ} {x : Gas n} (hx : x ∈ shell n) (A : Principal x)
    {u : ℝ} (hu : A.L = 3*Count n*(1-u))
    (hg : sphereGrad topSquare x = fun i => (2:ℝ) • (axproj (A.e 0) x i - (1-u) • x i)) :
    energy (sphereGrad topSquare x) = 12 * Count n * u * (1-u) := by
  calc
    energy (sphereGrad topSquare x) =
        4 * (component (A.e 0) x - 2 * (1-u) * component (A.e 0) x +
          (1-u) ^ 2 * energy x) := by
      rw [hg]
      unfold energy component
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      exact top_norm_term (A.e 0) (x i) (A.ortho.norm_eq_one 0) (1-u)
    _ = 12 * Count n * u * (1-u) := by
      rw [A.val₀, hu, hx.1]
      ring

end Landau
