-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SoftCut

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Soft

variable {n : ℕ} {k α σ Λ ε γ : ℝ} {φ : ℝ → ℝ}

theorem young_terms (w b : ℝ) (hw : 0 ≤ w) (hb : 0 < b)
    (f : ℝ) (g z : V) :
    -2 * w * f * (∑ a, g a * z a) ≤
      b * w * ‖g‖^2 + b⁻¹ * w * ‖z‖^2 * f^2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  calc
    _ ≤ -2 * w * f * (g a * z a) + w / b * (b * g a + f * z a)^2 :=
      le_add_of_nonneg_right
        (mul_nonneg (div_nonneg hw hb.le) (sq_nonneg (b * g a + f * z a)))
    _ = _ := by
      field_simp
      ring

end Soft

end Landau
