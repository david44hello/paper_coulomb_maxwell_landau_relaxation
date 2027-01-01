-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.StepData

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

namespace TimeStep
variable {n : ℕ} {Q : Field n → ℝ≥0∞} {S : Flow n} {f g u v : Field n} {h t s : ℝ}
variable {A : ℝ → Field n → ℝ≥0∞} {U : ℝ → Flow n}

private lemma distance_eq_norm_sub (hf : MemLp f 2 (πN n))
    (hg : MemLp g 2 (πN n)) :
    distance f g = ‖hf.toLp f - hg.toLp g‖ := by
  unfold distance
  rw [← MemLp.toLp_sub, Lp.norm_toLp]

private lemma four_points_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f g u v : E) :
    ‖v - f‖ ^ 2 + ‖u - g‖ ^ 2 ≤
      ‖u - f‖ ^ 2 + ‖v - g‖ ^ 2 + ‖u - v‖ ^ 2 + ‖f - g‖ ^ 2 := by
  have hid :
      ‖u - f‖ ^ 2 + ‖v - g‖ ^ 2 + ‖u - v‖ ^ 2 + ‖f - g‖ ^ 2 =
        ‖v - f‖ ^ 2 + ‖u - g‖ ^ 2 + ‖u - v - (f - g)‖ ^ 2 := by
    simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right]
    ring
  rw [hid]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem four_points (hf : MemLp f 2 (πN n)) (hg : MemLp g 2 (πN n))
    (hu : MemLp u 2 (πN n)) (hv : MemLp v 2 (πN n)) :
    distance v f ^ 2 + distance u g ^ 2 ≤
      distance u f ^ 2 + distance v g ^ 2 + distance u v ^ 2 + distance f g ^ 2 := by
  rw [distance_eq_norm_sub hv hf, distance_eq_norm_sub hu hg,
    distance_eq_norm_sub hu hf, distance_eq_norm_sub hv hg,
    distance_eq_norm_sub hu hv, distance_eq_norm_sub hf hg]
  exact four_points_inner (hf.toLp f) (hg.toLp g) (hu.toLp u) (hv.toLp v)

end TimeStep

end Landau
