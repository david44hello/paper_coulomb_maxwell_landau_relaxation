-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Isotropy
public import Landau.BlockDiss

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

namespace Isotropic
variable {n : ℕ}

private lemma centered_coord_bound (x : Gas n) (i : Idx n) :
    ‖center x i‖ ^ 2 ≤ energy (center x) := by
  unfold energy
  exact Finset.single_le_sum (f := fun j => ‖center x j‖ ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)

private lemma stats_ball_subset (n : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    (sampleStats (n := n)) ⁻¹' Metric.closedBall (0 : Parameters) R ⊆
      Metric.closedBall (0 : Gas n) (√(R * (3 * Count n)) + R) := by
  intro x hx
  change sampleStats x ∈ Metric.closedBall (0 : Parameters) R at hx
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  change max ‖(sampleStats x).1‖ ‖(sampleStats x).2‖ ≤ R at hx
  obtain ⟨hu, ht⟩ := max_le_iff.mp hx
  rw [Real.norm_eq_abs] at ht
  have ht' : energy (center x) / (3 * Count n) ≤ R :=
    (le_abs_self _).trans ht
  have hN : 0 < 3 * Count n := by
    unfold Count
    positivity
  have he : energy (center x) ≤ R * (3 * Count n) :=
    (div_le_iff₀ hN).mp ht'
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg (add_nonneg (Real.sqrt_nonneg _) hR)).2
  intro i
  have hc : ‖center x i‖ ≤ √(R * (3 * Count n)) := by
    rw [← Real.sqrt_sq (norm_nonneg (center x i))]
    exact Real.sqrt_le_sqrt ((centered_coord_bound x i).trans he)
  calc
    ‖x i‖ = ‖center x i + (sampleStats x).1‖ := by
      change ‖x i‖ = ‖x i - (sampleStats x).1 + (sampleStats x).1‖
      rw [sub_add_cancel]
    _ ≤ ‖center x i‖ + ‖(sampleStats x).1‖ := norm_add_le _ _
    _ ≤ √(R * (3 * Count n)) + R := add_le_add hc hu

private lemma stats_ball_finite (n : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    ((flatVol n).map sampleStats) (Metric.closedBall (0 : Parameters) R) < ⊤ := by
  rw [Measure.map_apply (stats_measurable n)
    (isCompact_closedBall (0 : Parameters) R).measurableSet]
  refine lt_of_le_of_lt (measure_mono (stats_ball_subset n R hR)) ?_
  unfold flatVol
  exact (isCompact_closedBall (0 : Gas n) (√(R * (3 * Count n)) + R)).measure_lt_top

theorem stats_sigma (n : ℕ) : SigmaFinite ((flatVol n).map sampleStats) := by
  refine ⟨⟨⟨fun k : ℕ => Metric.closedBall (0 : Parameters) (k : ℝ),
    fun _ => Set.mem_univ _,
    fun k => stats_ball_finite n (k : ℝ) (Nat.cast_nonneg k), ?_⟩⟩⟩
  apply Set.eq_univ_of_forall
  intro z
  obtain ⟨k, hk⟩ := exists_nat_gt ‖z‖
  refine Set.mem_iUnion.mpr ⟨k, ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hk.le

end Isotropic

end Landau
