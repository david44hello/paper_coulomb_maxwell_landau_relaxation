-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterProjection

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Cluster

variable {n m : ℕ} {R δ a α k ε Z : ℝ} {A : Finset (Idx n)} {u : Field n}
open Peel
variable {f : V → ℝ} {r : Frame A m} {ν : Measure (Data A)}

theorem affine_power (hk : 5 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : V) (T : ℝ), ‖v‖ ≤ 1 → T ∈ Icc (1/2:ℝ) 2 →
      ∀ w : V, ‖v+√T • w‖^(2*k) ≤ C * (1+‖w‖^(2*k)) := by
  have hp : 0 ≤ 2 * k := by linarith
  have hC : 0 < (3 : ℝ) ^ (2 * k) := by positivity
  refine ⟨(3 : ℝ) ^ (2 * k), hC, ?_⟩
  intro v T hv hT w
  have hT0 : 0 ≤ T := by linarith [hT.1]
  have hs : √T ≤ 2 := by
    nlinarith [Real.sq_sqrt hT0, sq_nonneg (√T - 2), hT.2]
  have hb : ‖v + √T • w‖ ≤ 1 + 2 * ‖w‖ := by
    calc
      ‖v + √T • w‖ ≤ ‖v‖ + ‖√T • w‖ := norm_add_le _ _
      _ = ‖v‖ + √T * ‖w‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg T)]
      _ ≤ 1 + 2 * ‖w‖ :=
        add_le_add hv (mul_le_mul_of_nonneg_right hs (norm_nonneg w))
  have hw0 : 0 ≤ ‖w‖ ^ (2 * k) :=
    Real.rpow_nonneg (norm_nonneg w) _
  rcases le_total ‖w‖ 1 with hw | hw
  · calc
      ‖v + √T • w‖ ^ (2 * k) ≤ (3 : ℝ) ^ (2 * k) :=
        Real.rpow_le_rpow (norm_nonneg _) (by linarith) hp
      _ ≤ (3 : ℝ) ^ (2 * k) * (1 + ‖w‖ ^ (2 * k)) :=
        le_mul_of_one_le_right hC.le (by linarith)
  · calc
      ‖v + √T • w‖ ^ (2 * k) ≤ (3 * ‖w‖) ^ (2 * k) :=
        Real.rpow_le_rpow (norm_nonneg _) (by linarith) hp
      _ = (3 : ℝ) ^ (2 * k) * ‖w‖ ^ (2 * k) := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (norm_nonneg w)]
      _ ≤ (3 : ℝ) ^ (2 * k) * (1 + ‖w‖ ^ (2 * k)) :=
        mul_le_mul_of_nonneg_left (by linarith) hC.le

end Cluster

end Landau
