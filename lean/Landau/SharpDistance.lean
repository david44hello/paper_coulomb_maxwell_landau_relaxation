-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SharpDefs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Sharp

variable {n : ℕ} {γ L N R T : ℝ} {F u : Field n} {ψ : ℝ → ℝ}
open Cluster

theorem separated_weight (hg : γ ≤ 0) (x : Gas n) (hx : energy x = 3*Count n)
    (h : x 0 ∈ band (Count n)) {j : Idx n} (hj : j ≠ 0) (ε : ℝ) (he : 0 < ε) :
    (‖x 0 - x j‖^2 + ε)^(γ/2) ≤ (1/16:ℝ)^(γ/2) * (Count n)^(γ/2) := by
  have hN : 0 < Count n := by
    unfold Count
    positivity
  have h0 : 2 * Count n ≤ ‖x 0‖ ^ 2 := h.1
  have hpair : ‖x j‖ ^ 2 + ‖x 0‖ ^ 2 ≤ energy x := by
    unfold energy
    calc
      ‖x j‖ ^ 2 + ‖x 0‖ ^ 2 =
          ∑ i ∈ ({j, 0} : Finset (Idx n)), ‖x i‖ ^ 2 := by
            rw [Finset.sum_insert (by simp [hj]), Finset.sum_singleton]
      _ ≤ ∑ i : Idx n, ‖x i‖ ^ 2 := by
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ _) (fun i _ _ => sq_nonneg _)
  have hj2 : ‖x j‖ ^ 2 ≤ Count n := by
    linarith only [hpair, hx, h0]
  have hj' : ‖x j‖ ≤ √(Count n) := by
    refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hN.le]
    exact hj2
  have h0' : 5 / 4 * √(Count n) ≤ ‖x 0‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [mul_pow, Real.sq_sqrt hN.le]
    linarith only [h0, hN]
  have hdist : √(Count n) / 4 ≤ ‖x 0 - x j‖ := by
    linarith only [h0', hj', norm_sub_norm_le (x 0) (x j)]
  have hsq : (√(Count n) / 4) ^ 2 ≤ ‖x 0 - x j‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) hdist 2
  rw [div_pow, Real.sq_sqrt hN.le] at hsq
  have hbase : (1 / 16 : ℝ) * Count n ≤ ‖x 0 - x j‖ ^ 2 + ε := by
    linarith only [hsq, he]
  rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 16) hN.le]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) hbase (by linarith only [hg])

end Sharp

end Landau
