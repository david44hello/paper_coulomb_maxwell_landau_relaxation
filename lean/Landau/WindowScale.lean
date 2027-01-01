-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BlockTest

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

theorem window_scale {n : ℕ} {K δ : ℝ} {a : V → ℝ} (hk : 0 < K)
    (ha : ∀ u v : V, |a u - a v| ≤ K*‖u-v‖)
    {z : Parameters} (hz : z ∈ tempWindow δ) (hd : δ ≤ 1/4)
    {x : Gas n} (hx : x ∈ shell n) :
    |empirical a (affineTest z x) - empirical a x| ≤ 3*K*δ := by
  have hu : ‖z.1‖ ≤ δ := hz.1
  have hT : |z.2 - 1| ≤ δ := hz.2
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hu
  have ht : 0 ≤ z.2 := by
    linarith [(abs_le.mp hT).1]
  have hs : |√z.2 - 1| ≤ δ := by
    calc
      |√z.2 - 1| ≤ |√z.2 - 1| * (√z.2 + 1) := by
        exact le_mul_of_one_le_right (abs_nonneg _)
          (by linarith [Real.sqrt_nonneg z.2])
      _ = |z.2 - 1| := by
        have hp : 0 ≤ √z.2 + 1 := by positivity
        rw [← abs_of_nonneg hp, ← abs_mul]
        congr 1
        nlinarith [Real.sq_sqrt ht]
      _ ≤ δ := hT
  have hc : 0 < Count n := by
    unfold Count
    positivity
  have hconst (b : ℝ) : (∑ _i : Idx n, b) = Count n * b := by
    simp [Idx, Count, nsmul_eq_mul]
  have he : (∑ i, ‖x i‖ ^ 2) = 3 * Count n := hx.1
  have hnorm : (∑ i, ‖x i‖) ≤ 2 * Count n := by
    have hsum : (∑ i, 2 * ‖x i‖) ≤ ∑ i, (‖x i‖ ^ 2 + 1) := by
      apply Finset.sum_le_sum
      intro i _
      nlinarith [sq_nonneg (‖x i‖ - 1)]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, he, hconst 1, mul_one] at hsum
    linarith only [hsum]
  have hpoint (i : Idx n) :
      ‖affineTest z x i - x i‖ ≤ δ + δ * ‖x i‖ := by
    change ‖z.1 + √z.2 • x i - x i‖ ≤ δ + δ * ‖x i‖
    rw [add_sub_assoc, show √z.2 • x i - x i = (√z.2 - 1) • x i by
      rw [sub_smul, one_smul]]
    refine (norm_add_le _ _).trans (add_le_add hu ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hs (norm_nonneg _)
  unfold empirical
  rw [← sub_div, abs_div, abs_of_pos hc, div_le_iff₀ hc,
    ← Finset.sum_sub_distrib]
  calc
    |∑ i, (a (affineTest z x i) - a (x i))|
        ≤ ∑ i, |a (affineTest z x i) - a (x i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, K * (δ + δ * ‖x i‖) := by
      apply Finset.sum_le_sum
      intro i _
      exact (ha _ _).trans (mul_le_mul_of_nonneg_left (hpoint i) hk.le)
    _ = K * (Count n * δ + δ * ∑ i, ‖x i‖) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, hconst δ, ← Finset.mul_sum]
    _ ≤ K * (Count n * δ + δ * (2 * Count n)) := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hnorm hδ)) hk.le
    _ = 3 * K * δ * Count n := by ring

end Landau
