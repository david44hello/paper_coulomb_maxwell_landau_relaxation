-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Signature

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

/-- Exponential decay without differentiability, up to a fixed terminal time. -/
theorem grid_bound {h : ℝ → ℝ} {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t)
    (step : ∀ s u : ℝ, 0 ≤ s → s ≤ u → u ≤ t →
      h u + (u - s) * c * h u ≤ h s) :
    h t ≤ exp (-(c * t)) * h 0 := by
  have hl : Tendsto (fun n : ℕ => (1 + c * t / (n : ℝ)) ^ n * h t)
      atTop (𝓝 (Real.exp (c * t) * h t)) :=
    (Real.tendsto_one_add_div_pow_exp (c * t)).mul_const (h t)
  have hlim : Real.exp (c * t) * h t ≤ h 0 := by
    apply le_of_tendsto hl
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    let x : ℕ → ℝ := fun j => (j : ℝ) * t / (n : ℝ)
    have hx : Monotone x := by
      intro i j hij
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) ht) hn'.le
    have hx0 : x 0 = 0 := by simp [x]
    have hxn : x n = t := by
      dsimp [x]
      exact (div_eq_iff hn'.ne').2 (mul_comm _ _)
    have hgrid : ∀ j : ℕ, j ≤ n →
        (1 + c * t / (n : ℝ)) ^ j * h (x j) ≤ h 0 := by
      intro j
      induction j with
      | zero =>
          intro _
          simp [hx0]
      | succ j ih =>
          intro hj
          have hs : 0 ≤ x j := by
            rw [← hx0]
            exact hx (Nat.zero_le j)
          have hnext := step (x j) (x (j + 1)) hs
            (hx (Nat.le_succ j)) ((hx hj).trans hxn.le)
          have hdelta : (x (j + 1) - x j) * c = c * t / (n : ℝ) := by
            dsimp [x]
            push_cast
            ring
          rw [hdelta] at hnext
          rw [pow_succ, mul_assoc, add_mul, one_mul]
          refine le_trans ?_ (ih (Nat.le_of_succ_le hj))
          exact mul_le_mul_of_nonneg_left hnext (by positivity)
    simpa only [hxn] using hgrid n le_rfl
  rw [Real.exp_neg]
  calc
    h t = (Real.exp (c * t))⁻¹ * (Real.exp (c * t) * h t) := by
      rw [← mul_assoc, inv_mul_cancel₀ (Real.exp_pos _).ne', one_mul]
    _ ≤ (Real.exp (c * t))⁻¹ * h 0 :=
      mul_le_mul_of_nonneg_left hlim (inv_nonneg.mpr (Real.exp_pos _).le)

end Landau
