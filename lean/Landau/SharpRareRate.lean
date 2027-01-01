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

private lemma scarcity_bound (C x : ℝ) (hx : 0 ≤ x) (hc : 65536 * C ≤ x) :
    exp (x * (1/4)) * (x * (C * exp (-x/2) * x^2)) ≤ 2 := by
  have he : x / 16 ≤ exp (x / 16) := by
    linarith [Real.add_one_le_exp (x / 16)]
  have hp : C * x^3 ≤ exp (x / 4) := by
    calc
      C * x^3 = (65536 * C) * (x^3 / 65536) := by ring
      _ ≤ x * (x^3 / 65536) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
      _ = (x / 16)^4 := by ring
      _ ≤ (exp (x / 16))^4 :=
        pow_le_pow_left₀ (by positivity) he 4
      _ = exp (x / 4) := by
        rw [show x / 4 = (x / 16 + x / 16) + (x / 16 + x / 16) by ring]
        simp only [Real.exp_add]
        ring
  calc
    exp (x * (1/4)) * (x * (C * exp (-x/2) * x^2)) =
        C * x^3 * (exp (x * (1/4)) * exp (-x/2)) := by ring
    _ = C * x^3 * exp (-(x / 4)) := by
      rw [← Real.exp_add, show x * (1/4) + -x/2 = -(x / 4) by ring]
    _ ≤ exp (x / 4) * exp (-(x / 4)) :=
      mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
    _ = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    _ ≤ 2 := by norm_num

theorem scarcity_limit (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, exp (Count n * (1/4)) *
      (Count n * (C * exp (-(Count n)/2) * (Count n)^2)) ≤ 2 := by
  obtain ⟨m, hm⟩ := exists_nat_gt (65536 * C)
  filter_upwards [eventually_ge_atTop m] with n hn
  apply scarcity_bound C (Count n)
  · unfold Count
    positivity
  · refine hm.le.trans ?_
    unfold Count
    exact_mod_cast (show m ≤ n + 2 by omega)

end Sharp

end Landau
