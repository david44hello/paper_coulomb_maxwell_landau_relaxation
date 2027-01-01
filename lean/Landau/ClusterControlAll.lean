-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterProjection
public import Landau.ClusterGeometry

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

theorem cost_scale (ha : 0 < α) (ha' : α ≤ 1)
    (h : Regime R δ a) {C : ℝ} (hc : 0 < C) :
    exp 100 * (C*(5*δ)^(3-α)) / (a*δ^3) ≤
      exp 100 * C * 125 / a * δ^(-α) := by
  have hδ : 0 < δ := h.thin
  have ha₀ : 0 < a := h.bounds.2.1
  have hthree (x : ℝ) : x ^ (3 : ℝ) = x ^ (3 : ℕ) := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h5 : (5 : ℝ) ^ (3 - α) ≤ 125 := by
    calc
      (5 : ℝ) ^ (3 - α) ≤ (5 : ℝ) ^ (3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 125 := by rw [hthree]; norm_num
  have hpow : δ ^ (3 - α) = δ ^ (3 : ℕ) * δ ^ (-α) := by
    rw [sub_eq_add_neg, Real.rpow_add hδ, hthree]
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 5) hδ.le]
  calc
    exp 100 * (C * ((5 : ℝ) ^ (3 - α) * δ ^ (3 - α))) / (a * δ^3) ≤
        exp 100 * (C * (125 * δ ^ (3 - α))) / (a * δ^3) := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h5 (Real.rpow_nonneg hδ.le _)) hc.le)
          (Real.exp_pos _).le)
        (by positivity)
    _ = exp 100 * C * 125 / a * δ ^ (-α) := by
      rw [hpow]
      field_simp <;> ring

end Cluster

end Landau
