-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterDefs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Cluster

variable {n m : ℕ} {R δ a α k ε Z : ℝ} {A : Finset (Idx n)} {u : Field n}

theorem mass_combine (h : Regime R δ a) (hA : Group R A)
    (hm : -log (a * δ^3) ≤ 16*R^2) :
    exp (-Count n) ≤ exp (-(Count n/2)) * (a*δ^3)^A.card := by
  have hR : 0 < R := by linarith [h.large]
  have ha : 0 < a := lt_of_lt_of_le (mul_pos hR h.thin) h.scale
  have hv : 0 < a * δ^3 := mul_pos ha (pow_pos h.thin 3)
  have hc : 0 ≤ (A.card : ℝ) := by positivity
  calc
    exp (-Count n) ≤ exp (-(Count n/2) + log ((a*δ^3)^A.card)) := by
      apply Real.exp_le_exp.mpr
      rw [Real.log_pow]
      linarith only [mul_le_mul_of_nonneg_left hm hc, hA.upper]
    _ = exp (-(Count n/2)) * (a*δ^3)^A.card := by
      rw [Real.exp_add, Real.exp_log (pow_pos hv A.card)]

end Cluster

end Landau
