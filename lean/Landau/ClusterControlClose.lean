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

theorem close_scale (ha : 0 < α) (ha' : α ≤ 1)
    (h : Regime R δ a) {K C : ℝ} (hK : 128 ≤ K) (hs : K*a ≤ 1) (hc : 0 < C) :
    exp 100 * (C*(K*a*δ)^(3-α)) / (a*δ^3) ≤
      exp 100 * C * K^2 * a * δ^(-α) := by
  have hδ : 0 < δ := h.thin
  have hap : 0 < a := h.bounds.2.1
  have hKp : 0 < K := by linarith
  have hKa : 0 < K*a := mul_pos hKp hap
  have hpow : (K*a)^(3-α) ≤ (K*a)^2 := by
    rw [← Real.rpow_natCast (K*a) 2]
    apply Real.rpow_le_rpow_of_exponent_ge hKa hs
    norm_num <;> linarith
  have hδpow : δ^(3-α) = δ^3 * δ^(-α) := by
    rw [sub_eq_add_neg, Real.rpow_add hδ, ← Real.rpow_natCast δ 3] <;> norm_num
  rw [Real.mul_rpow hKa.le hδ.le, hδpow]
  apply (div_le_iff₀ (by positivity : 0 < a*δ^3)).2
  calc
    exp 100 * (C * ((K*a)^(3-α) * (δ^3 * δ^(-α)))) ≤
        exp 100 * (C * ((K*a)^2 * (δ^3 * δ^(-α)))) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hpow (by positivity)) hc.le)
            (exp_pos _).le
    _ = exp 100 * C * K^2 * a * δ^(-α) * (a*δ^3) := by ring

end Cluster

end Landau
