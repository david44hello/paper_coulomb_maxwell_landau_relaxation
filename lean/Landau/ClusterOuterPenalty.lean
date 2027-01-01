-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterProjection
public import Landau.ClusterPair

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

theorem pair_lower (hk : 5 ≤ k) (hr : 100 ≤ R) (he : 0 < ε) (α : ℝ)
    (v w : V) (hv : ‖v‖ ≤ 2*R) :
    -(64 * upper k) * (R^(2*k-2) + ‖w‖^(2*k-2)) * singular α ε v w ≤
      changeQ α ε k v w := by
  have hR : 0 ≤ R := by linarith
  have hmax : 100 ≤ max R ‖w‖ := hr.trans (le_max_left _ _)
  have hv' : ‖v‖ ≤ 2 * max R ‖w‖ :=
    hv.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
  have hw' : ‖w‖ ≤ 2 * max R ‖w‖ := by
    linarith only [le_max_right R ‖w‖, norm_nonneg w]
  have hpow : (max R ‖w‖)^(2*k-2) ≤ R^(2*k-2) + ‖w‖^(2*k-2) := by
    rcases le_total ‖w‖ R with h | h
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg w) _)
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (Real.rpow_nonneg hR _)
  have hs : 0 ≤ singular α ε v w := by
    unfold singular
    exact Real.rpow_nonneg (add_nonneg (sq_nonneg _) he.le) _
  have hc : -(64 * upper k) ≤ 0 :=
    neg_nonpos.mpr (mul_nonneg (by norm_num) (positive_constants hk).2.le)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonpos_left hpow hc) hs).trans
    (mixed_loss hk hmax v w hv' hw' he α)

end Cluster

end Landau
