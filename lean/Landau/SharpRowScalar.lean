-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SharpDistance
public import Landau.ClusterCross

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Sharp

variable {n : ℕ} {γ L N R T : ℝ} {F u : Field n} {ψ : ℝ → ℝ}
open Cluster

private lemma row_cross_bound (v w : V) :
    ‖cross v w‖^2 ≤ ‖v‖^2 * ‖w‖^2 := by
  calc
    ‖cross v w‖^2 =
        ‖v‖^2 * ‖w‖^2 - ((‖v‖^2 + ‖w‖^2 - ‖v-w‖^2)/2)^2 := by
      rw [(pair_cross_bounds v w).1]
      ring
    _ ≤ ‖v‖^2 * ‖w‖^2 := sub_le_self _ (sq_nonneg _)

theorem rotation_estimate (hn : 100 ≤ Count n) (hγ : γ ≤ 0)
    {ε : ℝ} (he : 0 < ε) {x : Gas n} (hx : energy x = 3*Count n)
    (hb : x 0 ∈ band (Count n)) (j : Idx n) (hj : j ≠ 0) {q : ℝ} (hq : |q| ≤ 4) :
    (‖x 0 - x j‖^2 + ε)^(γ/2) * (4 * q^2 * ‖cross (x 0) (x j)‖^2) ≤
      192 * (1/16:ℝ)^(γ/2) * (Count n)^(γ/2) * Count n * ‖x j‖^2 := by
  have hN : 0 ≤ Count n := by linarith
  have h0 : ‖x 0‖^2 ≤ 3 * Count n := by
    rw [← hx]
    unfold energy
    exact Finset.single_le_sum (f := fun i : Idx n => ‖x i‖^2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ (0 : Idx n))
  have hc : ‖cross (x 0) (x j)‖^2 ≤ 3 * Count n * ‖x j‖^2 :=
    (row_cross_bound (x 0) (x j)).trans
      (mul_le_mul_of_nonneg_right h0 (sq_nonneg _))
  have hq2 : q^2 ≤ (4:ℝ)^2 := by
    rw [← sq_abs q]
    exact pow_le_pow_left₀ (abs_nonneg q) hq 2
  have hw := separated_weight hγ x hx hb hj ε he
  calc
    (‖x 0 - x j‖^2 + ε)^(γ/2) * (4 * q^2 * ‖cross (x 0) (x j)‖^2) ≤
        ((1/16:ℝ)^(γ/2) * (Count n)^(γ/2)) *
          (4 * (4:ℝ)^2 * (3 * Count n * ‖x j‖^2)) := by
      exact mul_le_mul hw
        (mul_le_mul (mul_le_mul_of_nonneg_left hq2 (by norm_num)) hc
          (sq_nonneg _) (by norm_num))
        (by positivity) (by positivity)
    _ = 192 * (1/16:ℝ)^(γ/2) * (Count n)^(γ/2) * Count n * ‖x j‖^2 := by
      ring

end Sharp

end Landau
