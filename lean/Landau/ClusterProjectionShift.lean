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

theorem offset_bound (r : Frame A m) (hr : 100 ≤ R)
    (hc : (A.card:ℝ)*R ≤ Count m / 4) {x : Data A}
    (hx : ∀ j, ‖x j‖ ≤ 2*R) : ‖offset m x‖ ≤ 1 := by
  have hm : 0 < Count m := by
    unfold Count
    positivity
  have hs : ‖∑ j, x j‖ ≤ (A.card : ℝ) * (2 * R) := by
    calc
      ‖∑ j, x j‖ ≤ ∑ j, ‖x j‖ := norm_sum_le _ _
      _ ≤ ∑ _j : ↥A, 2 * R := Finset.sum_le_sum (fun j _ => hx j)
      _ = (A.card : ℝ) * (2 * R) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  rw [offset, norm_neg, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hm).le,
    mul_comm, ← div_eq_mul_inv, div_le_iff₀ hm, one_mul]
  linarith only [hs, hc, hm]

end Cluster

end Landau
