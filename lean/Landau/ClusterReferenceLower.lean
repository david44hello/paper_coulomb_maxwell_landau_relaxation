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

theorem single_lower {N r : ℝ} (hn : 6 ≤ N) (hr : 0 ≤ r) (hu : r ≤ 1) :
    r + r/(N-1) < 3*N ∧
    -2 ≤ (3*(N-1)-5)/2 * log (1 - (r + r/(N-1))/(3*N)) := by
  have hd : 0 < N - 1 := by linarith
  have hN : 0 < 3 * N := by linarith
  have hq : r / (N - 1) ≤ 1 := by
    rw [div_le_iff₀ hd]
    linarith
  have he : r + r / (N - 1) ≤ 2 := by linarith
  refine ⟨by linarith, ?_⟩
  let z : ℝ := (r + r / (N - 1)) / (3 * N)
  have hz : 0 ≤ z :=
    div_nonneg (add_nonneg hr (div_nonneg hr hd.le)) hN.le
  have hzhalf : z ≤ 1 / 2 := by
    unfold z
    rw [div_le_iff₀ hN]
    linarith
  have hx : 0 < 1 - z := by linarith
  have hi : (1 - z)⁻¹ ≤ 1 + 2 * z := by
    rw [inv_eq_one_div, div_le_iff₀ hx]
    nlinarith [mul_nonneg hz (sub_nonneg.mpr hzhalf)]
  have hlog : -(2 * z) ≤ log (1 - z) := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
    rw [Real.log_inv] at h
    linarith only [h, hi]
  have hzeq : 3 * N * z = r + r / (N - 1) := by
    unfold z
    rw [mul_comm (3 * N), div_mul_cancel₀ _ hN.ne']
  calc
    -2 ≤ -(3 * N * z) := by
      rw [hzeq]
      linarith
    _ = (3 * N / 2) * (-(2 * z)) := by ring
    _ ≤ (3 * (N - 1) - 5) / 2 * (-(2 * z)) := by
      apply mul_le_mul_of_nonpos_right
      · linarith
      · linarith
    _ ≤ (3 * (N - 1) - 5) / 2 * log (1 - z) := by
      exact mul_le_mul_of_nonneg_left hlog (by linarith)

end Cluster

end Landau
