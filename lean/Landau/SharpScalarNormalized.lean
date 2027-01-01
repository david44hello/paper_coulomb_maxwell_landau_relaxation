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

theorem row_bound (hn : 100 ≤ N) {Z a X B : ℝ} (hz : 0 < Z)
    (ha : a ≤ 20 * exp 20 * Z) (hx : 0 ≤ X)
    (hb : B ≤ 192 * X * N * (3 * N) * a) :
    1/2 * (Z⁻¹ * (2 / (N * (N-1)) * (2 * B))) ≤ 50000 * exp 20 * X := by
  have hN : 0 < N := by linarith only [hn]
  have hm : 0 < N - 1 := by linarith only [hn]
  have hr : N / (N - 1) ≤ 2 := by
    apply (div_le_iff₀ hm).2
    linarith only [hn]
  have hB : B ≤ 192 * X * N * (3 * N) * (20 * exp 20 * Z) :=
    hb.trans (mul_le_mul_of_nonneg_left ha (by positivity))
  calc
    1/2 * (Z⁻¹ * (2 / (N * (N-1)) * (2 * B)))
        ≤ 1/2 * (Z⁻¹ * (2 / (N * (N-1)) *
            (2 * (192 * X * N * (3 * N) * (20 * exp 20 * Z))))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hB (by positivity)
    _ = (23040 * exp 20 * X) * (N / (N - 1)) := by
          field_simp <;> ring
    _ ≤ (23040 * exp 20 * X) * 2 :=
          mul_le_mul_of_nonneg_left hr (by positivity)
    _ ≤ 50000 * exp 20 * X := by
          have hp : 0 ≤ exp 20 * X := mul_nonneg (Real.exp_pos _).le hx
          linarith only [hp]

end Sharp

end Landau
