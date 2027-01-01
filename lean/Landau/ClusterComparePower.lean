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

theorem slab_power_comp (hk : 5 ≤ k) (hr : 100 ≤ R) {v : V}
    (h : R/2 ≤ ‖v‖) (h' : ‖v‖ ≤ 2*R) :
    (1/4:ℝ)^(k-2) * R^(2*k-4) ≤ (‖v‖^2)^(k-2) ∧
    (‖v‖^2)^(k-2) ≤ (4:ℝ)^(k-2) * R^(2*k-4) := by
  have hR : 0 ≤ R := by linarith
  have he : 0 ≤ k - 2 := by linarith
  have hp : R ^ (2*k-4) = (R^2) ^ (k-2) := by
    rw [show 2*k-4 = (2:ℝ)*(k-2) by ring, Real.rpow_mul hR,
      Real.rpow_two]
  have hlo : (1/4:ℝ) * R^2 ≤ ‖v‖^2 := by
    calc
      (1/4:ℝ) * R^2 = (R/2)^2 := by ring
      _ ≤ ‖v‖^2 := pow_le_pow_left₀ (by positivity) h 2
  have hhi : ‖v‖^2 ≤ (4:ℝ) * R^2 := by
    calc
      ‖v‖^2 ≤ (2*R)^2 := pow_le_pow_left₀ (norm_nonneg v) h' 2
      _ = (4:ℝ) * R^2 := by ring
  rw [hp, ← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/4) (sq_nonneg R),
    ← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (sq_nonneg R)]
  exact ⟨Real.rpow_le_rpow (by positivity) hlo he,
    Real.rpow_le_rpow (sq_nonneg ‖v‖) hhi he⟩

end Cluster

end Landau
