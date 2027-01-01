-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.StepData

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

namespace TimeStep
variable {n : ℕ} {Q : Field n → ℝ≥0∞} {S : Flow n} {f g u v : Field n} {h t s : ℝ}
variable {A : ℝ → Field n → ℝ≥0∞} {U : ℝ → Flow n}

theorem grid (T h : ℝ) (ht : 0 < T) (hh : 0 < h) :
    ∃ m : ℕ, ∀ t ∈ Icc (0:ℝ) T, ∃ k : ℕ, k ≤ m ∧ k*h ≤ t ∧ t - k*h ≤ h := by
  refine ⟨Nat.floor (T / h), ?_⟩
  intro t hmem
  obtain ⟨ht0, htT⟩ := hmem
  refine ⟨Nat.floor (t / h), ?_, ?_, ?_⟩
  · exact Nat.floor_mono (div_le_div_of_nonneg_right htT hh.le)
  · exact (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg ht0 hh.le))
  · have hupper := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (t / h))
    rw [add_mul, one_mul] at hupper
    linarith only [hupper]

end TimeStep

end Landau
