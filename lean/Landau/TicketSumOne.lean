-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.TicketSingle

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Peel

variable {n : ℕ} {B K L γ : ℝ} {f : Gas n → ℝ} {v : Gas n} {A : Finset (Idx n)}

variable {k : ℕ} {r : Frame A k}
variable {ν : Measure (Data A)}
variable {u : Field n} {ψ : ℝ → ℝ}

theorem count_single (g : Idx n → ℝ) (hg : ∀ i, 0 ≤ g i) :
    (∑ S ∈ sevens n, ∑ i ∈ S, g i) ≤ Count n ^ 6 * ∑ i, g i := by
  calc
    (∑ S ∈ sevens n, ∑ i ∈ S, g i) =
        ∑ S ∈ sevens n, ∑ i : Idx n, if i ∈ S then g i else 0 := by
      apply Finset.sum_congr rfl
      intro S _
      have hS : (Finset.univ : Finset (Idx n)).filter (fun i => i ∈ S) = S := by
        ext i
        simp
      rw [← Finset.sum_filter, hS]
    _ = ∑ i : Idx n, ∑ S ∈ sevens n, if i ∈ S then g i else 0 := by
      rw [Finset.sum_comm]
    _ ≤ Count n ^ 6 * ∑ i, g i := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (single_sevens i) (hg i)

end Peel

end Landau
