-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.TicketPair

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

theorem count_pair (g : Idx n → Idx n → ℝ) (hg : ∀ i j, 0 ≤ g i j)
    (hz : ∀ i, g i i = 0) :
    (∑ S ∈ sevens n, ∑ i ∈ S, ∑ j ∈ S, g i j) ≤ Count n ^ 5 * ∑ i, ∑ j, g i j := by
  have hS (S : Finset (Idx n)) :
      (∑ i ∈ S, ∑ j ∈ S, g i j) =
        ∑ i : Idx n, ∑ j : Idx n, if i ∈ S ∧ j ∈ S then g i j else 0 := by
    have hf : (Finset.univ.filter (fun i : Idx n => i ∈ S)) = S := by
      ext i
      simp
    have hext (a : Idx n → ℝ) :
        (∑ i ∈ S, a i) = ∑ i, if i ∈ S then a i else 0 := by
      rw [← Finset.sum_filter, hf]
    rw [hext]
    refine Finset.sum_congr rfl ?_
    intro i _
    by_cases hi : i ∈ S
    · simp only [hi, if_true, true_and]
      exact hext (g i)
    · simp [hi]
  calc
    (∑ S ∈ sevens n, ∑ i ∈ S, ∑ j ∈ S, g i j) =
        ∑ S ∈ sevens n, ∑ i : Idx n, ∑ j : Idx n,
          if i ∈ S ∧ j ∈ S then g i j else 0 :=
      Finset.sum_congr rfl fun S _ => hS S
    _ = ∑ i : Idx n, ∑ S ∈ sevens n, ∑ j : Idx n,
          if i ∈ S ∧ j ∈ S then g i j else 0 :=
      Finset.sum_comm
    _ ≤ Count n ^ 5 * ∑ i, ∑ j, g i j := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum ?_
      intro i _
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum ?_
      intro j _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      by_cases hij : i = j
      · subst j
        simp [hz]
      · exact mul_le_mul_of_nonneg_right (pair_sevens i j hij) (hg i j)

end Peel

end Landau
