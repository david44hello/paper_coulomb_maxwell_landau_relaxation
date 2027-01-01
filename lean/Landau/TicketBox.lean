-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.TicketData
public import Landau.TicketMeasure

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

theorem reward_box (hc : MarkCut L ψ) {p : Family n} (hp : ∀ J, Factor J (p J))
    (S : Finset (Idx n)) (i : Idx n) :
    ∃ M, Boxed (reward L ψ p S i) M := by
  classical
  choose M hM using fun J => (hp J).score_box
  have hsum (t : Finset (Finset (Idx n))) :
      Measurable (fun x : Gas n =>
        ∑ J ∈ t, ticket ψ S i x J * score (p J) i x) := by
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact measurable_const
    | @insert J t hJ ih =>
      simp only [Finset.sum_insert hJ]
      exact ((ticket_measure hc S i J).mul (hM J i).meas).add ih
  have hv : Measurable (voucher ψ p S i) := hsum Finset.univ
  refine ⟨∑ J, max (M J) 0, ?_, ?_⟩
  · exact hv.indicator (special_measure L S i)
  · intro x
    unfold reward
    by_cases hx : x ∈ special L S i
    · rw [Set.indicator_of_mem hx]
      unfold voucher
      have ht := (ticket_sum hc S i x).2
      constructor
      · exact Finset.sum_nonneg fun J _ =>
          mul_nonneg (ht J).1 ((hM J i).bound x).1
      · apply Finset.sum_le_sum
        intro J _
        have hs := (hM J i).bound x
        calc
          ticket ψ S i x J * score (p J) i x
              ≤ 1 * score (p J) i x :=
            mul_le_mul_of_nonneg_right (ht J).2 hs.1
          _ = score (p J) i x := one_mul _
          _ ≤ M J := hs.2
          _ ≤ max (M J) 0 := le_max_left _ _
    · rw [Set.indicator_of_notMem hx]
      exact ⟨le_rfl, Finset.sum_nonneg fun J _ => le_max_right (M J) 0⟩

end Peel

end Landau
