-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.TicketRequest
public import Landau.TicketBound

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

namespace Peel

open scoped ContDiff
variable {n : ℕ} {B K L γ : ℝ} {f : Gas n → ℝ} {v : Gas n} {A : Finset (Idx n)}

variable {k : ℕ} {r : Frame A k}
variable {ν : Measure (Data A)}
variable {u : Field n} {ψ : ℝ → ℝ} {p : Family n}


theorem request_bill (hc : MarkCut L ψ) (hl : 48 ≤ L) (p : Family n) (u : Field n)
    (x : Gas n) (S : Finset (Idx n)) (i : Idx n) (hs : x ∈ special L S i) :
    request ψ p u i x ≤ bill L ψ p u S i x := by
  unfold request bill reward voucher
  rw [Set.indicator_of_mem hs,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro J _
  have h := score_nonnegative (p J) i x
  have ht := ((ticket_sum hc S i x).2 J).1
  by_cases hi : i ∈ J
  · rw [ite_eq_left hi, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ h
    by_cases ha : x ∈ admissible J
    · rw [bulk,sector,Set.indicator_of_mem ha]
      exact mul_le_mul_of_nonneg_left (ticket_dom hc hl hi hs) (sq_nonneg _)
    rw [bulk,sector,Set.indicator_of_notMem ha]
    exact mul_nonneg (sq_nonneg _) ht
  rw [ite_eq_right hi]
  exact mul_nonneg (sq_nonneg _) (mul_nonneg ht h)

theorem all_requests (hc : MarkCut L ψ) (hl : 48 ≤ L) (hn : 10 ≤ n)
    (hu : Continuous u) (x : Gas n) (hx : x ∈ shell n) :
    Count n ^ 6 * (∑ J, bulk u ψ J x * total J (p J) x) ≤
      3000000 * ∑ S ∈ sevens n, ∑ i ∈ S, bill L ψ p u S i x :=
  selected_request hc hl hn hu x hx (fun S i _ => request_bill hc hl p u x S i)

end Peel

end Landau
