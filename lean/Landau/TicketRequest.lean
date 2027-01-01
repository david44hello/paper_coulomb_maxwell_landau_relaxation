-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.TicketSelect
public import Landau.TicketData
public import Landau.PeelBulk
public import Landau.MarkSupport
public import Landau.MarkPartners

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


def request (ψ : ℝ → ℝ) (p : Family n) (u : Field n) (i : Idx n) (x : Gas n) :=
  ∑ J : Finset (Idx n), if i ∈ J then bulk u ψ J x * score (p J) i x else 0

lemma score_nonnegative (q : Idx n → Field n) (i : Idx n) (x : Gas n) : 0 ≤ score q i x :=
  Real.log_nonneg (le_max_left ..)

lemma request_nonneg (hc : MarkCut L ψ) (hu : Continuous u) (i : Idx n) (x : Gas n) :
    0 ≤ request ψ p u i x := by
  refine Finset.sum_nonneg fun J _ => ?_
  split
  · exact mul_nonneg ((bulk_data hc hu J).2.2 x).1 (score_nonnegative ..)
  · exact le_rfl

lemma request_inactive (hc : MarkCut L ψ) (i : Idx n) {x : Gas n} (hi : ‖x i‖ ^ 2 ≤ L) :
    request ψ p u i x = 0 := by
  refine Finset.sum_eq_zero fun J _ => ?_
  split
  next hij =>
    have hz : maskWeight (fun s => ψ s ^ 2) J x = 0 := by
      by_contra h
      exact (mark_support hc x J h).1 i hij |>.not_ge hi
    by_cases ha : x ∈ admissible J <;> simp [bulk,sector,ha,hz]
  · rfl

lemma voucher_nonneg (hc : MarkCut L ψ) (S : Finset (Idx n)) (i : Idx n) (x : Gas n) :
    0 ≤ voucher ψ p S i x :=
  Finset.sum_nonneg fun J _ =>
    mul_nonneg ((ticket_sum hc S i x).2 J).1 (score_nonnegative ..)

lemma bill_nonneg (hc : MarkCut L ψ) (S : Finset (Idx n)) (i : Idx n) (x : Gas n) :
    0 ≤ bill L ψ p u S i x :=
  mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun y _ => voucher_nonneg hc S i y) x)

lemma request_total (ψ : ℝ → ℝ) (p : Family n) (u : Field n) (x : Gas n) :
    (∑ J, bulk u ψ J x * total J (p J) x) = ∑ i, request ψ p u i x := by
  unfold request total
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Idx n)))]
  apply Finset.sum_congr rfl
  intro J _
  rw [Finset.mul_sum, ← Finset.sum_filter]
  simp

lemma selected_request (hc : MarkCut L ψ) (hl : 48 ≤ L) (hn : 10 ≤ n)
    (hu : Continuous u) (x : Gas n) (hx : x ∈ shell n)
    (hdom : ∀ S, ∀ i ∈ S, x ∈ special L S i → request ψ p u i x ≤ bill L ψ p u S i x) :
    Count n ^ 6 * (∑ J, bulk u ψ J x * total J (p J) x) ≤
      3000000 * ∑ S ∈ sevens n, ∑ i ∈ S, bill L ψ p u S i x := by
  have eq (S : Finset (Idx n)) :
      (∑ i ∈ S, bill L ψ p u S i x) =
        ∑ i, if i ∈ S then bill L ψ p u S i x else 0 := by
    rw [← Finset.sum_filter]
    simp
  simp_rw [eq]
  rw [request_total,Finset.sum_comm (s := sevens n),Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : L < ‖x i‖^2
  · refine (mul_le_mul_of_nonneg_right (many_partners hn hl x hx)
      (request_nonneg hc hu i x)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (ticket_select hl hi (fun S => bill_nonneg hc S i x) (fun S => hdom S i)) (by norm_num)
  rw [request_inactive hc i (le_of_not_gt hi),mul_zero]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun S _ => ?_)
  split
  · exact bill_nonneg hc S i x
  · exact le_rfl

end Peel

end Landau
