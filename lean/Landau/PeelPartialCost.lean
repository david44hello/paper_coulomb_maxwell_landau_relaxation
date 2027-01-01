-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.PeelPartial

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

theorem partial_cost (hc : MarkCut L ψ) (hl : 48 ≤ L) (x : Gas n) :
    (∑ A : Finset (Idx n), ∑ i ∈ Aᶜ, partialWeight ψ A i x *
      (if L < ‖x i‖^2 then ‖x i‖^2 else 0)) = markTail L x := by
  have hcompl (S : Finset (Idx n)) :
      Sᶜ = Finset.univ.filter (fun i => i ∉ S) := by
    ext i
    simp
  simp_rw [hcompl, Finset.sum_filter]
  rw [Finset.sum_comm]
  unfold markTail
  refine Finset.sum_congr rfl ?_
  intro i _
  calc
    _ = (∑ A : Finset (Idx n), if i ∈ A then 0 else partialWeight ψ A i x) *
        (if L < ‖x i‖^2 then ‖x i‖^2 else 0) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro S _
      by_cases hi : i ∈ S <;> simp [hi]
    _ = _ := by rw [partial_total hc i x, one_mul]

end Peel

end Landau
