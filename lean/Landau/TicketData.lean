-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.PeelRewards
public import Landau.MarkCoins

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

theorem ticket_sum (hc : MarkCut L ψ) (S : Finset (Idx n)) (i : Idx n) (x : Gas n) :
    (∑ A, ticket ψ S i x A) = 1 ∧ ∀ A, ticket ψ S i x A ∈ Icc (0:ℝ) 1 := by
  have hp : ∀ j, fixedCoin ψ S i x j ∈ Icc (0:ℝ) 1 := by
    intro j
    unfold fixedCoin
    by_cases hji : j = i
    · simp [hji]
    by_cases hj : j ∈ S
    · simp [hji, hj]
    rw [if_neg hji, if_neg hj]
    obtain ⟨ha, hb⟩ := hc.between (‖x j‖^2)
    refine ⟨sq_nonneg _, ?_⟩
    rw [sq]
    exact (mul_le_of_le_one_right ha hb).trans hb
  let e : Finset (Idx n) ≃ (Idx n → Bool) :=
    { toFun := fun J j => if j ∈ J then false else true
      invFun := fun s => Finset.univ.filter (fun j => s j = false)
      left_inv := by
        intro J
        ext j
        by_cases hj : j ∈ J <;> simp [hj]
      right_inv := by
        intro s
        funext j
        cases hj : s j <;> simp [hj] }
  have he (J : Finset (Idx n)) (j : Idx n) :
      e J j = (if j ∈ J then false else true) := rfl
  have hsum : (∑ J, ticket ψ S i x J) = 1 := by
    calc
      (∑ J, ticket ψ S i x J) =
          ∑ s : Idx n → Bool, ∏ j,
            if s j then fixedCoin ψ S i x j else 1 - fixedCoin ψ S i x j := by
        refine Fintype.sum_equiv e _ _ ?_
        intro J
        unfold ticket
        refine Finset.prod_congr rfl ?_
        intro j _
        by_cases hj : j ∈ J <;> simp [he, hj]
      _ = 1 := (coin_entropy (fixedCoin ψ S i x) hp).1
  have hnonneg (J : Finset (Idx n)) : 0 ≤ ticket ψ S i x J := by
    unfold ticket
    refine Finset.prod_nonneg ?_
    intro j _
    split
    · exact sub_nonneg.mpr (hp j).2
    · exact (hp j).1
  refine ⟨hsum, fun J => ⟨hnonneg J, ?_⟩⟩
  calc
    ticket ψ S i x J ≤ ∑ D, ticket ψ S i x D :=
      Finset.single_le_sum (f := ticket ψ S i x)
        (fun D _ => hnonneg D) (Finset.mem_univ J)
    _ = 1 := hsum

end Peel

end Landau
