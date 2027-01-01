-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.PeelRewards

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

theorem ticket_select {x : Gas n} (hL : 48 ≤ L) {i : Idx n}
    (hi : L < ‖x i‖^2) {f : Finset (Idx n) → ℝ} (hf : ∀ S, 0 ≤ f S)
    {b : ℝ} (hb : ∀ S, i ∈ S → x ∈ special L S i → b ≤ f S) :
    (((Finset.univ.filter (fun j => ‖x j‖^2 ≤ L/4)).powersetCard 6).card : ℝ) * b ≤
      ∑ S ∈ sevens n, if i ∈ S then f S else 0 := by
  let slow : Finset (Idx n) := Finset.univ.filter (fun j => ‖x j‖^2 ≤ L/4)
  let T := slow.powersetCard 6
  let addI : Finset (Idx n) → Finset (Idx n) := fun S => insert i S
  let g : Finset (Idx n) → ℝ := fun S => if i ∈ S then f S else 0
  have hnot : i ∉ slow := by
    intro h
    have hsmall : ‖x i‖^2 ≤ L/4 := (Finset.mem_filter.mp h).2
    linarith only [hL, hi, hsmall]
  have hmiss : ∀ S ∈ T, i ∉ S := by
    intro S hS hiS
    exact hnot ((Finset.mem_powersetCard.mp hS).1 hiS)
  have hinj : Set.InjOn addI (↑T : Set (Finset (Idx n))) := by
    intro S hS R hR heq
    change insert i S = insert i R at heq
    have he := congrArg (fun U : Finset (Idx n) => U.erase i) heq
    simpa only [Finset.erase_insert (hmiss S hS),
      Finset.erase_insert (hmiss R hR)] using he
  have hsub : T.image addI ⊆ sevens n := by
    intro S hS
    obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hS
    apply Finset.mem_powersetCard.mpr
    refine ⟨Finset.subset_univ _, ?_⟩
    change (insert i R).card = 7
    rw [Finset.card_insert_of_notMem (hmiss R hR),
      (Finset.mem_powersetCard.mp hR).2]
  calc
    (T.card : ℝ) * b = ∑ _S ∈ T, b := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ S ∈ T, g (addI S) := by
      apply Finset.sum_le_sum
      intro S hS
      have hiS : i ∈ addI S := Finset.mem_insert_self _ _
      change b ≤ if i ∈ addI S then f (addI S) else 0
      rw [if_pos hiS]
      apply hb _ hiS
      refine ⟨hi, ?_⟩
      intro j hj hji
      have hjS : j ∈ S := (Finset.mem_insert.mp hj).resolve_left hji
      have hjslow : j ∈ slow := (Finset.mem_powersetCard.mp hS).1 hjS
      exact (Finset.mem_filter.mp hjslow).2
    _ = ∑ S ∈ T.image addI, g S := by
      rw [Finset.sum_image hinj]
    _ ≤ ∑ S ∈ sevens n, g S := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro S _ _
      dsimp only [g]
      split
      · exact hf S
      · exact le_rfl

end Peel

end Landau
