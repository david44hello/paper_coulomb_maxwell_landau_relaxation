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

theorem single_sevens (i : Idx n) :
    (((sevens n).filter (fun S => i ∈ S)).card : ℝ) ≤ Count n ^ 6 := by
  suffices h : ((sevens n).filter (fun S => i ∈ S)).card ≤ (n + 2) ^ 6 by
    unfold Count
    exact_mod_cast h
  calc
    _ ≤ ((Finset.univ : Finset (Idx n)).powersetCard 6).card := by
      refine Finset.card_le_card_of_injOn
        (fun S : Finset (Idx n) => S.erase i) ?_ ?_
      · intro S hS
        obtain ⟨hseven, hi⟩ := Finset.mem_filter.mp hS
        unfold sevens at hseven
        have hc : S.card = 7 := (Finset.mem_powersetCard.mp hseven).2
        refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
        rw [Finset.card_erase_of_mem hi, hc]
      · intro S hS T hT he
        have hiS : i ∈ S := (Finset.mem_filter.mp hS).2
        have hiT : i ∈ T := (Finset.mem_filter.mp hT).2
        change S.erase i = T.erase i at he
        calc
          S = insert i (S.erase i) := (Finset.insert_erase hiS).symm
          _ = insert i (T.erase i) := by rw [he]
          _ = T := Finset.insert_erase hiT
    _ = (n + 2).choose 6 := by
      simp only [Finset.card_powersetCard, Finset.card_univ, Idx, Fintype.card_fin]
    _ ≤ (n + 2) ^ 6 := by
      apply Nat.choose_le_pow

end Peel

end Landau
