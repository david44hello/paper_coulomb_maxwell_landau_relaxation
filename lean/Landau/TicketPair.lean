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

theorem pair_sevens (i j : Idx n) (h : i ≠ j) :
    (((sevens n).filter (fun S => i ∈ S ∧ j ∈ S)).card : ℝ) ≤ Count n ^ 5 := by
  have recover (S : Finset (Idx n)) (hi : i ∈ S) (hj : j ∈ S) :
      insert i (insert j ((S.erase i).erase j)) = S := by
    have hj' : j ∈ S.erase i := Finset.mem_erase.mpr ⟨h.symm, hj⟩
    rw [Finset.insert_erase hj', Finset.insert_erase hi]
  have hcard :
      ((sevens n).filter (fun S => i ∈ S ∧ j ∈ S)).card ≤ (n + 2) ^ 5 := by
    unfold sevens
    calc
      _ ≤ ((Finset.univ : Finset (Idx n)).powersetCard 5).card := by
        refine Finset.card_le_card_of_injOn
          (fun S : Finset (Idx n) => (S.erase i).erase j) ?_ ?_
        · intro S hS
          obtain ⟨hseven, hi, hj⟩ := Finset.mem_filter.mp hS
          have hs : S.card = 7 := (Finset.mem_powersetCard.mp hseven).2
          have hj' : j ∈ S.erase i := Finset.mem_erase.mpr ⟨h.symm, hj⟩
          refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
          rw [Finset.card_erase_of_mem hj', Finset.card_erase_of_mem hi, hs]
        · intro S hS T hT heq
          obtain ⟨_, hiS, hjS⟩ := Finset.mem_filter.mp hS
          obtain ⟨_, hiT, hjT⟩ := Finset.mem_filter.mp hT
          change (S.erase i).erase j = (T.erase i).erase j at heq
          calc
            S = insert i (insert j ((S.erase i).erase j)) := (recover S hiS hjS).symm
            _ = insert i (insert j ((T.erase i).erase j)) := by rw [heq]
            _ = T := recover T hiT hjT
      _ ≤ (n + 2) ^ 5 := by
        simp only [Finset.card_powersetCard, Finset.card_univ, Idx, Fintype.card_fin]
        apply Nat.choose_le_pow
  unfold Count
  exact_mod_cast hcard

end Peel

end Landau
