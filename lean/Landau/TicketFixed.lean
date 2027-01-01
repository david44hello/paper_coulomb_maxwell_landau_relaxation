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

theorem ticket_frozen (r : Frame A k) (a : Data A) (i : Idx n) (ψ : ℝ → ℝ)
    (J : Finset (Idx n)) (x : Gas k) :
    ticket ψ Aᶜ i (fill r a x) J = ticket ψ Aᶜ i (fill r a 0) J := by
  unfold ticket
  apply Finset.prod_congr rfl
  intro j _
  have hcoin : fixedCoin ψ Aᶜ i (fill r a x) j =
      fixedCoin ψ Aᶜ i (fill r a 0) j := by
    by_cases hj : j ∈ A
    · have he : fill r a x j = fill r a 0 j := by
        simp only [fill, dif_pos hj]
      unfold fixedCoin
      rw [he]
    · have hc : j ∈ Aᶜ := Finset.mem_compl.mpr hj
      simp only [fixedCoin, if_pos hc]
  rw [hcoin]

theorem ticket_live {S J : Finset (Idx n)} {i : Idx n} {x : Gas n}
    (ht : ticket ψ S i x J ≠ 0) :
    i ∈ J ∧ ∀ j ∈ J, j ≠ i → j ∉ S := by
  have hfactor (j : Idx n) :
      (if j ∈ J then 1 - fixedCoin ψ S i x j else fixedCoin ψ S i x j) ≠ 0 := by
    intro hz
    apply ht
    unfold ticket
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    exact hz
  constructor
  · by_contra hi
    exact hfactor i (by simp [hi, fixedCoin])
  · intro j hj hji hS
    exact hfactor j (by simp [hj, fixedCoin, hji, hS])

end Peel

end Landau
