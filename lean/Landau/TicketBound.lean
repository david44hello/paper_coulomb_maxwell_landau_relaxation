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

private lemma ticket_prod_mono {ι : Type} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ j, 0 ≤ a j) (hab : ∀ j, a j ≤ b j) :
    (∏ j ∈ s, a j) ≤ ∏ j ∈ s, b j := by
  classical
  suffices h : 0 ≤ (∏ j ∈ s, a j) ∧
      (∏ j ∈ s, a j) ≤ ∏ j ∈ s, b j from h.2
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    simp only [Finset.prod_insert hj]
    exact ⟨mul_nonneg (ha j) ih.1,
      mul_le_mul (hab j) ih.2 ih.1 ((ha j).trans (hab j))⟩

theorem ticket_dom (hc : MarkCut L ψ) (hl : 48 ≤ L)
    {x : Gas n} {i : Idx n} {S J : Finset (Idx n)} (hi : i ∈ J)
    (hx : x ∈ special L S i) :
    maskWeight (fun s => ψ s ^ 2) J x ≤ ticket ψ S i x J := by
  have hsq (j : Idx n) : ψ (‖x j‖ ^ 2) ^ 2 ≤ 1 := by
    obtain ⟨h₀, h₁⟩ := hc.between (‖x j‖ ^ 2)
    calc
      ψ (‖x j‖ ^ 2) ^ 2 = ψ (‖x j‖ ^ 2) * ψ (‖x j‖ ^ 2) := pow_two _
      _ ≤ 1 * 1 := mul_le_mul h₁ h₁ h₀ zero_le_one
      _ = 1 := one_mul _
  unfold maskWeight ticket
  apply ticket_prod_mono
  · intro j
    by_cases hj : j ∈ J
    · rw [if_pos hj]
      exact sub_nonneg.mpr (hsq j)
    · rw [if_neg hj]
      exact sq_nonneg _
  · intro j
    by_cases hji : j = i
    · subst j
      have hzero : fixedCoin ψ S i x i = 0 := by
        simp [fixedCoin]
      simp only [if_pos hi, hzero, sub_zero]
      exact sub_le_self (1 : ℝ) (sq_nonneg (ψ (‖x i‖ ^ 2)))
    · have heq : fixedCoin ψ S i x j = ψ (‖x j‖ ^ 2) ^ 2 := by
        unfold fixedCoin
        rw [if_neg hji]
        by_cases hj : j ∈ S
        · have hle : ‖x j‖ ^ 2 ≤ L :=
            (hx.2 j hj hji).trans (by linarith only [hl])
          rw [if_pos hj, hc.one _ hle, one_pow]
        · rw [if_neg hj]
      simp only [heq, le_refl]

end Peel

end Landau
