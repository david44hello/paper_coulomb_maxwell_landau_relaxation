-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SoftTerms
public import Landau.SoftNear
public import Landau.SoftIndices

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Soft

variable {n : ℕ} {k α σ Λ ε γ : ℝ} {φ : ℝ → ℝ}

theorem split_linear (ha : 0 < α) (ha' : α ≤ 1) (hk : 2 ≤ k) (hl : k ≤ kLinear α) :
    ∃ σ Λ C : ℝ, 0 < Λ ∧ 0 < C ∧
      ∀ φ, testPower k φ → ∀ ε ∈ Ioc (0:ℝ) 1, ∀ n, 2 ≤ n → ∀ x ∈ shell n,
      totalQ (farQ (-2-α) ε σ Λ φ) x ≤ C ∧
      totalQ (nearQ (-2-α) ε σ Λ φ) x ≤ C * levelMoment k x := by
  let s : ℝ := (2-α)/α
  have hindices : 0 < s ∧ 2*k-2 - s*(1-α/2) ≤ k+1 ∧
      midPower k α s = ratePower k α :=
    linear_indices ha ha' hk hl
  obtain ⟨hs, hsNear, hmid⟩ := hindices
  obtain ⟨A, c, hA, hc, hsep⟩ := separated_total ha ha' hk
  obtain ⟨D, hD, hmiddle⟩ := middle_total ha ha' hk hs
  obtain ⟨B, hB, hnear⟩ := near_total ha ha' hk hsNear
  let L : ℝ := (D/c)^(1/α)
  have hL : 0 < L := Real.rpow_pos_of_pos (div_pos hD hc) _
  have hpow : L ^ α = D / c := by
    dsimp only [L]
    rw [← Real.rpow_mul (div_pos hD hc).le, one_div,
      inv_mul_cancel₀ ha.ne', Real.rpow_one]
  have hcancel : D * L^(-α) = c := by
    rw [Real.rpow_neg hL.le, hpow, inv_div, ← mul_div_assoc]
    exact (div_eq_iff hD.ne').2 (mul_comm D c)
  have hB' : 0 < B * L^(2-α) :=
    mul_pos hB (Real.rpow_pos_of_pos hL _)
  refine ⟨s, L, A + B * L^(2-α), hL, add_pos hA hB', ?_⟩
  intro φ hφ ε hε n hn x hx
  constructor
  · have hfar := hmiddle φ hφ ε hε.1 L hL n x hx
    have hseparated := hsep φ hφ ε hε n hn x hx
    rw [hmid, hcancel] at hfar
    calc
      totalQ (farQ (-2-α) ε s L φ) x
          ≤ totalQ (separatedQ (-2-α) ε φ) x +
              c * levelMoment (ratePower k α) x := hfar
      _ ≤ (A - c * levelMoment (ratePower k α) x) +
              c * levelMoment (ratePower k α) x :=
            add_le_add hseparated le_rfl
      _ = A := sub_add_cancel _ _
      _ ≤ A + B * L^(2-α) := le_add_of_nonneg_right hB'.le
  · have hmom : 0 ≤ levelMoment k x := by
      unfold levelMoment
      apply div_nonneg
      · apply Finset.sum_nonneg
        intro i _
        apply Real.rpow_nonneg
        unfold weight
        positivity
      · unfold Count
        positivity
    exact (hnear φ hφ ε hε.1 L hL n x hx).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA.le) hmom)

end Soft

end Landau
