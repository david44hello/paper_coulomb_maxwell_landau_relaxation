-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Regularization

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem gaussian_last {n : ℕ} {γ : ℝ} (hγ : -2 ≤ γ) (x : Gas n) :
    1 - aStar / (10*Count n) *
      (∑ i, if 1 / (2*aStar) ≤ ‖x i‖^2 then ‖x i‖^(2+γ) * exp (aStar*‖x i‖^2) else 0)
    ≤ 2 - aStar / 10 * expWeight 2 aStar x := by
  have hc : 0 < Count n := by
    unfold Count
    positivity
  have hhalf : exp (1 / 2 : ℝ) ≤ 2 := by
    have hm := mul_le_mul_of_nonneg_right
      (Real.add_one_le_exp (-(1 / 2 : ℝ))) (Real.exp_pos (1 / 2)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hm
    linarith
  let f : Idx n → ℝ := fun i =>
    if 1 / (2*aStar) ≤ ‖x i‖^2 then
      ‖x i‖^(2+γ) * exp (aStar*‖x i‖^2)
    else 0
  have hpoint (i : Idx n) :
      exp (aStar * ‖x i‖^2) ≤ 2 + f i := by
    by_cases hi : 1 / (2*aStar) ≤ ‖x i‖^2
    · simp only [f, if_pos hi]
      have hn : 1 ≤ ‖x i‖ := by
        norm_num [aStar] at hi
        nlinarith [norm_nonneg (x i)]
      have hp : 1 ≤ ‖x i‖ ^ (2 + γ) :=
        Real.one_le_rpow hn (by linarith)
      have hm := mul_le_mul_of_nonneg_right hp
        (Real.exp_pos (aStar * ‖x i‖^2)).le
      rw [one_mul] at hm
      linarith
    · simp only [f, if_neg hi, add_zero]
      apply le_trans _ hhalf
      apply Real.exp_le_exp.mpr
      norm_num [aStar] at hi ⊢
      linarith
  have hsum :
      (∑ i, exp (aStar * ‖x i‖^2)) ≤ 2 * Count n + ∑ i, f i := by
    calc
      _ ≤ ∑ i, (2 + f i) := Finset.sum_le_sum (fun i _ => hpoint i)
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Idx, Fintype.card_fin, nsmul_eq_mul,
          Count, mul_comm]
  have hw : expWeight 2 aStar x ≤ 2 + (∑ i, f i) / Count n := by
    unfold expWeight
    simp only [Real.rpow_two]
    rw [div_le_iff₀ hc, add_mul, div_mul_cancel₀ _ hc.ne']
    exact hsum
  have heq : aStar / (10 * Count n) * (∑ i, f i) =
      aStar / 10 * ((∑ i, f i) / Count n) := by
    field_simp <;> ring
  change 1 - aStar / (10 * Count n) * (∑ i, f i) ≤
    2 - aStar / 10 * expWeight 2 aStar x
  rw [heq]
  unfold aStar at hw ⊢
  linarith only [hw]

end Landau
