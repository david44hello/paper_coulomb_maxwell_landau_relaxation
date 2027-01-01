-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SoftTerms
public import Landau.SoftNear
public import Landau.SoftIndices
public import Landau.SoftInterpolate

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Soft

variable {n : ℕ} {k α σ Λ ε γ : ℝ} {φ : ℝ → ℝ}

private lemma split_level_nonneg (s : ℝ) (x : Gas n) :
    0 ≤ levelMoment s x := by
  unfold levelMoment
  apply div_nonneg
  · refine Finset.sum_nonneg fun i _ => Real.rpow_nonneg ?_ _
    unfold weight
    positivity
  · unfold Count
    positivity

theorem split_critical (ha : 0 < α) (ha' : α ≤ 1) (hk : kLinear α < k) (hl : k ≤ kStar α) :
    ∃ σ q C : ℝ, 0 < C ∧ 1 ≤ q ∧ q ≤ k ∧
      k-1 + (k-q)*(2-α)/α = 4/α ∧
      ∀ φ, testPower k φ → ∀ ε ∈ Ioc (0:ℝ) 1, ∀ Λ R : ℝ, 0 < Λ → 0 < R →
      ∀ n, 2 ≤ n → ∀ x ∈ shell n,
      totalQ (farQ (-2-α) ε σ Λ φ) x ≤ C +
        C * Λ^(-α) * (4*R^(q-1) + R^(q-k)*levelMoment k x) ∧
      totalQ (nearQ (-2-α) ε σ Λ φ) x ≤ C * Λ^(2-α) * levelMoment k x := by
  let s : ℝ := 2*(k-3)/(2-α)
  let q : ℝ := midPower k α s
  have hidx : 2 ≤ k ∧ 0 < s ∧ 2*k-2 - s*(1-α/2) ≤ k+1 ∧
      1 ≤ q ∧ q ≤ k ∧ k-1 + (k-q)*(2-α)/α = 4/α :=
    critical_indices ha ha' hk hl
  obtain ⟨hk2, hs, hs', hq, hq', heq⟩ := hidx
  obtain ⟨A, c, hA, hc, hsep⟩ := separated_total ha ha' hk2
  obtain ⟨M, _, hmid⟩ := middle_total ha ha' hk2 hs
  obtain ⟨N, _, hnear⟩ := near_total ha ha' hk2 hs'
  let C : ℝ := max A (max M N)
  have hAC : A ≤ C := le_max_left _ _
  have hMC : M ≤ C :=
    le_trans (le_max_left M N) (le_max_right A (max M N))
  have hNC : N ≤ C :=
    le_trans (le_max_right M N) (le_max_right A (max M N))
  have hC : 0 < C := lt_of_lt_of_le hA hAC
  refine ⟨s, q, C, hC, hq, hq', heq, ?_⟩
  intro ψ hψ e he L R hL hR m hm x hx
  constructor
  · have hseparated : totalQ (separatedQ (-2-α) e ψ) x ≤ C := by
      calc
        totalQ (separatedQ (-2-α) e ψ) x
            ≤ A - c * levelMoment (ratePower k α) x :=
          hsep ψ hψ e he m hm x hx
        _ ≤ A := sub_le_self _ (mul_nonneg hc.le (split_level_nonneg _ x))
        _ ≤ C := hAC
    have hmoment : levelMoment q x ≤
        4*R^(q-1) + R^(q-k)*levelMoment k x :=
      moment_level_upper hq hq' hR x hx
    refine (hmid ψ hψ e he.1 L hL m x hx).trans ?_
    refine add_le_add hseparated ?_
    exact mul_le_mul
      (mul_le_mul_of_nonneg_right hMC (Real.rpow_nonneg hL.le _))
      hmoment
      (split_level_nonneg q x)
      (mul_nonneg hC.le (Real.rpow_nonneg hL.le _))
  · refine (hnear ψ hψ e he.1 L hL m x hx).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hNC (Real.rpow_nonneg hL.le _))
      (split_level_nonneg k x)

end Soft

end Landau
