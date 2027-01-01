-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SoftTerms

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Soft

variable {n : ℕ} {k α σ Λ ε γ : ℝ} {φ : ℝ → ℝ}

variable {b B A : ℝ}

lemma total_paid (γ ε σ Λ b : ℝ) (φ : ℝ → ℝ) (x : Gas n) :
    totalQ (paid γ ε σ Λ b φ) x =
      totalQ (farQ γ ε σ Λ φ) x + b⁻¹ * totalQ (nearQ γ ε σ Λ φ) x := by
  simp only [totalQ,paid,Finset.sum_add_distrib,← Finset.mul_sum,add_div,mul_div_assoc]

lemma level_nonneg (k : ℝ) (x : Gas n) : 0 ≤ levelMoment k x := by
  refine div_nonneg (Finset.sum_nonneg fun i _ => ?_) (by unfold Count; positivity)
  unfold weight
  positivity

lemma level_radial (hφ : testPower k φ) (x : Gas n) :
    levelMoment k x = radial φ x := by
  unfold levelMoment radial
  congr 1
  exact Finset.sum_congr rfl (fun i _ => (hφ.2.2 _ (sq_nonneg _)).symm)

lemma scalar_price {T C M D E : ℝ} (ht : 0 < T) (hc : 0 < C)
    (hd : D ≤ C) (he : E ≤ C * M) :
    D + (2*C*T)⁻¹ * E ≤ C + (2*T)⁻¹ * M := by
  refine add_le_add hd ((mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (2*C*T)⁻¹)).trans_eq ?_)
  field_simp

lemma critical_price {T C M D E R q : ℝ} (ht : 0 < T) (hc : 0 < C)
    (hl : 0 < Λ) (hM : 0 ≤ M)
    (hd : D ≤ C + C * Λ^(-α) * (4*R^(q-1) + R^(q-k)*M))
    (he : E ≤ C * Λ^(2-α) * M)
    (hr : C * Λ^(-α) * R^(q-k) * T ≤ 1/4) :
    D + (4*C*Λ^(2-α)*T)⁻¹ * E ≤ C + 4*C*Λ^(-α)*R^(q-1) + (2*T)⁻¹ * M := by
  have h1 : (4*C*Λ^(2-α)*T)⁻¹ * E ≤ 1/(4*T) * M := by
    refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (4*C*Λ^(2-α)*T)⁻¹)).trans_eq ?_
    field_simp
  have h2 : C * Λ^(-α) * R^(q-k) ≤ 1/(4*T) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [hr]
  have h3 : (2*T)⁻¹ = 2 * (1/(4*T)) := by field_simp; norm_num
  rw [h3]
  linarith only [hd,h1,mul_le_mul_of_nonneg_right h2 hM]

lemma factor_half {T : ℝ} (ht : 0 < T) : (2*T)⁻¹ * T ≤ 1/2 := by
  exact le_of_eq (by field_simp)

end Soft

end Landau
