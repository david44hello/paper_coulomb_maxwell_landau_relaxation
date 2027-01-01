-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BlockDiss

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

private lemma flux_temperature_bound {γ T : ℝ} (hγ : -4 ≤ γ) (hg : γ ≤ 0)
    (ht : T ∈ Icc (3/4:ℝ) (5/4)) :
    1 ≤ 4 * T ^ (γ / 2) := by
  have hT : 0 < T := by linarith [ht.1]
  have hb : (2 : ℝ) ^ (-(2 : ℝ)) ≤ T ^ (γ / 2) := by
    calc
      (2 : ℝ) ^ (-(2 : ℝ)) ≤ (2 : ℝ) ^ (γ / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ ≤ T ^ (γ / 2) :=
        Real.rpow_le_rpow_of_nonpos hT (by linarith [ht.2]) (by linarith)
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two] at hb
  norm_num at hb
  linarith

theorem flux_weight {γ T : ℝ} (hγ : -4 ≤ γ) (hg : γ ≤ 0)
    (ht : T ∈ Icc (3/4:ℝ) (5/4)) (x : V) :
    pairWeight γ x ≤ 4 * pairWeight γ (√T • x) := by
  by_cases hx : x = 0
  · subst x
    rw [smul_zero]
    calc
      pairWeight γ (0 : V) = 1 * pairWeight γ (0 : V) := (one_mul _).symm
      _ ≤ 4 * pairWeight γ (0 : V) := by gcongr <;> norm_num
  have hT : 0 < T := by linarith [ht.1]
  have hsq : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx) _
  have hs : ‖√T • x‖ ^ 2 = T * ‖x‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt hT.le]
  have hfour : ENNReal.ofReal (4 : ℝ) = 4 := by norm_num
  unfold pairWeight
  rw [hs, ENNReal.ofReal_rpow_of_pos hsq,
    ENNReal.ofReal_rpow_of_pos (mul_pos hT hsq),
    ← hfour, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.mul_rpow hT.le hsq.le, ← mul_assoc]
  exact le_mul_of_one_le_left (Real.rpow_nonneg hsq.le _)
    (flux_temperature_bound hγ hg ht)

end Landau
