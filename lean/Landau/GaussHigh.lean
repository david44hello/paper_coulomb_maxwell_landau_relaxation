-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Regularization

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private lemma gh_hasDeriv (a s : ℝ) :
    HasDerivAt (fun t : ℝ => exp (a * t)) (exp (a * s) * a) s := by
  have h : HasDerivAt (fun t : ℝ => a * t) a s := by
    simpa only [mul_one] using (hasDerivAt_id' s).const_mul a
  simpa only [mul_comm] using h.exp

private lemma gh_deriv (a : ℝ) :
    deriv (fun s : ℝ => exp (a * s)) = fun s => exp (a * s) * a := by
  funext s
  exact (gh_hasDeriv a s).deriv

private lemma gh_deriv₂ (a : ℝ) :
    deriv (deriv (fun s : ℝ => exp (a * s))) =
      fun s => exp (a * s) * a * a := by
  rw [gh_deriv]
  funext s
  exact ((gh_hasDeriv a s).mul_const a).deriv

private lemma gh_norm_dot (v : V) :
    ‖v‖ ^ 2 = v.ofLp ⬝ᵥ v.ofLp := by
  simpa [dotProduct, pow_two] using EuclideanSpace.real_norm_sq_eq v

open Matrix in
private lemma gh_cross (v w : V) :
    ‖cross v w‖ ^ 2 ≤ ‖v‖ ^ 2 * ‖w‖ ^ 2 := by
  have hc : w.ofLp ⬝ᵥ v.ofLp = v.ofLp ⬝ᵥ w.ofLp := by
    unfold dotProduct
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [gh_norm_dot (cross v w), gh_norm_dot v, gh_norm_dot w]
  change ((v.ofLp ⨯₃ w.ofLp) ⬝ᵥ (v.ofLp ⨯₃ w.ofLp)) ≤
    (v.ofLp ⬝ᵥ v.ofLp) * (w.ofLp ⬝ᵥ w.ofLp)
  rw [cross_dot_cross, hc]
  exact sub_le_self _ (mul_self_nonneg _)

private lemma gh_exp {X Y : ℝ} (hx : 1000 ≤ X) (hy : Y ≤ 12) :
    exp (aStar * Y) ≤ 2 / 3 * exp (aStar * X) := by
  have he : (3 / 2 : ℝ) ≤ exp (aStar * (X - Y)) := by
    calc
      (3 / 2 : ℝ) ≤ (15 / 64 + 1) * (15 / 64 + 1) := by norm_num
      _ ≤ exp (15 / 64) * exp (15 / 64) :=
        mul_self_le_mul_self (by norm_num) (Real.add_one_le_exp _)
      _ = exp (15 / 64 + 15 / 64) := (Real.exp_add _ _).symm
      _ ≤ exp (aStar * (X - Y)) := by
        apply Real.exp_le_exp.mpr
        unfold aStar
        linarith only [hx, hy]
  have h := mul_le_mul_of_nonneg_right he (Real.exp_pos (aStar * Y)).le
  rw [← Real.exp_add, show aStar * (X - Y) + aStar * Y = aStar * X by ring] at h
  linarith only [h]

private lemma gh_bracket {X Y Z U W : ℝ}
    (hx : 1000 ≤ X) (hy : Y ≤ 12) (hz : Z ≤ X * Y)
    (hu : 0 ≤ U) (hw : 0 ≤ W) (huw : W ≤ 2 / 3 * U) :
    (U * aStar * aStar + W * aStar * aStar) * Z -
      (U * aStar - W * aStar) * (X - Y) ≤
      -(aStar / 4 * X * U) := by
  have hx0 : 0 ≤ X := by linarith only [hx]
  have hz' : Z ≤ X * 12 :=
    hz.trans (mul_le_mul_of_nonneg_left hy hx0)
  have hp : (U + W) * Z ≤ (5 / 3 * U) * (X * 12) := by
    calc
      (U + W) * Z ≤ (U + W) * (X * 12) :=
        mul_le_mul_of_nonneg_left hz' (add_nonneg hu hw)
      _ ≤ (5 / 3 * U) * (X * 12) :=
        mul_le_mul_of_nonneg_right (by linarith only [huw]) (by positivity)
  have hn : U / 3 * (15 / 16 * X) ≤ (U - W) * (X - Y) := by
    exact mul_le_mul (by linarith only [huw]) (by linarith only [hx, hy])
      (by positivity) (by linarith only [hu, huw])
  unfold aStar
  nlinarith only [hp, hn, mul_nonneg hu hx0]

private lemma gh_weight {γ ε : ℝ} (hγ : -2 ≤ γ) (hg : γ ≤ 0)
    (he : 0 < ε) (he1 : ε ≤ 1)
    {v w : V} (hv : 1000 ≤ ‖v‖^2) (hw : ‖w‖^2 ≤ 12) :
    1 / 5 * ‖v‖ ^ γ ≤ (‖v - w‖ ^ 2 + ε) ^ (γ / 2) := by
  have hs : ‖v - w‖ ^ 2 ≤ (‖v‖ + ‖w‖) ^ 2 := by
    simpa only [pow_two] using
      mul_self_le_mul_self (norm_nonneg (v - w)) (norm_sub_le v w)
  have hb : ‖v - w‖ ^ 2 + ε ≤ 5 * ‖v‖ ^ 2 := by
    nlinarith only [hs, hv, hw, he1, sq_nonneg (‖v‖ - ‖w‖)]
  have h5 : (1 / 5 : ℝ) ≤ (5 : ℝ) ^ (γ / 2) := by
    calc
      (1 / 5 : ℝ) = (5 : ℝ) ^ (-(1 : ℝ)) := by
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 5), Real.rpow_one, one_div]
      _ ≤ (5 : ℝ) ^ (γ / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hγ])
  have hpow : (‖v‖ ^ 2) ^ (γ / 2) = ‖v‖ ^ γ := by
    rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg v),
      show (2 : ℝ) * (γ / 2) = γ by ring]
  calc
    1 / 5 * ‖v‖ ^ γ ≤ (5 : ℝ) ^ (γ / 2) * ‖v‖ ^ γ :=
      mul_le_mul_of_nonneg_right h5 (Real.rpow_nonneg (norm_nonneg v) _)
    _ = (5 * ‖v‖ ^ 2) ^ (γ / 2) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 5) (sq_nonneg ‖v‖), hpow]
    _ ≤ (‖v - w‖ ^ 2 + ε) ^ (γ / 2) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hb (by linarith only [hg])

theorem gaussian_high {γ ε : ℝ} (hγ : -2 ≤ γ) (hg : γ ≤ 0)
    (he : 0 < ε) (he1 : ε ≤ 1)
    {v w : V} (hv : 1000 ≤ ‖v‖^2) (hw : ‖w‖^2 ≤ 12) :
    pairQ γ ε (fun s => exp (aStar*s)) v w ≤
      -(aStar/5) * (‖v‖^(2+γ) * exp (aStar*‖v‖^2)) := by
  have ha : 0 < aStar := by norm_num [aStar]
  have hvpos : 0 < ‖v‖ := by
    by_contra! hn
    have hz : ‖v‖ = 0 := le_antisymm hn (norm_nonneg v)
    rw [hz] at hv
    norm_num at hv
  have hp : ‖v‖ ^ (2 + γ) = ‖v‖ ^ 2 * ‖v‖ ^ γ := by
    rw [Real.rpow_add hvpos, Real.rpow_two]
  have hb := gh_bracket hv hw (gh_cross v w)
    (Real.exp_pos (aStar * ‖v‖ ^ 2)).le
    (Real.exp_pos (aStar * ‖w‖ ^ 2)).le (gh_exp hv hw)
  have hwgt := gh_weight hγ hg he he1 hv hw
  unfold pairQ
  rw [gh_deriv₂, gh_deriv, hp]
  calc
    _ ≤ 4 * (‖v - w‖ ^ 2 + ε) ^ (γ / 2) *
        (-(aStar / 4 * ‖v‖ ^ 2 * exp (aStar * ‖v‖ ^ 2))) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ ≤ 4 * (1 / 5 * ‖v‖ ^ γ) *
        (-(aStar / 4 * ‖v‖ ^ 2 * exp (aStar * ‖v‖ ^ 2))) := by
      apply mul_le_mul_of_nonpos_right
      · exact mul_le_mul_of_nonneg_left hwgt (by norm_num)
      · exact neg_nonpos.mpr (by positivity)
    _ = _ := by ring

end Landau
