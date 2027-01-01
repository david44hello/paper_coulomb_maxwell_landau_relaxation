-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.GaussPair

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private lemma comparable_norm_sq (x : V) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  simp [Fin.sum_univ_succ, add_assoc] <;> rfl

open Matrix in
private lemma comparable_cross_sq (v w : V) :
    ‖cross v w‖ ^ 2 ≤ ‖v-w‖ ^ 2 * ‖w‖ ^ 2 := by
  rw [comparable_norm_sq (cross v w), comparable_norm_sq (v-w),
    comparable_norm_sq w]
  simp [cross, crossProduct]
  linear_combination sq_nonneg
    ((v 0 - w 0) * w 0 + (v 1 - w 1) * w 1 + (v 2 - w 2) * w 2)

private lemma comparable_dist_sq {v w : V} {X Y : ℝ}
    (hv : ‖v‖^2 ≤ X) (hw : ‖w‖^2 ≤ Y) (hYX : Y ≤ X) :
    ‖v-w‖^2 ≤ 4 * X := by
  have ht : ‖v-w‖^2 ≤ (‖v‖ + ‖w‖)^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le v w) 2
  linear_combination ht + sq_nonneg (‖v‖ - ‖w‖) + 2 * hv + 2 * hw + 2 * hYX

private lemma comparable_weight {γ ε d X : ℝ}
    (hg : -2 ≤ γ) (hg' : γ ≤ 0) (he : 0 < ε)
    (hd : 0 ≤ d) (hX : 0 < X) (hdX : d ≤ 4 * X) :
    (d + ε)^(γ/2) * d ≤ 4 * X^(γ/2 + 1) := by
  rcases eq_or_lt_of_le hd with hd0 | hd0
  · subst d
    rw [mul_zero]
    positivity
  have hp : 0 ≤ γ/2 + 1 := by linarith
  have hp' : γ/2 + 1 ≤ 1 := by linarith
  calc
    (d + ε)^(γ/2) * d ≤ d^(γ/2) * d := by
      apply mul_le_mul_of_nonneg_right _ hd
      exact Real.rpow_le_rpow_of_nonpos hd0 (by linarith) (by linarith)
    _ = d^(γ/2 + 1) := by
      rw [Real.rpow_add hd0, Real.rpow_one]
    _ ≤ (4 * X)^(γ/2 + 1) :=
      Real.rpow_le_rpow hd hdX hp
    _ = (4 : ℝ)^(γ/2 + 1) * X^(γ/2 + 1) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hX.le]
    _ ≤ 4 * X^(γ/2 + 1) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      calc
        (4 : ℝ)^(γ/2 + 1) ≤ (4 : ℝ)^(1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hp'
        _ = 4 := Real.rpow_one _

private lemma comparable_factor {X Y R p : ℝ}
    (hX : 0 < X) (hY : 0 < Y) (hR : 1 ≤ R)
    (hYX : Y ≤ X) (hXY : X ≤ R * Y) :
    X^p + Y^p ≤ (1 + R^|p|) * X^p := by
  have hR0 : 0 < R := by linarith
  rw [add_mul, one_mul]
  refine add_le_add le_rfl ?_
  rcases le_total 0 p with hp | hp
  · have hr : 1 ≤ R^|p| := Real.one_le_rpow hR (abs_nonneg _)
    calc
      Y^p ≤ X^p := Real.rpow_le_rpow hY.le hYX hp
      _ ≤ R^|p| * X^p :=
        le_mul_of_one_le_left (by positivity) hr
  · have hpow : (R * Y)^p ≤ X^p :=
      Real.rpow_le_rpow_of_nonpos hX hXY hp
    calc
      Y^p = R^|p| * (R * Y)^p := by
        rw [Real.mul_rpow hR0.le hY.le, ← mul_assoc,
          ← Real.rpow_add hR0, abs_of_nonpos hp, neg_add_cancel,
          Real.rpow_zero, one_mul]
      _ ≤ R^|p| * X^p :=
        mul_le_mul_of_nonneg_left hpow (by positivity)

private lemma comparable_split {X Y R a b s : ℝ}
    (hX : 0 < X) (hY : 0 < Y) (hR : 0 < R)
    (hXY : X ≤ R * Y) (hs : 0 ≤ s) (hab : a + b + 1 = s + s) :
    X^a * X^b * X ≤ R^s * X^s * Y^s := by
  have hpow : X^s ≤ R^s * Y^s := by
    rw [← Real.mul_rpow hR.le hY.le]
    exact Real.rpow_le_rpow hX.le hXY hs
  calc
    X^a * X^b * X = X^(a + b + 1) := by
      rw [← Real.rpow_add hX, Real.rpow_add hX (a + b) 1,
        Real.rpow_one]
    _ = X^s * X^s := by
      rw [hab, Real.rpow_add hX]
    _ ≤ (R^s * Y^s) * X^s :=
      mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = R^s * X^s * Y^s := by ring

theorem comparable_pair {k γ R : ℝ} (hk : 1 < k) (hg : -2 ≤ γ) (hg' : γ ≤ 0)
    (hR : 1 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v w : V) (ε X Y : ℝ), 0 < ε →
      0 < X → 0 < Y → ‖v‖^2 ≤ X → ‖w‖^2 ≤ Y → Y ≤ X → X ≤ R*Y →
      4 * (‖v-w‖^2+ε)^(γ/2) * k * (k-1)*(X^(k-2) + Y^(k-2))*‖cross v w‖^2 ≤
        C * X^((k+γ/2)/2) * Y^((k+γ/2)/2) := by
  have hk0 : 0 < k := by linarith
  have hk1 : 0 < k - 1 := by linarith
  have hR0 : 0 < R := by linarith
  let s : ℝ := (k + γ/2)/2
  have hs : 0 ≤ s := by
    dsimp [s]
    linarith
  refine ⟨16 * k * (k-1) * (1 + R^|k-2|) * R^s, by positivity, ?_⟩
  intro v w ε X Y he hX hY hv hw hYX hXY
  have hd : ‖v-w‖^2 ≤ 4 * X :=
    comparable_dist_sq hv hw hYX
  have hc : ‖cross v w‖^2 ≤ ‖v-w‖^2 * X :=
    (comparable_cross_sq v w).trans
      (mul_le_mul_of_nonneg_left (hw.trans hYX) (sq_nonneg _))
  have hwgt :
      (‖v-w‖^2 + ε)^(γ/2) * ‖v-w‖^2 ≤ 4 * X^(γ/2 + 1) :=
    comparable_weight hg hg' he (sq_nonneg _) hX hd
  have hfac :
      X^(k-2) + Y^(k-2) ≤ (1 + R^|k-2|) * X^(k-2) :=
    comparable_factor hX hY hR hYX hXY
  have hsplit :
      X^(γ/2 + 1) * X^(k-2) * X ≤ R^s * X^s * Y^s := by
    apply comparable_split hX hY hR0 hXY hs
    dsimp [s]
    ring
  calc
    4 * (‖v-w‖^2+ε)^(γ/2) * k * (k-1) *
        (X^(k-2) + Y^(k-2)) * ‖cross v w‖^2
        ≤ 4 * (‖v-w‖^2+ε)^(γ/2) * k * (k-1) *
          (X^(k-2) + Y^(k-2)) * (‖v-w‖^2 * X) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = 4 * k * (k-1) * ((‖v-w‖^2+ε)^(γ/2) * ‖v-w‖^2) *
          (X^(k-2) + Y^(k-2)) * X := by ring
    _ ≤ 4 * k * (k-1) * (4 * X^(γ/2 + 1)) *
          ((1 + R^|k-2|) * X^(k-2)) * X := by
      apply mul_le_mul_of_nonneg_right _ hX.le
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left hwgt (by positivity))
        hfac (by positivity) (by positivity)
    _ = 16 * k * (k-1) * (1 + R^|k-2|) *
          (X^(γ/2 + 1) * X^(k-2) * X) := by ring
    _ ≤ 16 * k * (k-1) * (1 + R^|k-2|) *
          (R^s * X^s * Y^s) :=
      mul_le_mul_of_nonneg_left hsplit (by positivity)
    _ = 16 * k * (k-1) * (1 + R^|k-2|) * R^s *
          X^((k+γ/2)/2) * Y^((k+γ/2)/2) := by
      dsimp [s]
      ring

end Landau
