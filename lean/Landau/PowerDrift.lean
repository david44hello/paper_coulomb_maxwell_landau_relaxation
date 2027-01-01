-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Signature

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem povzner_absorb {k : ℝ} (hk : 1 < k) :
    ∃ R : ℝ, 4 ≤ R ∧ ∀ X Y A : ℝ, 0 < X → 0 < Y → R*Y ≤ X → A ≤ X*Y →
      (k-1)*(X^(k-2)+Y^(k-2))*A - (X^(k-1)-Y^(k-1))*(X-Y) ≤
        -(1/4) * X^k := by
  have hp : 0 < k - 1 := sub_pos.mpr hk
  let C : ℝ := 3 + 8 * (k - 1)
  have hC : 0 < C := by
    unfold C
    linarith
  let B : ℝ := C ^ (1 / (k - 1))
  have hB : 0 < B := Real.rpow_pos_of_pos hC _
  have hBp : B ^ (k - 1) = C := by
    unfold B
    rw [← Real.rpow_mul hC.le, one_div, inv_mul_cancel₀ hp.ne', Real.rpow_one]
  refine ⟨max 4 (max (8 * (k - 1)) B), le_max_left _ _, ?_⟩
  intro X Y A hX hY hR hA
  have hbound (t : ℝ) (ht : t ≤ max 4 (max (8 * (k - 1)) B)) :
      t * Y ≤ X :=
    (mul_le_mul_of_nonneg_right ht hY.le).trans hR
  have h4 : 4 * Y ≤ X :=
    hbound 4 (le_max_left _ _)
  have h8 : 8 * (k - 1) * Y ≤ X :=
    hbound _ (le_trans (le_max_left _ _) (le_max_right _ _))
  have hBY : B * Y ≤ X :=
    hbound _ (le_trans (le_max_right _ _) (le_max_right _ _))
  have hXp : 0 < X ^ (k - 1) := Real.rpow_pos_of_pos hX _
  have hYp : 0 < Y ^ (k - 1) := Real.rpow_pos_of_pos hY _
  have hCY : C * Y ^ (k - 1) ≤ X ^ (k - 1) := by
    have h := Real.rpow_le_rpow (mul_pos hB hY).le hBY hp.le
    rw [Real.mul_rpow hB.le hY.le, hBp] at h
    exact h
  have h3 : 3 * Y ^ (k - 1) ≤ X ^ (k - 1) := by
    have hc : 3 ≤ C := by
      unfold C
      linarith
    exact (mul_le_mul_of_nonneg_right hc hYp.le).trans hCY
  have h8p : 8 * (k - 1) * Y ^ (k - 1) ≤ X ^ (k - 1) := by
    have hc : 8 * (k - 1) ≤ C := by
      unfold C
      linarith
    exact (mul_le_mul_of_nonneg_right hc hYp.le).trans hCY
  have hstep (z : ℝ) (hz : 0 < z) :
      z ^ (k - 2) * z = z ^ (k - 1) := by
    calc
      z ^ (k - 2) * z = z ^ (k - 2 + 1) := by
        rw [Real.rpow_add hz, Real.rpow_one]
      _ = z ^ (k - 1) := by
        rw [show k - 2 + 1 = k - 1 by ring]
  have hXk : X ^ (k - 1) * X = X ^ k := by
    calc
      X ^ (k - 1) * X = X ^ (k - 1 + 1) := by
        rw [Real.rpow_add hX, Real.rpow_one]
      _ = X ^ k := by rw [sub_add_cancel]
  have hpos :
      (k - 1) * (X ^ (k - 2) + Y ^ (k - 2)) * A ≤
        (1 / 4 : ℝ) * X ^ k := by
    calc
      (k - 1) * (X ^ (k - 2) + Y ^ (k - 2)) * A
          ≤ (k - 1) * (X ^ (k - 2) + Y ^ (k - 2)) * (X * Y) := by
            apply mul_le_mul_of_nonneg_left hA
            exact mul_nonneg hp.le
              (add_nonneg (Real.rpow_nonneg hX.le _) (Real.rpow_nonneg hY.le _))
      _ = (k - 1) * ((X ^ (k - 2) * X) * Y + (Y ^ (k - 2) * Y) * X) := by
            ring
      _ = (k - 1) * (X ^ (k - 1) * Y + Y ^ (k - 1) * X) := by
            rw [hstep X hX, hstep Y hY]
      _ ≤ (1 / 4 : ℝ) * X ^ k := by
            have h1 := mul_le_mul_of_nonneg_left h8 hXp.le
            have h2 := mul_le_mul_of_nonneg_right h8p hX.le
            linarith only [h1, h2, hXk]
  have hdiff :
      (1 / 2 : ℝ) * X ^ k ≤ (X ^ (k - 1) - Y ^ (k - 1)) * (X - Y) := by
    have hXY : 0 ≤ X - Y := by linarith only [h4, hY]
    have h1 := mul_le_mul_of_nonneg_right h3 hXY
    have h2 := mul_le_mul_of_nonneg_left h4 hXp.le
    linarith only [h1, h2, hXk]
  linarith only [hpos, hdiff]

end Landau
