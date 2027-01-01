-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Regularization

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private lemma gauss_hasDerivAt (a x : ℝ) :
    HasDerivAt (fun s : ℝ => exp (a*s)) (a * exp (a*x)) x := by
  have h : HasDerivAt (fun s : ℝ => a*s) a x := by
    simpa using (hasDerivAt_id' x).const_mul a
  simpa [mul_comm] using h.exp

private lemma gauss_norm_sq (x : V) :
    ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
  rw [EuclideanSpace.real_norm_sq_eq] <;> simp [dotProduct, ← sq]

open Matrix in
private lemma gauss_cross_sq (v w : V) :
    ‖cross v w‖ ^ 2 ≤ ‖v-w‖ ^ 2 * ‖w‖ ^ 2 := by
  rw [gauss_norm_sq, gauss_norm_sq, gauss_norm_sq]
  change ((v.ofLp ⨯₃ w.ofLp) ⬝ᵥ (v.ofLp ⨯₃ w.ofLp)) ≤
    ((v.ofLp - w.ofLp) ⬝ᵥ (v.ofLp - w.ofLp)) * (w.ofLp ⬝ᵥ w.ofLp)
  rw [cross_dot_cross, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    dotProduct_comm w.ofLp v.ofLp]
  nlinarith only [sq_nonneg ((v.ofLp ⬝ᵥ w.ofLp) - (w.ofLp ⬝ᵥ w.ofLp))]

private lemma gauss_power_bound {γ ε : ℝ} (hγ : -2 ≤ γ) (hg : γ ≤ 0)
    (he : 0 < ε) {v w : V} (hv : ‖w‖ ≤ ‖v‖) :
    (‖v-w‖^2 + ε)^(γ/2) * ‖v-w‖^2 ≤ 4 * ‖v‖^(2+γ) := by
  have hp : 0 ≤ 2 + γ := by linarith
  have hd : ‖v-w‖ ≤ 2 * ‖v‖ := by
    linarith [norm_sub_le v w]
  by_cases h : v = w
  · rw [h, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
    positivity
  have hz : 0 < ‖v-w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  calc
    (‖v-w‖^2 + ε)^(γ/2) * ‖v-w‖^2
        ≤ (‖v-w‖^2)^(γ/2) * ‖v-w‖^2 := by
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          exact Real.rpow_le_rpow_of_nonpos (by positivity)
            (by linarith) (by linarith)
    _ = ‖v-w‖^(2+γ) := by
          rw [← Real.rpow_two ‖v-w‖, ← Real.rpow_mul hz.le, ← Real.rpow_add hz,
            show (2 : ℝ) * (γ / 2) + 2 = 2 + γ by ring]
    _ ≤ (2 * ‖v‖)^(2+γ) := Real.rpow_le_rpow hz.le hd hp
    _ = (2 : ℝ)^(2+γ) * ‖v‖^(2+γ) := by
          rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg v)]
    _ ≤ 4 * ‖v‖^(2+γ) := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (norm_nonneg _) _)
          calc
            (2 : ℝ)^(2+γ) ≤ (2 : ℝ)^(2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 4 := by
              rw [Real.rpow_two]
              norm_num

theorem gaussian_positive_bound {γ ε : ℝ} (hγ : -2 ≤ γ) (hg : γ ≤ 0)
    (he : 0 < ε) {v w : V} (hv : ‖w‖ ≤ ‖v‖) :
    pairQ γ ε (fun s => exp (aStar*s)) v w ≤
      32 * aStar^2 * (‖v‖^(2+γ) * exp (aStar*‖v‖^2)) * ‖w‖^2 := by
  have ha : 0 < aStar := by norm_num [aStar]
  have hd : deriv (fun s : ℝ => exp (aStar*s)) =
      fun s => aStar * exp (aStar*s) := by
    funext s
    exact (gauss_hasDerivAt aStar s).deriv
  have hdd : deriv (fun s : ℝ => aStar * exp (aStar*s)) =
      fun s => aStar^2 * exp (aStar*s) := by
    funext s
    simpa only [pow_two, mul_assoc] using
      ((gauss_hasDerivAt aStar s).const_mul aStar).deriv
  have hv2 : ‖w‖^2 ≤ ‖v‖^2 :=
    pow_le_pow_left₀ (norm_nonneg _) hv 2
  have hexp : exp (aStar*‖w‖^2) ≤ exp (aStar*‖v‖^2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hv2 ha.le)
  have hdrop : 0 ≤
      (aStar * exp (aStar*‖v‖^2) - aStar * exp (aStar*‖w‖^2)) *
        (‖v‖^2 - ‖w‖^2) :=
    mul_nonneg
      (sub_nonneg.mpr (mul_le_mul_of_nonneg_left hexp ha.le))
      (sub_nonneg.mpr hv2)
  have hsum :
      aStar^2 * exp (aStar*‖v‖^2) + aStar^2 * exp (aStar*‖w‖^2) ≤
        2 * aStar^2 * exp (aStar*‖v‖^2) := by
    calc
      _ ≤ aStar^2 * exp (aStar*‖v‖^2) +
          aStar^2 * exp (aStar*‖v‖^2) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hexp (sq_nonneg aStar))
      _ = _ := by ring
  have hw : 0 ≤ (‖v-w‖^2 + ε)^(γ/2) :=
    Real.rpow_nonneg (by positivity) _
  have hc :
      (‖v-w‖^2 + ε)^(γ/2) * ‖cross v w‖^2 ≤
        4 * ‖v‖^(2+γ) * ‖w‖^2 := by
    calc
      _ ≤ (‖v-w‖^2 + ε)^(γ/2) * (‖v-w‖^2 * ‖w‖^2) :=
        mul_le_mul_of_nonneg_left (gauss_cross_sq v w) hw
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (gauss_power_bound hγ hg he hv) (sq_nonneg _)
  unfold pairQ
  rw [hd, hdd]
  calc
    _ ≤ 4 * (‖v-w‖^2 + ε)^(γ/2) *
        ((aStar^2 * exp (aStar*‖v‖^2) +
          aStar^2 * exp (aStar*‖w‖^2)) * ‖cross v w‖^2) :=
      mul_le_mul_of_nonneg_left (sub_le_self _ hdrop)
        (mul_nonneg (by norm_num) hw)
    _ = 4 * (aStar^2 * exp (aStar*‖v‖^2) +
          aStar^2 * exp (aStar*‖w‖^2)) *
          ((‖v-w‖^2 + ε)^(γ/2) * ‖cross v w‖^2) := by ring
    _ ≤ 4 * (2 * aStar^2 * exp (aStar*‖v‖^2)) *
          (4 * ‖v‖^(2+γ) * ‖w‖^2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hsum (by norm_num)) hc
        (mul_nonneg hw (sq_nonneg _)) (by positivity)
    _ = _ := by ring

end Landau
