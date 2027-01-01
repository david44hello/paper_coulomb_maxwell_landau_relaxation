-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.MaxwellTower

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

/-- The sharp Sobolev inequality on the round shell with m = 7, applied to
the square root of a density. The sphere has squared radius 21. -/
def SevenSobolev : Prop :=
  ∀ F : Field 5, positiveSmooth F → ∀ R : ℝ, 0 ≤ R →
    round (fun x => √(F x)) ≤ ENNReal.ofReal R →
    (∫ x, F x ^ ((17:ℝ)/15) ∂πN 5) ≤ (1+4*21/(17*15)*R)^((17:ℝ)/15)

def displaced (c x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (eta x + c*x)

theorem displaced_meas (c : ℝ) : Measurable (displaced c) := by
  unfold displaced eta
  fun_prop

theorem displaced_integral {F : Field 5} (hf : positiveSmooth F) {c : ℝ} (hc : 0 ≤ c) :
    (∫⁻ x, displaced c (F x) ∂πN 5) = ENNReal.ofReal (H (πN 5) F + c) := by
  have h := eta_data hf.2.2 (smooth_finite hf)
  have hF := density_integrable hf.2.2
  have hi : Integrable (fun x => eta (F x) + c*F x) (πN 5) := h.1.add (hF.const_mul _)
  have hn : ∀ᵐ x ∂πN 5, 0 ≤ eta (F x) + c*F x :=
    Eventually.of_forall fun x =>
      add_nonneg (eta_nonnegative (hf.2.1 x).le) (mul_nonneg hc (hf.2.1 x).le)
  unfold displaced
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn,integral_add h.1 (hF.const_mul _),
    integral_const_mul,h.2.2,hf.2.2.mass,mul_one]

theorem displaced_zero {F : Field 5} (hf : positiveSmooth F) :
    (∫⁻ x, displaced 0 (F x) ∂πN 5) = 7 * entropy F := by
  have hm : Count 5 = 7 := by norm_num [Count]
  rw [displaced_integral hf le_rfl,add_zero,entropy,ite_eq_left (smooth_finite hf),h,hm,
    show (7:ℝ≥0∞) = ENNReal.ofReal 7 by norm_num,← ENNReal.ofReal_mul (by norm_num),
    show 7*(H (πN 5) F/7) = H (πN 5) F by ring]

theorem row_length {L : List (Row 5)} (hl : FrameList L) :
    3 ≤ (5:ℝ)-L.length ∧ (5:ℝ)-L.length ≤ 5 := by
  cases hl <;> norm_num

end Landau
