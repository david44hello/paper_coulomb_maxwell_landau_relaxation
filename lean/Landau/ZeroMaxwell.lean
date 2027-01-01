-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Geometry
public import Landau.Balance
public import Landau.WeightLower

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem moderate_zero {C : ℝ} (hc : 0 < C) (hM : MaxwellRate C) :
    ModerateExp 0 := by
  refine ⟨1, C⁻¹, zero_lt_one, inv_pos.mpr hc, ?_⟩
  intro m hm F hev hg t ht
  letI := gas_probability m
  have hl := exp_lower hg (β := 2) (a := aStar)
    (by norm_num) (by norm_num [aStar])
  have hr := hM m hm F hev hg.1 hg.2.2 t ht
  rw [mul_comm (exp (-(C⁻¹ * t)))] at hr
  have hpow : (2 : ℝ) / (2 + |(0 : ℝ)|) = 1 := by
    norm_num [abs_zero]
  simp only [hpow, Real.rpow_one, one_mul]
  constructor
  · intro K hK hcap
    refine hr.trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
    have hk : h (πN m) (F 0) ≤ K := entropy_cap hg.1 hcap
    calc
      h (πN m) (F 0) ≤ K := hk
      _ ≤ 1 + K := by linarith
      _ = (1 + K) * 1 := (mul_one _).symm
      _ ≤ (1 + K) * expMoment (F 0) 2 aStar :=
        mul_le_mul_of_nonneg_left hl.1 (by linarith)
  · refine hr.trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
    unfold totalExp
    exact hl.2.trans (le_add_of_nonneg_right (zero_le_one.trans hl.1))

end Landau
