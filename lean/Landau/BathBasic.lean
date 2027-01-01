-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BathStructure
public import Landau.BathFourth
public import Landau.BathIntegrate
public import Landau.BathFraction

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Bath

variable {γ β R L s p : ℝ} {f : V → ℝ}

theorem gas_positive (hs : 0 < s) (v : V) : 0 < gas s v :=
  (gas_data hs).2.1 v

theorem sample_bounds (hr : 2 ≤ R) :
    ContDiff ℝ ∞ (sample R) ∧ (∀ v, 0 < cool R v) ∧ (∀ v, 0 < warm R v) ∧
    (∀ v, 0 < sample R v) ∧ ∃ C : ℝ, 0 < C ∧ ∀ v, sample R v ≤ C := by
  obtain ⟨h₀,h₁,_,_⟩ := fraction_bounds hr
  have hR : 0 < R := by linarith
  have hc (v : V) : 0 < cool R v :=
    mul_pos (sub_pos.mpr h₁) (gas_positive (by norm_num) v)
  have hw (v : V) : 0 < warm R v := mul_pos h₀ (gas_positive hR v)
  have hs (v : V) : 0 < sample R v := add_pos (hc v) (hw v)
  refine ⟨(contDiff_const.mul (gas_data (by norm_num : (0:ℝ) < 1/2)).1).add
    (contDiff_const.mul (gas_data hR).1),hc,hw,hs,sample R 0,hs 0,?_⟩
  have hle (s : ℝ) (hs : 0 < s) (v : V) : gas s v ≤ gas s 0 := by
    unfold gas maxwellian
    rw [smul_zero,norm_zero]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.exp_le_exp]
    nlinarith [sq_nonneg ‖s⁻¹ • v‖]
  exact fun v => add_le_add
    (mul_le_mul_of_nonneg_left (hle _ (by norm_num : (0:ℝ) < 1/2) v) (sub_nonneg.mpr h₁.le))
    (mul_le_mul_of_nonneg_left (hle _ hR v) h₀.le)

theorem fourth_scaling :
    ∃ D : ℝ, 0 < D ∧ ∀ s : ℝ, 0 < s →
      Integrable (fun v => ‖v‖^4 * gas s v) volume ∧
      (∫ v, ‖v‖^4 * gas s v) ≤ D*s^4 := by
  let M := ∫ v : V, ‖v‖^4 * maxwellian v
  refine ⟨1+|M|,by positivity,?_⟩
  intro s hs
  obtain ⟨he,hi⟩ := gas_change hs (fun v => ‖v‖^4)
  have heq (v : V) : maxwellian v * ‖s • v‖^4 = ‖v‖^4 * maxwellian v * s^4 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs]
    ring
  simp_rw [heq, mul_comm (gas s _)] at hi he
  refine ⟨hi.mpr (maxwell_fourth.mul_const _),?_⟩
  rw [he, integral_mul_const]
  exact mul_le_mul_of_nonneg_right ((le_abs_self M).trans
    (le_add_of_nonneg_left zero_le_one)) (by positivity)

end Bath

end Landau
