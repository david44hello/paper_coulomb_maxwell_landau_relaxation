-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BathDefs
public import Landau.NLNormalize

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Bath

variable {γ β R L s p : ℝ} {f : V → ℝ}

private lemma gas_integral_dilate (f : V → ℝ) (hs : 0 < s) :
    (∫ v : V, f (s⁻¹ • v)) = s ^ 3 * (∫ v : V, f v) := by
  have hd : Module.finrank ℝ V = 3 := by
    simp [V]
  rw [Measure.integral_comp_smul]
  simp [hd, Real.norm_eq_abs, abs_pow, abs_inv, abs_of_pos hs, inv_pow,
    smul_eq_mul]

private lemma gas_smooth (s : ℝ) :
    ContDiff ℝ ∞ (gas s) := by
  have hn : ContDiff ℝ ∞ (fun v : V => ‖v‖ ^ 2) := by
    apply contDiff_norm_sq (𝕜 := ℝ)
  have ha : ContDiff ℝ ∞ (fun v : V => -(‖v‖ ^ 2 / 2)) := by
    simp only [div_eq_mul_inv]
    exact (hn.mul contDiff_const).neg
  have hm : ContDiff ℝ ∞ maxwellian := by
    unfold maxwellian
    exact contDiff_const.mul (Real.contDiff_exp.comp ha)
  have hd : ContDiff ℝ ∞ (fun v : V => s⁻¹ • v) := by
    let A : V →L[ℝ] V := s⁻¹ • ContinuousLinearMap.id ℝ V
    have hA : (fun v : V => s⁻¹ • v) = ⇑A := by
      funext v
      rfl
    rw [hA]
    exact A.contDiff
  unfold gas
  exact contDiff_const.mul (hm.comp hd)

private lemma gas_mass (hs : 0 < s) :
    (∫ v, gas s v) = 1 := by
  unfold gas
  rw [integral_const_mul, gas_integral_dilate maxwellian hs,
    nontrivial_gaussian.1.density.mass, mul_one,
    inv_mul_cancel₀ (pow_ne_zero 3 hs.ne')]

private lemma gas_energy (hs : 0 < s) :
    (∫ v, ‖v‖ ^ 2 * gas s v) = 3 * s ^ 2 := by
  have heq : (fun v : V => ‖v‖ ^ 2 * gas s v) =
      fun v : V => (s ^ 2 * (s ^ 3)⁻¹) *
        (‖s⁻¹ • v‖ ^ 2 * maxwellian (s⁻¹ • v)) := by
    funext v
    rw [gas, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)]
    field_simp [hs.ne'] <;> ring
  rw [heq, integral_const_mul,
    gas_integral_dilate (fun v : V => ‖v‖ ^ 2 * maxwellian v) hs,
    nontrivial_gaussian.1.energy]
  field_simp [hs.ne'] <;> ring

theorem gas_data (hs : 0 < s) :
    ContDiff ℝ ∞ (gas s) ∧ (∀ v, 0 < gas s v) ∧
    Integrable (gas s) volume ∧ (∫ v, gas s v) = 1 ∧
    Integrable (fun v => ‖v‖^2 * gas s v) volume ∧
    (∫ v, ‖v‖^2 * gas s v) = 3*s^2 := by
  have hp : ∀ v, 0 < gas s v := by
    intro v
    unfold gas maxwellian
    positivity
  have hm := gas_mass hs
  have he := gas_energy hs
  have hi : Integrable (gas s) volume := by
    by_contra h
    exact one_ne_zero (hm.symm.trans (integral_undef h))
  have hei : Integrable (fun v : V => ‖v‖ ^ 2 * gas s v) volume := by
    by_contra h
    have hn : (3 : ℝ) * s ^ 2 ≠ 0 := by positivity
    exact hn (he.symm.trans (integral_undef h))
  exact ⟨gas_smooth s, hp, hi, hm, hei, he⟩

end Bath

end Landau
