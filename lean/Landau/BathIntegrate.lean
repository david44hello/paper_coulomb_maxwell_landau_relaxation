-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BathDefs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Bath

variable {γ β R L s p : ℝ} {f : V → ℝ}

open MeasureTheory.Measure in
theorem gas_change (hs : 0 < s) (g : V → ℝ) :
    ((∫ v, gas s v * g v) = ∫ v, maxwellian v * g (s • v)) ∧
    (Integrable (fun v => gas s v * g v) volume ↔
      Integrable (fun v => maxwellian v * g (s • v)) volume) := by
  let F : V → ℝ := fun v => maxwellian v * g (s • v)
  have he : (fun v => gas s v * g v) =
      (fun v : V => (s^3)⁻¹ * F (s⁻¹ • v)) := by
    funext v
    simp only [gas, F, smul_inv_smul₀ hs.ne', mul_assoc]
  have hd : Module.finrank ℝ V = 3 := by
    simp [V]
  constructor
  · change (∫ v, gas s v * g v) = ∫ v, F v
    rw [he, integral_const_mul, Measure.integral_comp_smul]
    simp only [hd, Real.norm_eq_abs, abs_inv, abs_pow, abs_of_pos hs,
      inv_pow, inv_inv, smul_eq_mul]
    field_simp
  · change Integrable (fun v => gas s v * g v) volume ↔ Integrable F volume
    rw [he]
    have hcomp :
        Integrable (fun v : V => F (s⁻¹ • v)) volume ↔ Integrable F volume :=
      integrable_comp_smul_iff volume F (inv_ne_zero hs.ne')
    refine Iff.trans ?_ hcomp
    constructor
    · intro h
      have h' := h.const_mul (s^3)
      simpa only [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 hs.ne'),
        one_mul] using h'
    · intro h
      exact h.const_mul ((s^3)⁻¹)

end Bath

end Landau
