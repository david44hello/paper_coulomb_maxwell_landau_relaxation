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

theorem gas_first (hs : 0 < s) :
    Integrable (fun v => gas s v • v) volume ∧ (∫ v, gas s v • v) = 0 := by
  let g : V → V := fun v => maxwellian v • v
  have hg : Integrable g volume := nontrivial_gaussian.1.firstIntegrable
  have hzero : (∫ v, g v) = 0 := nontrivial_gaussian.1.momentum
  have heq : (fun v : V => gas s v • v) =
      (fun v : V => ((s ^ 3)⁻¹ * s) • g (s⁻¹ • v)) := by
    funext v
    simp only [gas, g, mul_smul]
    rw [smul_comm s (maxwellian (s⁻¹ • v)), smul_inv_smul₀ hs.ne']
  rw [heq]
  constructor
  · have hd : Integrable (fun v : V => g (s⁻¹ • v)) volume := by
      apply hg.comp_smul <;> exact inv_ne_zero hs.ne'
    first
    | exact hd.smul ((s ^ 3)⁻¹ * s)
    | exact hd.const_smul ((s ^ 3)⁻¹ * s)
  · rw [integral_smul, Measure.integral_comp_smul, hzero, smul_zero, smul_zero]

end Bath

end Landau
