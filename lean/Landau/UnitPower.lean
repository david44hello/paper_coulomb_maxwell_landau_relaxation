-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.UnitSphereData

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace UnitSphere

theorem integral_power {F : Field 5} (hf : positiveSmooth F) (p : ℝ) :
    (∫ x, ((lift (fun y => √(F y)) x)^2)^p ∂prob) = ∫ x, F x ^ p ∂πN 5 := by
  have hs : Continuous (fun x : Gas 5 => (√(21:ℝ))⁻¹ • x) := by
    fun_prop
  have ht : Continuous (fun x : Gas 5 => √(21:ℝ) • x) := by
    fun_prop
  have hp : Measurable (fun _ : Gas 5 => p) := measurable_const
  have hm : Measurable (fun x : Gas 5 => F (√(21:ℝ) • x) ^ p) :=
    (hf.1.continuous.comp ht).measurable.pow hp
  have hsq (x : Gas 5) :
      (lift (fun y => √(F y)) x)^2 = F (√(21:ℝ) • x) :=
    Real.sq_sqrt (hf.2.1 (√(21:ℝ) • x)).le
  have hn : √(21:ℝ) ≠ 0 := by positivity
  simp only [hsq]
  unfold prob
  rw [integral_map hs.measurable.aemeasurable hm.aestronglyMeasurable]
  simp only [smul_smul, mul_inv_cancel₀ hn, one_smul]

end UnitSphere

end Landau
