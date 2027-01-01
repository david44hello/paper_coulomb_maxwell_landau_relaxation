-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.GasReference

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open ProbabilityTheory
variable {n : ℕ}

private theorem shell_exponents : ENNReal.HolderTriple 10 (5/2) 2 := by
  have h : (5:ℝ≥0∞)/2 ≠ 0 := (ENNReal.div_pos (by norm_num) (by norm_num)).ne'
  constructor
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_add,ENNReal.toReal_div]

theorem pair_inverse_transfer (i j : Idx n)
    (hc : MemLp (fun x : Gas n => √(energy (center x))) 10
      (Measure.pi (fun _ : Idx n => stdGaussian V)))
    (hp : MemLp (fun x : Gas n => ‖x i - x j‖⁻¹) (5/2)
      (Measure.pi (fun _ : Idx n => stdGaussian V))) :
    MemLp (fun x : Gas n => ‖x i - x j‖⁻¹) 2 (πN n) := by
  have := shell_exponents
  have hr : Measurable (gasRadial (n := n)) := by
    unfold gasRadial energy center
    apply Measurable.of_eval
    intro k
    fun_prop
  have hpair : Measurable (fun x : Gas n => ‖x i - x j‖⁻¹) := by fun_prop
  apply (memLp_map_measure_iff hpair.aestronglyMeasurable hr.aemeasurable).mpr
  have hm : 0 < Count n := by unfold Count; positivity
  have hi := (hc.mul (r := 2) hp).const_mul (√(3 * Count n))⁻¹
  refine MemLp.ae_eq (Eventually.of_forall fun x => ?_) hi
  change (√(3 * Count n))⁻¹ * (√(energy (center x)) * ‖x i - x j‖⁻¹) =
    ‖gasRadial x i - gasRadial x j‖⁻¹
  have hc' : center x i - center x j = x i - x j := by unfold center; abel
  rw [gasRadial,gasRadial,← smul_sub,hc',norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (by positivity),mul_inv_rev, inv_div, div_eq_mul_inv]
  ring

end Landau
