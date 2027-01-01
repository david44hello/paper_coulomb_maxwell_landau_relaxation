-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.GasReference
public import Landau.FlatMeasure

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open ProbabilityTheory

private theorem nc_eval (n : ℕ) (i : Idx n) :
    MemLp (fun x : Gas n => x i) 10
      (Measure.pi (fun _ : Idx n => stdGaussian V)) := by
  have h0 : MemLp (id : V → V) 10 (stdGaussian V) :=
    IsGaussian.memLp_id (stdGaussian V) 10 (by simp)
  have h1 := h0.comp_measurePreserving
    (measurePreserving_eval (fun _ : Idx n => stdGaussian V) i)
  exact h1

private theorem nc_sum (n : ℕ) :
    MemLp (fun x : Gas n => ∑ j, x j) 10
      (Measure.pi (fun _ : Idx n => stdGaussian V)) :=
  memLp_finsetSum Finset.univ (fun j _ => nc_eval n j)

private theorem nc_center (n : ℕ) (i : Idx n) :
    MemLp (fun x : Gas n => center x i) 10
      (Measure.pi (fun _ : Idx n => stdGaussian V)) := by
  have h1 := (nc_eval n i).sub ((nc_sum n).const_smul (Count n)⁻¹)
  exact h1

private theorem nc_norm_sum (n : ℕ) :
    MemLp (fun x : Gas n => ∑ i, ‖center x i‖) 10
      (Measure.pi (fun _ : Idx n => stdGaussian V)) :=
  memLp_finsetSum Finset.univ (fun i _ => (nc_center n i).norm)

private theorem nc_bound {n : ℕ} (x : Gas n) :
    ‖√(energy (center x))‖ ≤ ∑ i, ‖center x i‖ := by
  have hS : 0 ≤ ∑ i, ‖center x i‖ :=
    Finset.sum_nonneg (fun i _ => norm_nonneg (center x i))
  have hE : energy (center x) ≤ (∑ i, ‖center x i‖) ^ 2 := by
    have h1 : ∑ i, ‖center x i‖ ^ 2 ≤ (∑ i, ‖center x i‖) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => norm_nonneg (center x i))
    exact h1
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  calc √(energy (center x)) ≤ √((∑ i, ‖center x i‖) ^ 2) := Real.sqrt_le_sqrt hE
    _ = ∑ i, ‖center x i‖ := Real.sqrt_sq hS

private theorem nc_continuous (n : ℕ) :
    Continuous (fun x : Gas n => √(energy (center x))) := by
  have h1 : Continuous (fun x : Gas n =>
      √(∑ i, ‖x i - (Count n)⁻¹ • ∑ j, x j‖ ^ 2)) := by
    fun_prop
  exact h1

theorem normal_energy_mem (n : ℕ) :
    MemLp (fun x : Gas n => √(energy (center x))) 10
      (Measure.pi (fun _ : Idx n => stdGaussian V)) := by
  have hm : AEStronglyMeasurable (fun x : Gas n => √(energy (center x)))
      (Measure.pi (fun _ : Idx n => stdGaussian V)) :=
    (nc_continuous n).aestronglyMeasurable
  exact (nc_norm_sum n).mono' hm (Eventually.of_forall fun x => nc_bound x)

end Landau
