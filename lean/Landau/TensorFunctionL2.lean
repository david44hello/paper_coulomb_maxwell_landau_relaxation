-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BlockDiss

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Tensor

variable {n : ℕ} {f : V → ℝ} {g : V → V} {R : ℝ} {φ : Field n}

open MeasureTheory.Measure in
theorem product_mem (μ : Measure V) [SigmaFinite μ] {h : V → ℝ}
    (hh : MemLp h 2 μ) (n : ℕ) :
    MemLp (fun x : Gas n => ∏ i, h (x i)) 2 (Measure.pi (fun _ : Idx n => μ)) := by
  have hs : Integrable (fun v => h v ^ 2) μ :=
    (memLp_two_iff_integrable_sq hh.aestronglyMeasurable).mp hh
  have he (i : Idx n) :
      AEStronglyMeasurable (fun x : Gas n => h (x i))
        (Measure.pi (fun _ : Idx n => μ)) := by
    have hq : Measure.QuasiMeasurePreserving (fun x : Gas n => x i)
        (Measure.pi (fun _ : Idx n => μ)) μ := by
      apply quasiMeasurePreserving_eval
    exact hh.aestronglyMeasurable.comp_quasiMeasurePreserving hq
  have hm (s : Finset (Idx n)) :
      AEStronglyMeasurable (fun x : Gas n => ∏ i ∈ s, h (x i))
        (Measure.pi (fun _ : Idx n => μ)) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      exact aestronglyMeasurable_const
    | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact (he i).mul ih
  apply (memLp_two_iff_integrable_sq (hm Finset.univ)).mpr
  have hp : Integrable (fun x : Gas n => ∏ i, h (x i) ^ 2)
      (Measure.pi (fun _ : Idx n => μ)) := by
    apply Integrable.fintype_prod (f := fun _ : Idx n => fun v : V => h v ^ 2)
    exact fun _ => hs
  simpa only [Finset.prod_pow] using hp

end Tensor

end Landau
