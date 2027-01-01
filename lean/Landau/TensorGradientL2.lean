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
theorem gradient_mem (μ : Measure V) [SigmaFinite μ]
    (hh : MemLp (fun v => √(f v)) 2 μ) (hg : MemLp g 2 μ) (i : Idx n) :
    MemLp (fun x => gradProduct f g x i) 2 (Measure.pi (fun _ : Idx n => μ)) := by
  have heval (j : Idx n) :
      QuasiMeasurePreserving (fun x : Gas n => x j)
        (Measure.pi (fun _ : Idx n => μ)) μ := by
    apply quasiMeasurePreserving_eval
  have hroot (j : Idx n) :
      AEStronglyMeasurable (fun x : Gas n => √(f (x j)))
        (Measure.pi (fun _ : Idx n => μ)) := by
    exact hh.aestronglyMeasurable.comp_quasiMeasurePreserving (heval j)
  have hprod (s : Finset (Idx n)) :
      AEStronglyMeasurable (fun x : Gas n => ∏ j ∈ s, √(f (x j)))
        (Measure.pi (fun _ : Idx n => μ)) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      exact aestronglyMeasurable_const
    | @insert j s hj ih =>
      simp only [Finset.prod_insert hj]
      exact (hroot j).mul ih
  have hmeas :
      AEStronglyMeasurable (fun x : Gas n => gradProduct f g x i)
        (Measure.pi (fun _ : Idx n => μ)) := by
    exact (hprod (Finset.univ.erase i)).smul
      (hg.aestronglyMeasurable.comp_quasiMeasurePreserving (heval i))
  apply (memLp_two_iff_integrable_sq_norm hmeas).2
  let F : Idx n → V → ℝ := fun j v =>
    if j = i then ‖g v‖ ^ 2 else (√(f v)) ^ 2
  have hF (j : Idx n) : Integrable (F j) μ := by
    by_cases hj : j = i
    · simp only [F, if_pos hj]
      exact (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg
    · simp only [F, if_neg hj]
      simpa only [Real.norm_eq_abs, sq_abs] using
        (memLp_two_iff_integrable_sq_norm hh.aestronglyMeasurable).1 hh
  have hint : Integrable (fun x : Gas n => ∏ j, F j (x j))
      (Measure.pi (fun _ : Idx n => μ)) := by
    apply Integrable.fintype_prod
    exact hF
  refine hint.congr (Filter.Eventually.of_forall fun x => ?_)
  change (∏ j, F j (x j)) = ‖gradProduct f g x i‖ ^ 2
  have hi : F i (x i) = ‖g (x i)‖ ^ 2 := by
    simp [F]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), hi,
    gradProduct, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  refine congrArg (fun a : ℝ => a * ‖g (x i)‖ ^ 2) ?_
  simp only [sq, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro j hj
  simp only [F, if_neg (Finset.mem_erase.mp hj).1, sq]

end Tensor

end Landau
