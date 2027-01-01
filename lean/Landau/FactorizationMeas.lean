-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.FactorizationDefs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Factorization

variable {I : Type} [Fintype I] [DecidableEq I] {R b B : ℝ}
variable {u : (I → V) → ℝ} {S : Finset I}

theorem row_meas (hu : Measurable u) (i : I) : Measurable (row i u) := by
  have hm : Measurable (fun z : (I → V) × V => Function.update z.1 i z.2) := by
    apply measurable_pi_lambda
    intro j
    by_cases hj : j = i
    · subst j
      simp only [Function.update_self]
      exact measurable_snd
    · simp only [Function.update_of_ne hj]
      exact (measurable_pi_apply j).comp measurable_fst
  have hf : Measurable (fun z : (I → V) × V => u (Function.update z.1 i z.2)) :=
    hu.comp hm
  have hr : StronglyMeasurable
      (fun x : I → V => ∫ t : V, u (Function.update x i t)) :=
    hf.stronglyMeasurable.integral_prod_right'
  exact hr.measurable

end Factorization

end Landau
