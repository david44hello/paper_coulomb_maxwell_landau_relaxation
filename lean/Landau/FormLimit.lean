-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.InverseMoment
public import Landau.SmoothCost

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

theorem smooth_finite_form {n : ℕ} {γ : ℝ} (hγ : -4 ≤ γ) (hg : γ ≤ 0)
    {f : Field n} (hf : ContDiff ℝ ∞ f) : form γ f ≠ ⊤ :=
  finite_smooth_cost hγ hg (fun _ _ h => pair_inverse h) hf

/-- The maximal angular graph domain with the singular weight is the
increasing limit of the regularized forms. It includes the smooth core. -/
theorem monotone_limit (n : ℕ) {γ : ℝ} (hγ : -4 ≤ γ) (hg : γ ≤ 0) :
    monotoneLimit n γ :=
  ⟨fun _ h => smooth_finite_form hγ hg h, fun _ _ => monotone_form hg _⟩

end Landau
