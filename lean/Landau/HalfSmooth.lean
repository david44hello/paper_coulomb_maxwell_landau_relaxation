-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Signature

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace HalfProfile

theorem smooth {f u v : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (u x) x)
    (hu : ∀ x, HasDerivAt u (v x) x) (hv : Continuous v) : ContDiff ℝ 2 f := by
  change ContDiff ℝ (1+1) f
  rw [contDiff_succ_iff_deriv,funext (fun x => (hf x).deriv),contDiff_one_iff_deriv,
    funext (fun x => (hu x).deriv)]
  exact ⟨fun x => (hf x).differentiableAt,by simp,fun x => (hu x).differentiableAt,hv⟩

end HalfProfile

end Landau
