-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.HarmonicData

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace Harmonics
open SphereCalculus
variable {n k j : ℕ} {f g h p u : Field n} {x : Gas n} {a : ℝ}

theorem symmetric (f g : Field n) :
    pair f g = pair g f ∧ dir f g = dir g f := by
  constructor
  · unfold pair
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => mul_comm (f x) (g x)
  · unfold dir
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun x => ?_
    unfold dot
    apply Finset.sum_congr rfl
    intro i _
    exact real_inner_comm _ _

end Harmonics

end Landau
