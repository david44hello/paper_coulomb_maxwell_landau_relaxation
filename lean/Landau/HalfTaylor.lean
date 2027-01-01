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

theorem taylor (a b c : ℝ) :
    (∀ x : ℝ, HasDerivAt (fun t : ℝ => a + b*t + c*t^2/2) (b+c*x) x) ∧
    (∀ x : ℝ, HasDerivAt (fun t : ℝ => b + c*t) c x) := by
  constructor
  · intro x
    have ht : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id' x
    have ha := hasDerivAt_const x a
    have hb := hasDerivAt_const x b
    have hc := hasDerivAt_const x c
    convert (ha.add (hb.mul ht)).add ((hc.mul (ht.pow 2)).div_const (2 : ℝ))
      using 1 <;> ring
  · intro x
    have ht : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id' x
    have hb := hasDerivAt_const x b
    have hc := hasDerivAt_const x c
    convert hb.add (hc.mul ht) using 1 <;> ring

end HalfProfile

end Landau
