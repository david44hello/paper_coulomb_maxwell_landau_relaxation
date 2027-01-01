-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.WeakCore
public import Landau.PairSmooth
public import Landau.Integration

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

/-- First derivatives suffice for the skew symmetry of every
coordinate rotation. This allows one factor to be a derivative of a
twice differentiable observable. -/
theorem first_skew (n : ℕ) : SkewOne (pairDirection (n := n)) := by
  letI : IsProbabilityMeasure (πN n) := gas_probability n
  intro u v hu hv i j k
  let Y := pairDirection i j k
  have derivAt {f : Field n} (hf : ContDiff ℝ 1 f) (x : Gas n) :
      HasDerivAt (fun t => f (turn i j k t x)) (along Y f x) 0 := by
    have hd := ((hf.differentiable (by simp)) (turn i j k 0 x)).hasFDerivAt
    simpa only [Function.comp_def, turn_zero, along, Y] using
      hd.comp_hasDerivAt (0:ℝ) (turn_speed i j k x)
  have hd : ∀ x, HasDerivAt (fun t => (u * v) (turn i j k t x))
      (along Y u x * v x + u x * along Y v x) 0 := by
    intro x
    have he := (derivAt hu x).mul (derivAt hv x)
    rw [turn_zero] at he
    exact he
  have he := smooth_integral_derivative (T := turn i j k)
    (smooth_turn i j k) (turn_invariant i j k) (hu.mul hv) _ hd
  have hc {f : Field n} (hf : ContDiff ℝ 1 f) : Continuous (along Y f) :=
    (hf.continuous_fderiv (by simp)).clm_apply (direction_smooth i j k).continuous
  have h1 : Continuous (fun x => along Y u x * v x) := (hc hu).mul hv.continuous
  have h2 : Continuous (fun x => u x * along Y v x) := hu.continuous.mul (hc hv)
  rw [integral_add ((shell_bounded h1 1).integrable le_rfl)
    ((shell_bounded h2 1).integrable le_rfl)] at he
  exact eq_neg_of_add_eq_zero_left he

end Landau
