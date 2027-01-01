-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.TurnDerivative
public import Landau.Invariant
public import Landau.Differentiation
public import Landau.FluxMeas

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
variable {n : ℕ}

theorem angular_derivative (i j : Idx n) (k : Fin 3) (x : Gas n)
    {f : Field n} (hf : ContDiff ℝ ∞ f) :
    HasDerivAt (fun t => f (turn i j k t x)) (rotation f i j x k) 0 := by
  have hd := ((hf.differentiable (by simp)) (turn i j k 0 x)).hasFDerivAt
  simpa only [Function.comp_def, turn_zero, rotation_speed] using
    hd.comp_hasDerivAt (0:ℝ) (turn_speed i j k x)

/-- Each of the three coordinate rotations for a pair is skew-adjoint on
smooth shell functions. -/
theorem angular_ibp (n : ℕ) : IBP n := by
  intro u v hu hv i j k
  have hd : ∀ x, HasDerivAt (fun t => (u * v) (turn i j k t x))
      (rotation u i j x k * v x + u x * rotation v i j x k) 0 := by
    intro x
    have he := (angular_derivative i j k x hu).mul (angular_derivative i j k x hv)
    rw [turn_zero] at he
    exact he
  have he := smooth_integral_derivative (T := turn i j k)
    (smooth_turn i j k) (turn_invariant i j k) ((hu.mul hv).of_le (by simp)) _ hd
  have h1 : Continuous (fun x => rotation u i j x k * v x) :=
    ((EuclideanSpace.proj k).continuous.comp (rotation_cont hu i j)).mul hv.continuous
  have h2 : Continuous (fun x => u x * rotation v i j x k) :=
    hu.continuous.mul ((EuclideanSpace.proj k).continuous.comp (rotation_cont hv i j))
  have := gas_probability n
  rw [integral_add ((shell_bounded h1 1).integrable le_rfl)
    ((shell_bounded h2 1).integrable le_rfl)] at he
  exact eq_neg_of_add_eq_zero_left he

end Landau
