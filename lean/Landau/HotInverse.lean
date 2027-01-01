-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Translated

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

theorem cold_rotation {n : ℕ} (u : V) {T : ℝ} (hT : 0 < T)
    (f : Field n) (hf : Differentiable ℝ f) (x : Gas n) (i j : Idx n) :
    rotation (f ∘ cold u T) i j x = rotation f i j (cold u T x) := by
  have hc : Differentiable ℝ (cold (n := n) u T) := by
    unfold cold
    fun_prop
  have hcomp : (f ∘ cold u T) ∘ affine u T = f := by
    funext y
    change f (cold u T (affine u T y)) = f y
    exact congrArg f (affine_inverse u hT y)
  have hrot := affine_rotation u hT (f ∘ cold u T) (hf.comp hc)
    (cold u T x) i j
  rw [hcomp, inverse_cold u hT x] at hrot
  exact hrot.symm

end Landau
