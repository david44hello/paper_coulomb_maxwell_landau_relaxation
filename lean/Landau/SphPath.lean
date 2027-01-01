-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SphereData

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace SphereCalculus
variable {n : ℕ} {x u v : Gas n} {q g : Field n} {b : ℝ → ℝ}
variable {ι : Type} [Fintype ι] {w : ι → Gas n}

theorem field_integral {T : ℝ → Gas n → Gas n}
    (hc : ContDiff ℝ 1 (fun p : ℝ × Gas n => T p.1 p.2))
    (hi : ∀ t, MeasurePreserving (T t) (πN n) (πN n))
    (hz : ∀ x, T 0 x = x)
    (hd : ∀ x, HasDerivAt (fun t => T t x) (wedge u v x) 0)
    (f : Field n) (hf : ContDiff ℝ 1 f) :
    (∫ x, slope u v f x ∂πN n) = 0 := by
  refine smooth_integral_derivative (T := T) hc hi hf (slope u v f) ?_
  intro x
  have houter : HasFDerivAt f (fderiv ℝ f x) (T 0 x) := by
    rw [hz x]
    exact (hf.differentiable one_ne_zero x).hasFDerivAt
  exact houter.comp_hasDerivAt (0 : ℝ) (hd x)

end SphereCalculus

end Landau
