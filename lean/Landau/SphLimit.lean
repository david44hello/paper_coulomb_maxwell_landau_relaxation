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

theorem step_product {f : Field n} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ ∞ g)
    (u v x : Gas n) :
    slope u v (fun y => f y * (g y)^2) x =
      slope u v f x * (g x)^2 + 2 * g x * f x * slope u v g x := by
  have hfx : DifferentiableAt ℝ f x := hf.differentiable (by simp) x
  have hgx : DifferentiableAt ℝ g x := hg.differentiable (by simp) x
  have hprod : HasFDerivAt (fun y => f y * (g y * g y)) _ x :=
    hfx.hasFDerivAt.mul (hgx.hasFDerivAt.mul hgx.hasFDerivAt)
  simp only [slope, pow_two]
  rw [hprod.fderiv]
  simp [smul_eq_mul] <;> ring

end SphereCalculus

end Landau
