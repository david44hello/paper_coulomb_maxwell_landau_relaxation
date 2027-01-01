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

theorem slope_integral (h : SkewLaw n) (hu : ZeroMean u) (hv : ZeroMean v)
    {f : Field n} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ ∞ g)
    (hp : ∀ x, slope u v (fun y => f y * (g y)^2) x =
      slope u v f x * (g x)^2 + 2 * g x * f x * slope u v g x) :
    Integrable (fun y => slope u v f y * (g y)^2 + 2 * g y * f y * slope u v g y) (πN n) ∧
    (∫ y, slope u v f y * (g y)^2 + 2 * g y * f y * slope u v g y ∂πN n) = 0 := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by simp)
  have hfg : ContDiff ℝ 1 (fun y => f y * (g y)^2) :=
    hf.mul (hg1.pow 2)
  have hc : Continuous (slope u v (fun y => f y * (g y)^2)) := by
    unfold slope
    exact (hfg.continuous_fderiv (by simp)).clm_apply (wedge u v).continuous
  have heq : (fun y => slope u v f y * (g y)^2 + 2 * g y * f y * slope u v g y) =
      slope u v (fun y => f y * (g y)^2) :=
    funext fun y => (hp y).symm
  rw [heq]
  exact ⟨memLp_one_iff_integrable.mp (shell_bounded hc 1), h u v hu hv _ hfg⟩

end SphereCalculus

end Landau
