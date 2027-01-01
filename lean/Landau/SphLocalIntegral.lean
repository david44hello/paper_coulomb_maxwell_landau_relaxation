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

theorem local_integral (u v : Gas n) {f F : Field n}
    (he : ∀ x ∈ shell n, F =ᶠ[𝓝 x] f)
    (h : Integrable (fun y => slope u v F y * (g y)^2 + 2 * g y * F y * slope u v g y) (πN n) ∧
      (∫ y, slope u v F y * (g y)^2 + 2 * g y * F y * slope u v g y ∂πN n) = 0) :
    Integrable (fun y => slope u v f y * (g y)^2 + 2 * g y * f y * slope u v g y) (πN n) ∧
    (∫ y, slope u v f y * (g y)^2 + 2 * g y * f y * slope u v g y ∂πN n) = 0 := by
  have hae :
      (fun y => slope u v F y * (g y)^2 + 2 * g y * F y * slope u v g y) =ᵐ[πN n]
      (fun y => slope u v f y * (g y)^2 + 2 * g y * f y * slope u v g y) := by
    filter_upwards [gas_shell n] with y hy
    have hloc := he y hy
    have hd : fderiv ℝ F y = fderiv ℝ f y := by
      apply Filter.EventuallyEq.fderiv_eq
      exact hloc
    simp only [slope, hd, hloc.eq_of_nhds]
  exact ⟨h.1.congr hae, (integral_congr_ae hae.symm).trans h.2⟩

end SphereCalculus

end Landau
