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

theorem lap_formula (ig : Integrated n) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (he : ∀ x ∈ shell n,
      roundLap f x (EuclideanSpace.basisFun (Fin 3) ℝ) = g x - rate n k * f x) :
    Solves (rate n k) g f := by
  intro v hv
  rw [ig f v hf hv]
  have hgv : Integrable (fun x => g x * v x) (πN n) :=
    memLp_one_iff_integrable.mp
      (shell_bounded (hg.continuous.mul hv.continuous) 1)
  have hfv : Integrable (fun x => f x * v x) (πN n) :=
    memLp_one_iff_integrable.mp
      (shell_bounded (hf.continuous.mul hv.continuous) 1)
  have hEq :
      (∫ x, roundLap f x (EuclideanSpace.basisFun (Fin 3) ℝ) * v x ∂πN n) =
      ∫ x, g x * v x - rate n k * (f x * v x) ∂πN n := by
    apply integral_congr_ae
    filter_upwards [gas_shell n] with y hy
    change roundLap f y (EuclideanSpace.basisFun (Fin 3) ℝ) * v y =
      g y * v y - rate n k * (f y * v y)
    rw [he y hy, sub_mul, mul_assoc]
  unfold pair
  rw [hEq, integral_sub hgv (hfv.const_mul (rate n k)),
    integral_const_mul, neg_sub]

end Harmonics

end Landau
