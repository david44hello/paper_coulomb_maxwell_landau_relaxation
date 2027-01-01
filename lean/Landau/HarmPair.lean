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

theorem pair_linear (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hh : ContDiff ℝ ∞ h) (a : ℝ) :
    pair (f + a • g) h = pair f h + a * pair g h := by
  have hfh : Integrable (fun x => f x * h x) (πN n) :=
    memLp_one_iff_integrable.mp
      (shell_bounded (hf.continuous.mul hh.continuous) 1)
  have hgh : Integrable (fun x => g x * h x) (πN n) :=
    memLp_one_iff_integrable.mp
      (shell_bounded (hg.continuous.mul hh.continuous) 1)
  simp only [pair, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc]
  rw [integral_add hfh (hgh.const_mul a), integral_const_mul]

end Harmonics

end Landau
