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

theorem dir_square (hf : ContDiff ℝ ∞ f) :
    0 ≤ dir f f ∧ round f = ENNReal.ofReal (dir f f) := by
  have hdot : ∀ z : Gas n, dot z z = energy z := by
    intro z
    simp only [dot, energy, real_inner_self_eq_norm_sq]
  have hn : ∀ x : Gas n, 0 ≤ energy (sphereGrad f x) := by
    intro x
    unfold energy
    exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hc : Continuous (fun x : Gas n => energy (sphereGrad f x)) := by
    have hg := sphereGrad_continuous hf
    unfold energy
    fun_prop
  have hi : Integrable (fun x : Gas n => energy (sphereGrad f x)) (πN n) :=
    memLp_one_iff_integrable.mp (shell_bounded hc 1)
  simp only [dir, round, hdot]
  refine ⟨integral_nonneg hn, ?_⟩
  exact (ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn)).symm

end Harmonics

end Landau
