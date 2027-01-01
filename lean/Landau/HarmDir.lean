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

private theorem dir_integrable_aux {p q : Field n}
    (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) :
    Integrable (fun x => dot (sphereGrad p x) (sphereGrad q x)) (πN n) := by
  have hp' := sphereGrad_continuous hp
  have hq' := sphereGrad_continuous hq
  have hc : Continuous (fun x => dot (sphereGrad p x) (sphereGrad q x)) := by
    unfold dot
    fun_prop
  exact memLp_one_iff_integrable.mp (shell_bounded hc 1)

theorem dir_linear (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hh : ContDiff ℝ ∞ h) (a : ℝ)
    (he : ∀ x, sphereGrad (f + a • g) x = sphereGrad f x + a • sphereGrad g x) :
    dir (f + a • g) h = dir f h + a * dir g h := by
  have hd (x : Gas n) :
      dot (sphereGrad (f + a • g) x) (sphereGrad h x) =
        dot (sphereGrad f x) (sphereGrad h x) +
          a * dot (sphereGrad g x) (sphereGrad h x) := by
    rw [he x]
    simp only [dot, Pi.add_apply, Pi.smul_apply, inner_add_left,
      real_inner_smul_left, Finset.sum_add_distrib, Finset.mul_sum]
  unfold dir
  simp only [hd]
  rw [integral_add (dir_integrable_aux hf hh)
    ((dir_integrable_aux hg hh).const_mul a), integral_const_mul]

end Harmonics

end Landau
