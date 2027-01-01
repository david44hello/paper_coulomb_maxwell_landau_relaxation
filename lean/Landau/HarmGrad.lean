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

private lemma grad_linear (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (a : ℝ) (x : Gas n) :
    grad (f + a • g) x = grad f x + a • grad g x := by
  have df : DifferentiableAt ℝ f x := hf.differentiable (by simp) x
  have dg : DifferentiableAt ℝ g x := hg.differentiable (by simp) x
  have hd : HasFDerivAt (f + a • g)
      (fderiv ℝ f x + a • fderiv ℝ g x) x :=
    df.hasFDerivAt.add (dg.hasFDerivAt.const_smul a)
  unfold grad
  rw [hd.fderiv]
  ext i k <;> rfl

private lemma tangentPart_linear (x v w : Gas n) (a : ℝ) :
    tangentPart x (v + a • w) = tangentPart x v + a • tangentPart x w := by
  funext i
  simp only [tangentPart, center, Pi.add_apply, Pi.smul_apply,
    inner_add_right, inner_smul_right, Finset.sum_add_distrib,
    ← Finset.smul_sum, ← Finset.mul_sum, div_eq_mul_inv]
  module

theorem tangent_linear (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (a : ℝ) (x : Gas n) :
    sphereGrad (f + a • g) x = sphereGrad f x + a • sphereGrad g x := by
  unfold sphereGrad
  rw [grad_linear hf hg a x, tangentPart_linear]

end Harmonics

end Landau
