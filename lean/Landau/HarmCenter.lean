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

theorem remove_mean (hp : Positive n) (hr : 0 < rate n 1)
    (hr' : (rate n 1)⁻¹ = 3 * Count n / (3 * Count n - 4))
    (hf : ContDiff ℝ ∞ f) (he : round f = ENNReal.ofReal (dir f f)) :
    ENNReal.ofReal (variance (πN n) f) ≤ ENNReal.ofReal (3*Count n/(3*Count n-4)) * round f := by
  letI : IsProbabilityMeasure (πN n) := gas_probability n
  let m : ℝ := ∫ x, f x ∂πN n
  let v : Field n := fun x => f x - m
  have hfi : Integrable f (πN n) :=
    (shell_bounded hf.continuous 1).integrable le_rfl
  have hc : ContDiff ℝ ∞ (fun _ : Gas n => m) := contDiff_const
  have hv : ContDiff ℝ ∞ v := hf.sub hc
  have hzero : (∫ x, v x ∂πN n) = 0 := by
    change (∫ x, f x - m ∂πN n) = 0
    rw [integral_sub hfi (integrable_const m)]
    simp [m]
  have hpair : pair v v = variance (πN n) f := by
    simp only [pair, variance, v, m, pow_two]
  have hgrad : sphereGrad v = sphereGrad f := by
    funext y
    have hd : fderiv ℝ v y = fderiv ℝ f y := by
      change fderiv ℝ (fun x => f x - m) y = fderiv ℝ f y
      rw [fderiv_sub_const]
    unfold sphereGrad
    apply congrArg (tangentPart y)
    funext i
    unfold Landau.grad
    rw [hd]
  have hdir : dir v v = dir f f := by
    unfold dir
    rw [hgrad]
  have hbound := hp v hv hzero
  rw [hpair, hdir] at hbound
  have hi := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hr.le)
  rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul] at hi
  rw [he, ← hr', ← ENNReal.ofReal_mul (inv_nonneg.mpr hr.le)]
  exact ENNReal.ofReal_le_ofReal hi

end Harmonics

end Landau
