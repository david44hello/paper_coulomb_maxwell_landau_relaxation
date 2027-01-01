-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Projection
public import Landau.NormalDensity

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
variable {n : ℕ}

theorem grad_continuous {f : Field n} (hf : ContDiff ℝ ∞ f) :
    Continuous (grad f) := by
  apply continuous_pi
  intro i
  let e : V ≃L[ℝ] (Fin 3 → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  have hd : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  have hc : Continuous (fun x : Gas n => fun k : Fin 3 =>
      fderiv ℝ f x (Pi.single i (EuclideanSpace.single k 1))) :=
    continuous_pi fun _ => hd.clm_apply continuous_const
  exact e.symm.continuous.comp hc

theorem sphereGrad_continuous {f : Field n} (hf : ContDiff ℝ ∞ f) :
    Continuous (sphereGrad f) := by
  have hg := grad_continuous hf
  unfold sphereGrad tangentPart center
  fun_prop

theorem reduced_continuous {f : Field n} (hf : ContDiff ℝ ∞ f) :
    Continuous (fun x => reducedAt x (sphereGrad f x)) := by
  have hg := sphereGrad_continuous hf
  unfold reducedAt
  fun_prop

def realEnergy (f : Field n) := ∫ x, reducedAt x (sphereGrad f x) ∂πN n

theorem energy_nonneg (f : Field n) : 0 ≤ realEnergy f :=
  integral_nonneg_of_ae (by
    filter_upwards [gas_shell n] with x hx
    exact reduced_nonneg hx _)

theorem reduced_integral {f : Field n} (hf : ContDiff ℝ ∞ f) :
    reduced f = ENNReal.ofReal (realEnergy f) := by
  have := gas_probability n
  symm
  exact ofReal_integral_eq_lintegral_ofReal
    ((shell_bounded (reduced_continuous hf) 1).integrable le_rfl)
    (by filter_upwards [gas_shell n] with x hx; exact reduced_nonneg hx _)

theorem variance_integral {f : Field n} (hf : Continuous f) :
    ENNReal.ofReal (variance (πN n) f) =
      ∫⁻ x, ENNReal.ofReal ((f x - ∫ y, f y ∂πN n)^2) ∂πN n := by
  have := gas_probability n
  exact ofReal_integral_eq_lintegral_ofReal
    ((shell_bounded ((hf.sub continuous_const).pow 2) 1).integrable le_rfl)
    (Eventually.of_forall fun _ => sq_nonneg _)

end Landau
