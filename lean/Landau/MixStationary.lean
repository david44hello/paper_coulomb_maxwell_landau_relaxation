-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Mixing

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

variable {n : ℕ}

def ShellInvariance (n : ℕ) : Prop :=
  ∀ U : ParticleOp n, labelOrthogonal U → MeasurePreserving (act U) (πN n) (πN n)

theorem kernel_probability (R : Mixing n) (x : Gas n) : IsProbabilityMeasure (R.kernel x) := by
  have := R.prob
  constructor
  rw [Mixing.kernel, Measure.map_apply (act_eval_meas _) MeasurableSet.univ,
    preimage_univ,measure_univ]

theorem kernel_support (R : Mixing n) :
    ∀ᵐ x ∂πN n, ∀ᵐ y ∂R.kernel x, y ∈ shell n ∧ collinearity y = collinearity x := by
  filter_upwards [gas_shell n] with x hx
  have hm : MeasurableSet {y : Gas n | y ∈ shell n ∧ collinearity y = collinearity x} :=
    (shell_compact n).measurableSet.inter
      (measurableSet_eq_fun (measurable_collinearity n) measurable_const)
  apply (ae_map_iff (act_eval_meas x).aemeasurable hm).mpr
  filter_upwards [R.support] with U hU
  refine ⟨act_shell hU hx,?_⟩
  unfold collinearity
  simp_rw [act_covariance U hU x]

theorem kernel_stationary (R : Mixing n) (hi : ShellInvariance n)
    (f : Gas n → ℝ≥0∞) (hf : Measurable f) :
    Measurable (avgNN R.kernel f) ∧ (∫⁻ x, avgNN R.kernel f x ∂πN n) = ∫⁻ x, f x ∂πN n := by
  haveI hμ := R.prob
  haveI hπ := gas_probability n
  have hμ' : SFinite R.μ := finite_probability R.μ R.prob
  let G := fun U x => f (act U x)
  have hG : Measurable (Function.uncurry G) := hf.comp (act_smooth n).continuous.measurable
  have he : avgNN R.kernel f = fun x => ∫⁻ U, G U x ∂R.μ := by
    funext x
    exact lintegral_map hf (act_eval_meas x)
  rw [he]
  refine ⟨hG.lintegral_prod_left,?_⟩
  have h : (fun U => ∫⁻ x, G U x ∂πN n) =ᵐ[R.μ] fun _ => ∫⁻ x, f x ∂πN n := by
    filter_upwards [R.support] with U hU
    have hp := hi U hU
    have he' := lintegral_map (μ := πN n) hf hp.measurable
    rw [hp.map_eq] at he'
    exact he'.symm
  rw [← lintegral_lintegral_swap hG.aemeasurable,lintegral_congr_ae h,lintegral_const,
    measure_univ,mul_one]

end Landau
