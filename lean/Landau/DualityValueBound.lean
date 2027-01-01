-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.DualityScalar

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Duality

variable {f a b : V → ℝ} {K L ε r : ℝ} {μ ν : Measure V}

private lemma below_integrable [IsFiniteMeasure μ]
    (hm : Measurable a) (ha : Below K a) :
    Integrable a μ := by
  refine (integrable_const K).mono' hm.aestronglyMeasurable ?_
  exact ae_of_all μ fun x => by
    simpa only [Real.norm_eq_abs] using ha x

private lemma below_exp_integrable [IsFiniteMeasure μ]
    (hm : Measurable a) (ha : Below K a) :
    Integrable (fun x => exp (a x)) μ := by
  refine below_integrable (K := exp K) (Real.continuous_exp.measurable.comp hm) ?_
  intro x
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr ((le_abs_self (a x)).trans (ha x))

theorem approx_value [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hk : 0 < K) (hma : Measurable a) (hmb : Measurable b)
    (ha : Below K a) (hb : Below K b)
    (h1 : (∫ x, |a x - b x| ∂μ) ≤ ε) (h2 : (∫ x, |a x - b x| ∂ν) ≤ ε) :
    value μ ν a - (1+exp K)*ε ≤ value μ ν b := by
  have iaμ : Integrable a μ := below_integrable hma ha
  have ibμ : Integrable b μ := below_integrable hmb hb
  have iaν : Integrable a ν := below_integrable hma ha
  have ibν : Integrable b ν := below_integrable hmb hb
  have iea : Integrable (fun x => exp (a x)) ν :=
    below_exp_integrable hma ha
  have ieb : Integrable (fun x => exp (b x)) ν :=
    below_exp_integrable hmb hb
  have hμ : (∫ x, a x ∂μ) - (∫ x, b x ∂μ) ≤ ε := by
    rw [← integral_sub iaμ ibμ]
    exact (integral_mono (iaμ.sub ibμ) (iaμ.sub ibμ).abs
      (fun x => le_abs_self (a x - b x))).trans h1
  have hν : (∫ x, exp (b x) ∂ν) - (∫ x, exp (a x) ∂ν) ≤ exp K * ε := by
    rw [← integral_sub ieb iea]
    calc
      (∫ x, exp (b x) - exp (a x) ∂ν)
          ≤ ∫ x, exp K * |a x - b x| ∂ν := by
            refine integral_mono (ieb.sub iea)
              ((iaν.sub ibν).abs.const_mul (exp K)) ?_
            intro x
            change exp (b x) - exp (a x) ≤ exp K * |a x - b x|
            refine (le_abs_self _).trans ?_
            rw [abs_sub_comm (exp (b x)) (exp (a x))]
            exact exp_slope (ha x) (hb x)
      _ = exp K * (∫ x, |a x - b x| ∂ν) := by
            rw [integral_const_mul]
      _ ≤ exp K * ε := mul_le_mul_of_nonneg_left h2 (Real.exp_pos K).le
  unfold value
  linarith only [hμ, hν]

end Duality

end Landau
