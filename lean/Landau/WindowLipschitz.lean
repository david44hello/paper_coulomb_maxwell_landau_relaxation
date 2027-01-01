-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.WindowExp

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem test_continuous {K : ℝ} {a : V → ℝ} (hk : 0 < K)
    (hb : ∀ v, |a v| ≤ K) (ha : ∀ u v : V, |a u - a v| ≤ K*‖u-v‖)
    {f : V → ℝ} (hf : Normalized f) :
    Measurable a ∧ Integrable a (lawV f) ∧ Integrable (fun v => exp (a v)) (lawV maxwellian) := by
  have hlip : LipschitzWith (Real.toNNReal K) a := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro u v
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal K hk.le]
    exact ha u v
  have hm : Measurable a := hlip.continuous.measurable
  have he : Continuous (fun v => exp (a v)) :=
    Real.continuous_exp.comp hlip.continuous
  haveI : IsProbabilityMeasure (lawV f) := law_probability hf
  haveI : IsProbabilityMeasure (lawV maxwellian) :=
    law_probability nontrivial_gaussian.1
  refine ⟨hm, ?_, ?_⟩
  · refine Integrable.of_bound hm.aestronglyMeasurable K ?_
    exact ae_of_all _ fun v => by
      simpa only [Real.norm_eq_abs] using hb v
  · refine Integrable.of_bound he.measurable.aestronglyMeasurable (exp K) ?_
    refine ae_of_all _ fun v => ?_
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self (a v)).trans (hb v))

end Landau
