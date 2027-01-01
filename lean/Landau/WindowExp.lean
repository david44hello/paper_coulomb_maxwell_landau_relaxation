-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BlockTest
public import Landau.NLNormalize

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

theorem window_exp {a : V → ℝ} (hm : Measurable a)
    (hi : Integrable (fun v => exp (a v)) (lawV maxwellian))
    (ha : (∫ v, exp (a v) ∂lawV maxwellian) ≤ 1)
    (n : ℕ) (r : ℝ) :
    exp (Count n * r) * (sampleLaw n maxwellian).real (testSet n a r) ≤ 1 := by
  letI : IsProbabilityMeasure (lawV maxwellian) :=
    law_probability nontrivial_gaussian.1
  letI : IsProbabilityMeasure (sampleLaw n maxwellian) := by
    unfold sampleLaw
    infer_instance
  have hpos : 0 < ∫ v, exp (a v) ∂lawV maxwellian := by
    have hs : Function.support (fun v : V => exp (a v)) = Set.univ := by
      ext v
      simp [Function.mem_support, (Real.exp_pos (a v)).ne']
    apply (integral_pos_iff_support_of_nonneg
      (fun v => (Real.exp_pos (a v)).le) hi).2
    rw [hs, measure_univ]
    exact zero_lt_one
  have hprod :
      (∫ x : Gas n, exp (∑ i, a (x i)) ∂sampleLaw n maxwellian) =
        (∫ v, exp (a v) ∂lawV maxwellian) ^ (n + 2) := by
    calc
      _ = ∏ _i : Idx n, (∫ v, exp (a v) ∂lawV maxwellian) := by
        simp only [sampleLaw, Real.exp_sum]
        exact integral_fintype_prod_eq_prod
          (μ := fun _ : Idx n => lawV maxwellian)
          (fun _ : Idx n => fun v : V => exp (a v))
      _ = _ := by
        simp only [Finset.prod_const, Finset.card_univ, Idx, Fintype.card_fin]
  have hint : Integrable (fun x : Gas n => exp (∑ i, a (x i)))
      (sampleLaw n maxwellian) := by
    by_contra hnot
    have hz := integral_undef hnot
    rw [hprod] at hz
    exact (pow_pos hpos (n + 2)).ne' hz
  have hs : MeasurableSet (testSet n a r) := by
    unfold testSet
    apply measurableSet_le measurable_const
    unfold empirical
    fun_prop
  have hc : 0 < Count n := by
    unfold Count
    positivity
  calc
    _ = ∫ _x in testSet n a r, exp (Count n * r) ∂sampleLaw n maxwellian := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ x in testSet n a r, exp (∑ i, a (x i)) ∂sampleLaw n maxwellian := by
      refine setIntegral_mono_on (integrable_const _).integrableOn
        hint.integrableOn hs ?_
      intro x hx
      change r ≤ (∑ i, a (x i)) / Count n at hx
      apply Real.exp_le_exp.mpr
      rw [mul_comm]
      exact (le_div_iff₀ hc).mp hx
    _ ≤ ∫ x, exp (∑ i, a (x i)) ∂sampleLaw n maxwellian := by
      exact setIntegral_le_integral hint
        (Eventually.of_forall fun x => (Real.exp_pos _).le)
    _ ≤ 1 := by
      rw [hprod]
      exact pow_le_one₀ hpos.le ha

end Landau
