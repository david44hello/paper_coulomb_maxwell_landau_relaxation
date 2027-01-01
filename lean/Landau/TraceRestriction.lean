-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SmoothApprox

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace TraceL2
variable {n : ℕ}

theorem restriction {ν : Measure Parameters} (hp : PolarProduct n ν)
    {R : ℝ} {A : Gas n → Jet n} (ha : MemLp A 2 ((flatVol n).restrict (Metric.ball 0 R))) :
    ∀ᵐ z ∂ν, (∀ x ∈ shell n, affineTest z x ∈ Metric.ball (0 : Gas n) R) →
      MemLp (fun x => A (affineTest z x)) 2 (πN n) := by
  letI : SigmaFinite ν := hp.1
  letI : IsProbabilityMeasure (πN n) := gas_probability n
  let B := Metric.ball (0 : Gas n) R
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hext : MemLp (B.indicator A) 2 (flatVol n) := by
    have hAm : AEStronglyMeasurable A ((flatVol n).restrict B) :=
      ha.aestronglyMeasurable
    have hBm : AEStronglyMeasurable (B.indicator A) (flatVol n) :=
      (aestronglyMeasurable_indicator_iff hB).mpr hAm
    have hAi : Integrable (fun x => ‖A x‖ ^ 2) ((flatVol n).restrict B) :=
      (memLp_two_iff_integrable_sq_norm hAm).mp ha
    have hBi : Integrable (B.indicator (fun x => ‖A x‖ ^ 2)) (flatVol n) :=
      (integrable_indicator_iff hB).mpr hAi
    refine (memLp_two_iff_integrable_sq_norm hBm).mpr ?_
    apply hBi.congr
    filter_upwards with x
    by_cases hx : x ∈ B
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx]
  let F : Parameters × Gas n → Jet n :=
    fun p => B.indicator A (affineTest p.1 p.2)
  have hF : MemLp F 2 (ν.prod (πN n)) :=
    hext.comp_measurePreserving hp.2.2
  have hmeas : ∀ᵐ z ∂ν,
      AEStronglyMeasurable (fun x => F (z, x)) (πN n) := by
    first
    | exact hF.aestronglyMeasurable.prodMk_left
    | exact hF.aestronglyMeasurable.prodMk_right
  have hint : Integrable (fun p => ‖F p‖ ^ 2) (ν.prod (πN n)) :=
    (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hF
  have hslice : ∀ᵐ z ∂ν,
      Integrable (fun x => ‖F (z, x)‖ ^ 2) (πN n) :=
    ((integrable_prod_iff hint.aestronglyMeasurable).mp hint).1
  filter_upwards [hmeas, hslice] with z hm hi
  intro hz
  have heq : (fun x => F (z, x)) =ᵐ[πN n] (fun x => A (affineTest z x)) := by
    filter_upwards [gas_shell n] with x hx
    exact Set.indicator_of_mem (hz x hx) A
  refine (memLp_two_iff_integrable_sq_norm (hm.congr heq)).mpr ?_
  apply hi.congr
  filter_upwards [heq] with x hx
  exact congrArg (fun y : Jet n => ‖y‖ ^ 2) hx

end TraceL2

end Landau
