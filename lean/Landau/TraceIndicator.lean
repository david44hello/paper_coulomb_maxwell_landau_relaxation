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

theorem indicator_error {ν : Measure Parameters} (hp : PolarProduct n ν)
    {R : ℝ} {A : Gas n → Jet n} (ha : MemLp A 2 ((flatVol n).restrict (Metric.ball 0 R))) :
    let f := fun p : Parameters × Gas n =>
      (Metric.ball (0 : Gas n) R).indicator A (affineTest p.1 p.2)
    AEStronglyMeasurable f (ν.prod (πN n)) ∧
      (∫⁻ p, ‖f p‖ₑ ^ 2 ∂ν.prod (πN n)) =
      (∫⁻ x in Metric.ball (0 : Gas n) R, ‖A x‖ₑ ^ 2 ∂flatVol n) := by
  intro f
  let s := Metric.ball (0 : Gas n) R
  let T : Parameters × Gas n → Gas n := fun p => affineTest p.1 p.2
  have hs : MeasurableSet s := Metric.isOpen_ball.measurableSet
  have ht : MeasurePreserving T (ν.prod (πN n)) (flatVol n) := hp.2.2
  have hi : AEStronglyMeasurable (s.indicator A) (flatVol n) := by
    have hA : AEStronglyMeasurable A ((flatVol n).restrict s) :=
      ha.aestronglyMeasurable
    refine (hA.stronglyMeasurable_mk.indicator hs).aestronglyMeasurable.congr ?_
    have h : ∀ᵐ x ∂flatVol n, x ∈ s → A x = hA.mk A x :=
      (ae_restrict_iff' hs).mp hA.ae_eq_mk
    filter_upwards [h] with x hx
    by_cases hxs : x ∈ s
    · simp only [Set.indicator_of_mem hxs, hx hxs]
    · simp only [Set.indicator_of_notMem hxs]
  constructor
  · exact hi.comp_quasiMeasurePreserving ht.quasiMeasurePreserving
  · let g : Gas n → ℝ≥0∞ := fun x => ‖s.indicator A x‖ₑ ^ 2
    have hg : AEMeasurable g ((ν.prod (πN n)).map T) := by
      rw [ht.map_eq]
      simp only [g, pow_two]
      exact hi.enorm.mul hi.enorm
    have heq : g = s.indicator (fun x => ‖A x‖ₑ ^ 2) := by
      funext x
      by_cases hx : x ∈ s <;> simp [g, hx]
    calc
      (∫⁻ p, ‖f p‖ₑ ^ 2 ∂ν.prod (πN n)) =
          ∫⁻ x, g x ∂(ν.prod (πN n)).map T :=
        (lintegral_map' hg ht.measurable.aemeasurable).symm
      _ = ∫⁻ x in Metric.ball (0 : Gas n) R, ‖A x‖ₑ ^ 2 ∂flatVol n := by
        rw [ht.map_eq, heq, lintegral_indicator hs]

end TraceL2

end Landau
