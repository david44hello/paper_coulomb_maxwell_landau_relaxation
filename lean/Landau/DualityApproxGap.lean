-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.DualityDefs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Duality

variable {f a b : V → ℝ} {K L ε r : ℝ} {μ ν : Measure V}

theorem trim_uniform_error [IsProbabilityMeasure μ] {g u : V → ℝ}
    (ha : Measurable a) (hb : Below K a) (hk : 0 < K) (hg : Continuous g)
    (hu : Continuous u) (hu' : Below K u)
    (htrim : ∀ x y : ℝ, |x| ≤ K → |x - trim K y| ≤ |x-y|)
    (he : 0 < ε) (h1 : (∫ x, |a x - g x| ∂μ) ≤ ε)
    (hi : Integrable g μ) (h2 : ∀ x, |u x - trim K (g x)| ≤ ε) :
    (∫ x, |a x - u x| ∂μ) ≤ ε+ε := by
  have hbounded (w : V → ℝ) (hw : Measurable w) (hw' : Below K w) :
      Integrable w μ := by
    refine (integrable_const K).mono' hw.aestronglyMeasurable ?_
    exact ae_of_all μ fun x => by
      simpa only [Real.norm_eq_abs] using hw' x
  have hai : Integrable a μ := hbounded a ha hb
  have hui : Integrable u μ := hbounded u hu.measurable hu'
  have hau : Integrable (fun x => |a x - u x|) μ := (hai.sub hui).abs
  have hag : Integrable (fun x => |a x - g x|) μ := (hai.sub hi).abs
  have hle (x : V) : |a x - u x| ≤ |a x - g x| + ε := by
    calc
      |a x - u x| ≤ |a x - trim K (g x)| + |trim K (g x) - u x| :=
        abs_sub_le _ _ _
      _ ≤ |a x - g x| + ε := by
        rw [abs_sub_comm (trim K (g x)) (u x)]
        exact add_le_add (htrim (a x) (g x) (hb x)) (h2 x)
  calc
    (∫ x, |a x - u x| ∂μ) ≤ ∫ x, |a x - g x| + ε ∂μ :=
      integral_mono hau (hag.add (integrable_const ε)) hle
    _ = (∫ x, |a x - g x| ∂μ) + ε := by
      rw [integral_add hag (integrable_const ε), integral_const]
      simp [Measure.real]
    _ ≤ ε + ε := add_le_add_left h1 ε

end Duality

end Landau
