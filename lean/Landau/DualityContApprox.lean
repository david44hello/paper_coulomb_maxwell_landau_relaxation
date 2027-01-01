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

theorem continuous_approx [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hm : Measurable a)
    (hk : 0 < K) (hb : Below K a) (he : 0 < ε) :
    ∃ g : V → ℝ, HasCompactSupport g ∧ Continuous g ∧
      (∫ x, |a x - g x| ∂μ) ≤ ε ∧ (∫ x, |a x - g x| ∂ν) ≤ ε := by
  have ha (ρ : Measure V) [IsFiniteMeasure ρ] : Integrable a ρ := by
    refine (integrable_const (μ := ρ) K).mono' hm.aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => (Real.norm_eq_abs (a x)).le.trans (hb x)
  first
  | obtain ⟨g, hg⟩ :=
      (ha (μ + ν)).exists_hasCompactSupport_integral_sub_le he
  | obtain ⟨g, hg⟩ :=
      (ha (μ + ν)).exists_hasCompactSupport_integral_sub_le ε he
  have hgs : HasCompactSupport g := by tauto
  have hgc : Continuous g := by tauto
  have hsum : (∫ x, ‖a x - g x‖ ∂(μ + ν)) ≤ ε := by
    first
    | tauto
    | rw [show (fun x => ‖a x - g x‖) = (fun x => ‖g x - a x‖) from
        funext fun x => norm_sub_rev _ _]
      tauto
  simp only [Real.norm_eq_abs] at hsum
  have herr (ρ : Measure V) [IsFiniteMeasure ρ] :
      Integrable (fun x => |a x - g x|) ρ :=
    ((ha ρ).sub (hgc.integrable_of_hasCompactSupport hgs)).abs
  rw [integral_add_measure (herr μ) (herr ν)] at hsum
  have hnonneg (ρ : Measure V) : 0 ≤ ∫ x, |a x - g x| ∂ρ :=
    integral_nonneg fun x => abs_nonneg _
  exact ⟨g, hgs, hgc,
    (le_add_of_nonneg_right (hnonneg ν)).trans hsum,
    (le_add_of_nonneg_left (hnonneg μ)).trans hsum⟩

end Duality

end Landau
