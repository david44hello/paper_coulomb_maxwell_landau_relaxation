-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.FormSlope

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace FormSlope
variable {n : ℕ} {Q : Field n → ℝ≥0∞} {S : Flow n} {f g u : Field n} {t : ℝ}

theorem mean_step (p : ℝ → ℝ) (p' : ℝ → ℝ) (b K : ℝ)
    (hz : ContinuousWithinAt p (Ici 0) 0)
    (hd : ∀ t : ℝ, 0 < t → HasDerivAt p (p' t) t) (ht : 0 < t)
    (hb : ∀ s ∈ Ioo (0:ℝ) t, |p' s - b| ≤ K) :
    |(p t - p 0)/t - b| ≤ K := by
  have hc : ContinuousOn p (Icc (0 : ℝ) t) := by
    intro x hx
    rcases lt_or_eq_of_le hx.1 with hpos | heq
    · exact (hd x hpos).continuousAt.continuousWithinAt
    · subst x
      exact hz.mono (fun _ hy => hy.1)
  have hder : ∀ x ∈ Ioo (0 : ℝ) t, HasDerivAt p (p' x) x :=
    fun x hx => hd x hx.1
  obtain ⟨s, hs, heq⟩ := exists_hasDerivAt_eq_slope p p' ht hc hder
  have h := hb s hs
  rw [heq] at h
  simpa only [slope_def_field, sub_zero] using h

end FormSlope

end Landau
