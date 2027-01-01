-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.HardyField

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private theorem cutoff_deriv_zero {a b c t : ℝ} {χ : ℝ → ℝ}
    (hd : DifferentiableAt ℝ χ t) (hab : a < b) (ht : t ∈ Icc a b)
    (h : ∀ x ∈ Icc a b, χ x = c) :
    deriv χ t = 0 := by
  have hconst : HasDerivWithinAt (fun _ : ℝ => c) 0 (Icc a b) t :=
    (hasDerivAt_const t c).hasDerivWithinAt
  have hzero : HasDerivWithinAt χ 0 (Icc a b) t := by
    apply hconst.congr
    · intro x hx
      exact h x hx
    · exact h t ht
  have hderiv : HasDerivWithinAt χ (deriv χ t) (Icc a b) t :=
    hd.hasDerivAt.hasDerivWithinAt
  have hu := uniqueDiffOn_Icc hab t ht
  exact (hderiv.derivWithin hu).symm.trans (hzero.derivWithin hu)

theorem cutoff_slope {δ : ℝ} {χ : ℝ → ℝ} (hc : Cutoff δ χ)
    {n : ℕ} {v : Gas n} (hv : v ∈ shell n) :
    -12 * (band n δ).indicator (fun _ => (1:ℝ)) v ≤ deriv χ (collinearity v) := by
  have hv' : collinearity v ∈ Icc (0 : ℝ) 1 := collinear_bounds hv
  rcases hc with ⟨hδ, _, hs, hbound, hlo, hhi⟩
  by_cases h : v ∈ band n δ
  · rw [Set.indicator_of_mem h, mul_one]
    exact (hbound _ hv').2.1
  · rw [Set.indicator_of_notMem h, mul_zero]
    have hd : DifferentiableAt ℝ χ (collinearity v) :=
      hs.differentiable (by simp) _
    change collinearity v ∉ Icc δ (1 / 10 : ℝ) at h
    by_cases hl : collinearity v < δ
    · exact (cutoff_deriv_zero hd hδ ⟨hv'.1, hl.le⟩ hlo).ge
    · have hr : (1 / 10 : ℝ) ≤ collinearity v := by
        by_contra hn
        exact h ⟨le_of_not_gt hl, (lt_of_not_ge hn).le⟩
      exact (cutoff_deriv_zero hd (by norm_num : (1 / 10 : ℝ) < 1)
        ⟨hr, hv'.2⟩ hhi).ge

end Landau
