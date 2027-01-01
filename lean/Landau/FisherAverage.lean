-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Signature

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem derivative_mean_sqrt {E : Type} [MeasurableSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] (r d : E → ℝ) (g : ℝ → ℝ)
    (hr : Integrable (fun x => r x ^ 2) μ)
    (hd : Integrable (fun x => d x ^ 2) μ)
    (hi : Integrable (fun x => r x * d x) μ)
    (h0 : g 0 = ∫ x, r x ^ 2 ∂μ) (hp : 0 < g 0)
    (hg : HasDerivAt g (2 * ∫ x, r x * d x ∂μ) 0) :
    (deriv (fun t => √(g t)) 0)^2 ≤ ∫ x, d x ^ 2 ∂μ := by
  have key : ∀ a : ℝ, 0 ≤ (∫ x, d x ^ 2 ∂μ) - 2 * a * (∫ x, r x * d x ∂μ)
      + a ^ 2 * g 0 := by
    intro a
    have e0 : Integrable (fun x => 2 * a * (r x * d x)) μ := hi.const_mul (2 * a)
    have e1 : Integrable (fun x => d x ^ 2 - 2 * a * (r x * d x)) μ := hd.sub e0
    have e2 : Integrable (fun x => a ^ 2 * r x ^ 2) μ := hr.const_mul (a ^ 2)
    have h1 : ∀ x, (d x - a * r x) ^ 2
        = d x ^ 2 - 2 * a * (r x * d x) + a ^ 2 * r x ^ 2 := fun x => by ring
    have hE : ∫ x, (d x - a * r x) ^ 2 ∂μ
        = (∫ x, d x ^ 2 ∂μ) - 2 * a * (∫ x, r x * d x ∂μ) + a ^ 2 * g 0 := by
      simp only [h1]
      rw [integral_add e1 e2, integral_sub hd e0, integral_const_mul,
        integral_const_mul, ← h0]
    rw [← hE]
    exact integral_nonneg (fun x => sq_nonneg _)
  have hs : HasDerivAt (fun t => √(g t))
      ((2 * ∫ x, r x * d x ∂μ) / (2 * √(g 0))) 0 := hg.sqrt hp.ne'
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b * g 0 = ∫ x, r x * d x ∂μ :=
    ⟨(∫ x, r x * d x ∂μ) / g 0, div_mul_cancel₀ _ hp.ne'⟩
  have h := mul_nonneg hp.le (key b)
  rw [hs.deriv, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0), div_pow,
    Real.sq_sqrt hp.le, div_le_iff₀ hp]
  rw [← hb] at h ⊢
  nlinarith [h]

end Landau
