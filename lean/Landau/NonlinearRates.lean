-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.NLNormalize
public import Landau.NLPolynomial
public import Landau.NLHeat
public import Landau.NLUniform
public import Landau.NLStatic
public import Landau.ExpPoint

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

/-- Corollary 5.7 from Theorem 3.4. -/
theorem nonlinear_rates {γ : ℝ} (hg : γ < 0) (hs : StaticNL γ) :
    (∀ l, 2+|γ| < l → AlgebraicNL γ l ((l-2-|γ|)/|γ|)) ∧
    (∀ l, 2 < l → UniformNL γ l) ∧
    (∀ β a, 0 < β → β ≤ 2 → 0 < a → StretchedNL γ a β (β/(β+|γ|))) := by
  refine ⟨?_,fun _ hl => nonlinear_uniform_decay hg hl hs,?_⟩
  · intro l hl
    apply nonlinear_power_decay hg hl hs (fun _ hf => relative_nonneg hf)
    intro f hf hfin
    have hh : 1 < l/2 := by linarith [abs_nonneg γ]
    have hm := nl_moment_lower hf hh
    rw [show 2 * (l/2) = l by ring] at hm
    exact hm hfin
  · intro β a hb hb' ha
    exact nonlinear_exp_decay hg ha hb hb' hs (fun _ hf => relative_nonneg hf)
      (fun _ hf => nl_exp_lower hf ha)

theorem nonlinear_coulomb (hs : StaticNL (-3)) :
    (∀ l : ℝ, 5 < l → AlgebraicNL (-3) l ((l-5)/3) ∧
      (2*l^2-25*l+57)/(9*(l-2)) < (l-5)/3) ∧
    (∀ β a, 0 < β → β ≤ 2 → 0 < a → StretchedNL (-3) a β (β/(3+β))) := by
  obtain ⟨hp,_,he⟩ := nonlinear_rates (by norm_num : (-3:ℝ) < 0) hs
  constructor
  · intro l hl
    refine ⟨?_,(cdh_comparison hl).2⟩
    have h := hp l (by norm_num; linarith)
    rwa [show (l-2-|(-3:ℝ)|)/|(-3:ℝ)| = (l-5)/3 by norm_num; ring] at h
  · intro β a hb hb' ha
    rw [show (3:ℝ)+β = β+|(-3:ℝ)| by norm_num; ring]
    exact he β a hb hb' ha

end Landau
