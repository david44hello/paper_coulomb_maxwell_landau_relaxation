-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.NLMeasure
public import Landau.NLPowerTail
public import Landau.NLExpTail
public import Landau.ExpOptimize
public import Landau.PowerOptimize

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private theorem nlCost_test {γ b : ℝ} {f : V → ℝ}
    (h : ∀ d : ℝ, 0 ≤ d → nlD γ f ≤ ENNReal.ofReal d → b ≤ d) :
    ENNReal.ofReal b ≤ nlD γ f := by
  by_cases hi : nlD γ f = ⊤
  · rw [hi]; exact le_top
  have he := ENNReal.ofReal_toReal hi
  exact (ENNReal.ofReal_le_ofReal (h _ ENNReal.toReal_nonneg he.ge)).trans he.le

/-- Theorem 3.4(b,c) from its arbitrary-cutoff bound 3.4(a). -/
theorem nonlinear_optimized {γ C : ℝ} (hc : 1 ≤ C) (hlin : nlLinear γ C) :
    StaticNL γ := by
  have hc' : 0 ≤ C := by linarith
  have hp : 0 ≤ |γ| / 2 := by positivity
  obtain ⟨c,hc0,he⟩ := nonlinear_exp_opt hp hc
  refine ⟨C,c,hc,hc0,hlin,?_,?_⟩
  · intro k hk
    have hr : 0 < k-1 := sub_pos.mpr hk
    obtain ⟨b,hb,cut⟩ := nonlinear_power_opt hp hr hc
    rw [show |γ|/2/(k-1) = |γ|/(2*(k-1)) by field_simp <;> ring] at cut
    refine ⟨b,hb,?_⟩
    intro f hf hm
    rcases (relative_nonneg hf).eq_or_lt with hz | hpos
    · simp [← hz]
    apply nlCost_test
    intro d hd hD
    apply cut _ _ _ hpos hd (nl_moment_lower hf hk hm)
    intro L hL hsmall
    have ht := nl_power_tail hf hk hm (show 0 < L by linarith) (by norm_num : (0:ℝ)<42)
    have hgood := (nl_tail_anti hf (show L / 42 ≤ L / 6 by linarith)).trans_lt
      (ht.trans_lt hsmall)
    refine (hlin f hf d hd hD L hL hgood).trans (add_le_add le_rfl ?_)
    exact (mul_le_mul_of_nonneg_left ht hc').trans (le_of_eq (by ring))
  · intro β a hβ hβ2 ha
    obtain ⟨B,hB,cut⟩ := he (β/2) a (tailFactor β a) (by positivity)
      (by linarith) ha (le_max_left _ _)
    rw [show |γ|/2/(β/2) = |γ|/β by field_simp <;> ring] at cut
    refine ⟨B,hB,?_⟩
    intro f hf hm hpos
    apply nlCost_test
    intro d hd hD
    apply cut _ _ _ hpos hd (nl_exp_lower hf ha hm)
    intro L hL hsmall
    have ht := nl_exp_tail hf hβ ha hm (show 0 < L by linarith)
    have hgood := (nl_tail_anti hf (show L / 42 ≤ L / 6 by linarith)).trans_lt
      (ht.trans_lt hsmall)
    refine (hlin f hf d hd hD L hL hgood).trans (add_le_add le_rfl ?_)
    exact (mul_le_mul_of_nonneg_left ht hc').trans (le_of_eq (by ring))

end Landau
