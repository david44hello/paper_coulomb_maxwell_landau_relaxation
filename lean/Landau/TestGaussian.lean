-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.AverageRadial
public import Landau.DriftLimitBound

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private lemma exponential_radial {n : ℕ} :
    radial (n := n) (fun z => exp (aStar * z)) = expWeight 2 aStar := by
  funext x
  simp only [radial, expWeight, Real.rpow_two]

theorem exponential_test {n : ℕ} {γ : ℝ} (h : GaussianDrift γ) (hn : 2 ≤ n)
    {S : Flow n} (hl : radialLimit γ S) :
    hasGenerator S (expWeight 2 aStar) (drift γ 0 (fun z => exp (aStar*z))) ∧
    (∀ᵐ x ∂πN n, drift γ 0 (fun z => exp (aStar*z)) x ≤ 2 - aStar/10 * expWeight 2 aStar x) ∧
    MemLp (expWeight (n := n) 2 aStar) ⊤ (πN n) ∧
    ((0 : Field n) ≤ᵐ[πN n] expWeight 2 aStar) := by
  have hc : ContDiff ℝ 2 (fun z : ℝ => exp (aStar * z)) := by
    fun_prop
  rw [← exponential_radial (n := n)]
  refine ⟨(hl _ hc).1, ?_, ?_, ?_⟩
  · apply radial_upper_pass hl hc
    intro ε hε x hx
    rw [exponential_radial]
    exact (h n hn ε hε x hx).1.trans (h n hn ε hε x hx).2
  · apply shell_bounded
    change Continuous (fun x : Gas n =>
      (∑ i, exp (aStar * ‖x i‖ ^ 2)) / Count n)
    apply Continuous.div_const
    fun_prop
  · filter_upwards with x
    change 0 ≤ (∑ i, exp (aStar * ‖x i‖ ^ 2)) / Count n
    apply div_nonneg
    · exact Finset.sum_nonneg fun i _ => (Real.exp_pos _).le
    · unfold Count
      positivity

theorem exponential_pair {n : ℕ} {F : Field n} (hg : Good F) :
    pairing F (expWeight 2 aStar) = expMoment F 2 aStar := by
  rw [← exponential_radial (n := n)]
  have hc : Continuous (fun z : ℝ => exp (aStar * z)) := by
    fun_prop
  rw [pairing_radial hg hc]
  simp only [expMoment, Real.rpow_two]

end Landau
