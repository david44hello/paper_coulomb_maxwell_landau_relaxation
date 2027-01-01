-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.CoreSupport

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace ClosureForm
variable {n : ℕ} {q : Field n → ℝ≥0∞}

private lemma polynomial_primitive (p : Polynomial ℝ) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ F 0 = 0 ∧
      ∀ x : ℝ, HasDerivAt F (p.eval x) x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨F, hF, hF0, dF⟩ := hp
    obtain ⟨G, hG, hG0, dG⟩ := hq
    refine ⟨fun x => F x + G x, hF.add hG, by simp [hF0, hG0], ?_⟩
    intro x
    rw [Polynomial.eval_add]
    exact (dF x).add (dG x)
  | monomial n a =>
    refine ⟨fun x : ℝ => (a / ((n : ℝ) + 1)) * x ^ (n + 1),
      by fun_prop, by simp, ?_⟩
    intro x
    have hpow : HasDerivAt (fun t : ℝ => t ^ (n + 1))
        (((n : ℝ) + 1) * x ^ n) x := by
      have hfun : ((fun t : ℝ => t) ^ (n + 1)) =
          (fun t : ℝ => t ^ (n + 1)) := by
        funext t
        simp only [Pi.pow_apply]
      simpa [hfun] using (hasDerivAt_id' x).pow (n + 1)
    have h := hpow.const_mul (a / ((n : ℝ) + 1))
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [← mul_assoc, div_mul_cancel₀ _ hn] at h
    rw [Polynomial.eval_monomial]
    exact h

private lemma polynomial_approx_deriv {φ : ℝ → ℝ}
    (hc : Continuous (deriv φ)) {M δ : ℝ} (hδ : 0 < δ) :
    ∃ p : Polynomial ℝ, ∀ x ∈ Icc 0 M,
      |p.eval x - deriv φ x| < δ := by
  have hcont : ContinuousOn (deriv φ) (Icc 0 M) := hc.continuousOn
  apply exists_polynomial_near_of_continuousOn <;> assumption

private lemma primitive_error {g g' : ℝ → ℝ} {M δ : ℝ}
    (hM : 0 < M) (hδ : 0 < δ) (h0 : g 0 = 0)
    (hd : ∀ x, HasDerivAt g (g' x) x)
    (hb : ∀ x ∈ Icc 0 M, |g' x| < δ) :
    ∀ x ∈ Icc 0 M, |g x| ≤ δ * M := by
  intro x hx
  have hn : ∀ t ∈ Icc 0 M, ‖g' t‖ ≤ δ := by
    intro t ht
    rw [Real.norm_eq_abs]
    exact (hb t ht).le
  have hw : ∀ t ∈ Icc 0 M, HasDerivWithinAt g (g' t) (Icc 0 M) t :=
    fun t _ => (hd t).hasDerivWithinAt
  have hz : (0 : ℝ) ∈ Icc 0 M := ⟨le_rfl, hM.le⟩
  have he := (convex_Icc (0 : ℝ) M).norm_image_sub_le_of_norm_hasDerivWithin_le
    hw hn hz hx
  simp only [h0, sub_zero, zero_sub, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg hx.1] at he
  exact he.trans (mul_le_mul_of_nonneg_left hx.2 hδ.le)

private lemma approximate_at_scale {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    {M δ : ℝ} (hM : 0 < M) (hδ : 0 < δ) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧
      (∀ x ∈ Icc 0 M, |ψ x - φ x| ≤ δ * M) ∧
      (∀ x ∈ Icc 0 M, |deriv ψ x - deriv φ x| < δ) := by
  have hφ₁ : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  obtain ⟨hdφ, hcφ⟩ := contDiff_one_iff_deriv.mp hφ₁
  obtain ⟨p, hp⟩ := polynomial_approx_deriv (M := M) hcφ hδ
  obtain ⟨F, hF, hF0, dF⟩ := polynomial_primitive p
  let ψ : ℝ → ℝ := fun x => F x + φ 0
  have hψ : ContDiff ℝ ∞ ψ := hF.add contDiff_const
  have dψ : ∀ x, HasDerivAt ψ (p.eval x) x :=
    fun x => (dF x).add_const (φ 0)
  have hψ0 : ψ 0 = φ 0 := by simp [ψ, hF0]
  refine ⟨ψ, hψ, ?_, ?_⟩
  · have hd : ∀ x, HasDerivAt (fun t => ψ t - φ t)
        (p.eval x - deriv φ x) x :=
      fun x => (dψ x).sub (hdφ x).hasDerivAt
    exact primitive_error (g := fun t => ψ t - φ t)
      (g' := fun t => p.eval t - deriv φ t)
      hM hδ (by simp [hψ0]) hd hp
  · intro x hx
    rw [(dψ x).deriv]
    exact hp x hx

theorem approximate {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) {M : ℝ} (hM : 0 < M) :
    ∃ ψ : ℕ → ℝ → ℝ, ProfileApprox φ M ψ := by
  let δ : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have hpos : ∀ j, 0 < δ j := by
    intro j
    unfold δ
    positivity
  have hδ : Tendsto δ atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hδM : Tendsto (fun j => δ j * M) atTop (𝓝 0) := by
    simpa only [zero_mul] using hδ.mul_const M
  choose ψ hψ he hde using
    fun j : ℕ => approximate_at_scale hφ hM (hpos j)
  refine ⟨ψ, hψ, ?_, ?_⟩
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hδM.eventually (gt_mem_nhds hε)] with j hj
    intro x hx
    have hlt : |ψ j x - φ x| < ε := (he j x hx).trans_lt hj
    simpa only [Real.dist_eq, abs_sub_comm] using hlt
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hδ.eventually (gt_mem_nhds hε)] with j hj
    intro x hx
    have hlt : |deriv (ψ j) x - deriv φ x| < ε := (hde j x hx).trans hj
    simpa only [Real.dist_eq, abs_sub_comm] using hlt

end ClosureForm

end Landau
