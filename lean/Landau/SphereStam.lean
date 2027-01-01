-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SmallEntropy

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

/-- Pointwise tangent bound for the logarithm at the scale A. -/
private lemma ss_pointwise {y p A : ℝ} (hy : 0 < y) (hA : 0 < A) :
    (p - 1) * eta y ≤ A⁻¹ * y ^ p + (Real.log A - p) * y + (p - 1) := by
  have hz : 0 < y ^ (p - 1) := Real.rpow_pos_of_pos hy _
  have h1 := Real.log_le_sub_one_of_pos (div_pos hz hA)
  rw [Real.log_div hz.ne' hA.ne', Real.log_rpow hy] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hy.le
  have h3 : y ^ p = y * y ^ (p - 1) := by
    have h := Real.rpow_add hy 1 (p - 1)
    have e : 1 + (p - 1) = p := by ring
    rw [e, Real.rpow_one] at h
    exact h
  have h4 : y * (y ^ (p - 1) / A - 1) = A⁻¹ * (y * y ^ (p - 1)) - y := by
    rw [div_eq_mul_inv]
    ring
  rw [h4, ← h3] at h2
  have h5 : (p - 1) * eta y =
      y * ((p - 1) * Real.log y - Real.log A) + Real.log A * y
        - (p - 1) * y + (p - 1) := by
    unfold eta
    ring
  have h6 : A⁻¹ * y ^ p + (Real.log A - p) * y + (p - 1) =
      (A⁻¹ * y ^ p - y) + Real.log A * y - (p - 1) * y + (p - 1) := by
    ring
  rw [h5, h6]
  linarith

theorem sphere_stam {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {g : Ω → ℝ} (hg : Density μ g) (hpos : ∀ x, 0 < g x)
    (he : Integrable (fun x => eta (g x)) μ)
    {d J : ℝ} (hd : 3 ≤ d) (hj : 0 ≤ J)
    (hi : Integrable (fun x => g x ^ (d/(d-2))) μ)
    (hs : (∫ x, g x ^ (d/(d-2)) ∂μ) ≤ (1+J)^(d/(d-2))) :
    (∫ x, eta (g x) ∂μ) ≤ d/2 * log (1+J) := by
  have hd2 : 0 < d - 2 := by linarith
  have hJ : 0 < 1 + J := by linarith
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = d / (d - 2) := ⟨_, rfl⟩
  rw [← hp] at hi hs
  have hdp : d = p * (d - 2) := (div_eq_iff hd2.ne').mp hp.symm
  have hp0 : 0 < p - 1 := by
    have h : p - 1 = 2 / (d - 2) := by
      rw [eq_div_iff hd2.ne']
      linarith
    rw [h]
    exact div_pos two_pos hd2
  have hpd : (p - 1) * (d / 2) = p := by linarith
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = (1 + J) ^ p := ⟨_, rfl⟩
  rw [← hAdef] at hs
  have hA : 0 < A := by
    rw [hAdef]
    exact Real.rpow_pos_of_pos hJ p
  have hlog : Real.log A = p * Real.log (1 + J) := by
    rw [hAdef]
    exact Real.log_rpow hJ p
  have hgI : Integrable g μ := density_integrable hg
  have hR1 : Integrable (fun x => A⁻¹ * g x ^ p) μ := hi.const_mul _
  have hR2 : Integrable (fun x => (Real.log A - p) * g x) μ := hgI.const_mul _
  have hR12 : Integrable (fun x => A⁻¹ * g x ^ p + (Real.log A - p) * g x) μ :=
    hR1.add hR2
  have hR3 : Integrable (fun _ : Ω => p - 1) μ := integrable_const _
  have hR : Integrable
      (fun x => A⁻¹ * g x ^ p + (Real.log A - p) * g x + (p - 1)) μ :=
    hR12.add hR3
  have hL : Integrable (fun x => (p - 1) * eta (g x)) μ := he.const_mul _
  have hmono : (∫ x, (p - 1) * eta (g x) ∂μ) ≤
      ∫ x, (A⁻¹ * g x ^ p + (Real.log A - p) * g x + (p - 1)) ∂μ :=
    integral_mono hL hR (fun x => ss_pointwise (hpos x) hA)
  have e1 : (∫ x, (A⁻¹ * g x ^ p + (Real.log A - p) * g x + (p - 1)) ∂μ) =
      (∫ x, (A⁻¹ * g x ^ p + (Real.log A - p) * g x) ∂μ) + ∫ _x : Ω, (p - 1) ∂μ :=
    integral_add hR12 hR3
  have e2 : (∫ x, (A⁻¹ * g x ^ p + (Real.log A - p) * g x) ∂μ) =
      (∫ x, A⁻¹ * g x ^ p ∂μ) + ∫ x, (Real.log A - p) * g x ∂μ :=
    integral_add hR1 hR2
  have e3 : (∫ x, A⁻¹ * g x ^ p ∂μ) = A⁻¹ * ∫ x, g x ^ p ∂μ :=
    integral_const_mul _ _
  have e4 : (∫ x, (Real.log A - p) * g x ∂μ) = Real.log A - p := by
    rw [integral_const_mul, hg.mass, mul_one]
  have e5 : (∫ _x : Ω, (p - 1) ∂μ) = p - 1 := by simp
  have e6 : (∫ x, (p - 1) * eta (g x) ∂μ) = (p - 1) * ∫ x, eta (g x) ∂μ :=
    integral_const_mul _ _
  have hs' : A⁻¹ * (∫ x, g x ^ p ∂μ) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hs (inv_pos.mpr hA).le
    rwa [inv_mul_cancel₀ hA.ne'] at h
  rw [e6, e1, e2, e3, e4, e5] at hmono
  have hfin : (p - 1) * (∫ x, eta (g x) ∂μ) ≤ p * Real.log (1 + J) := by
    rw [← hlog]
    linarith
  have hrhs : (p - 1) * (d / 2 * Real.log (1 + J)) = p * Real.log (1 + J) := by
    rw [← mul_assoc, hpd]
  refine le_of_mul_le_mul_left ?_ hp0
  rw [hrhs]
  exact hfin

end Landau
