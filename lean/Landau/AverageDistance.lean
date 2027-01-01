-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SmallEntropy

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem distance_jensen {F : Ω → ℝ} {q : ℝ} (hf : Integrable F μ)
    (hd : Integrable (distanceSquare F) μ) (hn : ∀ x, 0 < F x)
    (hm : (∫ x, F x ∂μ) = q) (hq : 0 < q) :
    (√q - 1)^2 ≤ ∫ x, distanceSquare F x ∂μ := by
  have hs : 0 < √q := Real.sqrt_pos.mpr hq
  let c := 1 - (√q)⁻¹
  have hpt (x : Ω) : (√q - 1)^2 + c*(F x - q) ≤ distanceSquare F x := by
    unfold c distanceSquare
    apply le_of_mul_le_mul_left _ hs
    field_simp
    nlinarith [sq_nonneg (√(F x) - √q),
      Real.sq_sqrt (hn x).le,Real.sq_sqrt hq.le,
      congrArg (fun t => t * √q) (Real.sq_sqrt (hn x).le)]
  have hi : Integrable (fun x => c * (F x - q)) μ :=
    (hf.sub (integrable_const q)).const_mul c
  have hu : Integrable (fun x => (√q - 1)^2 + c*(F x - q)) μ :=
    (integrable_const _).add hi
  have h := integral_mono hu hd hpt
  rw [integral_add (integrable_const _) hi,integral_const_mul,integral_sub hf (integrable_const q),
    hm,integral_const,integral_const] at h
  simpa using h

theorem conditional_distance_integral {F : Ω → ℝ} {q : ℝ} (hf : Integrable F μ)
    (hd : Integrable (distanceSquare F) μ) (hn : ∀ x, 0 < F x)
    (hm : (∫ x, F x ∂μ) = q) (hq : 0 < q)
    (hρ : Integrable (distanceSquare (fun x => F x / q)) μ) :
    q * (∫ x, distanceSquare (fun x => F x / q) x ∂μ) ≤
      4 * ∫ x, distanceSquare F x ∂μ := by
  have hs : 0 < √q := Real.sqrt_pos.mpr hq
  have hpt (x : Ω) : q * distanceSquare (fun x => F x / q) x ≤
      2 * distanceSquare F x + 2 * (√q - 1)^2 := by
    unfold distanceSquare
    rw [Real.sqrt_div (hn x).le]
    have he : q * (√(F x) / √q - 1)^2 = (√(F x) - √q)^2 := by
      calc
        _ = (√q)^2 * (√(F x) / √q - 1)^2 := by rw [Real.sq_sqrt hq.le]
        _ = _ := by field_simp
    rw [he]
    nlinarith [sq_nonneg (√(F x) + √q - 2)]
  have hj := distance_jensen hf hd hn hm hq
  have hi : Integrable (fun x => 2 * distanceSquare F x + 2 * (√q - 1)^2) μ :=
    (hd.const_mul 2).add (integrable_const _)
  have h := integral_mono (hρ.const_mul q) hi hpt
  rw [integral_add (hd.const_mul 2) (integrable_const _),
    integral_const_mul,integral_const_mul,integral_const] at h
  simp only [probReal_univ,one_smul] at h
  linarith

theorem eta_average {F : Ω → ℝ} {q : ℝ} (hf : Integrable F μ)
    (hn : ∀ x, 0 < F x) (hm : (∫ x, F x ∂μ) = q) (hq : 0 < q)
    (hρ : Integrable (fun x => eta (F x / q)) μ) :
    (∫ x, eta (F x) ∂μ) = eta q + q * ∫ x, eta (F x / q) ∂μ := by
  have he (x : Ω) : eta (F x) =
      eta q + q * eta (F x / q) + log q * (F x - q) := by
    unfold eta
    rw [Real.log_div (hn x).ne' hq.ne']
    field_simp
    ring
  have h1 : Integrable (fun x => eta q + q * eta (F x / q)) μ :=
    (integrable_const _).add (hρ.const_mul q)
  have h2 : Integrable (fun x => log q * (F x - q)) μ :=
    (hf.sub (integrable_const q)).const_mul _
  simp_rw [he]
  rw [integral_add h1 h2, integral_add (integrable_const _) (hρ.const_mul q),
    integral_const_mul,integral_const_mul,integral_sub hf (integrable_const _),hm]
  simp

end Landau
