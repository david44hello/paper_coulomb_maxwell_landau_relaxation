-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BlockTest

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

private lemma window_exp_bound {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    s * t ≤ t * log t - t + exp s := by
  rcases ht.eq_or_lt with ht | ht
  · subst t
    simpa only [mul_zero, zero_mul, sub_zero, zero_add] using (Real.exp_pos s).le
  · have he := Real.add_one_le_exp (s - log t)
    rw [Real.exp_sub, Real.exp_log ht] at he
    have hm := (le_div_iff₀ ht).mp he
    linarith

private lemma window_pointwise {Ω : Type*} {A B : Set Ω} {F : Ω → ℝ}
    {x : Ω} (ht : 0 ≤ F x) (hdis : x ∈ A → x ∉ B) (s : ℝ) :
    s * A.indicator F x ≤
      F x * log (F x) - B.indicator (fun y => F y * max (log (F y)) 0) x +
        1 + A.indicator (fun _ => exp s) x := by
  by_cases hx : x ∈ A
  · simp only [Set.indicator_of_mem hx, Set.indicator_of_notMem (hdis hx)]
    linarith [window_exp_bound ht s]
  · have hzero := window_exp_bound ht 0
    rw [zero_mul, Real.exp_zero] at hzero
    simp only [Set.indicator_of_notMem hx, mul_zero, add_zero]
    by_cases hb : x ∈ B
    · rw [Set.indicator_of_mem hb]
      rcases le_total (log (F x)) 0 with hl | hl
      · rw [max_eq_right hl, mul_zero]
        linarith
      · rw [max_eq_left hl, sub_self, zero_add]
        exact zero_le_one
    · rw [Set.indicator_of_notMem hb]
      linarith

private lemma window_pos_integrable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {F : Ω → ℝ} (hf : Density μ F) (he : FiniteH μ F) :
    Integrable (fun x => F x * max (log (F x)) 0) μ := by
  have hi : Integrable (fun x => F x * log (F x)) μ := he
  refine hi.norm.mono' ?_ ?_
  · exact (hf.meas.mul (hf.meas.log.max measurable_const)).aestronglyMeasurable
  · filter_upwards [] with x
    change ‖F x * max (log (F x)) 0‖ ≤ ‖F x * log (F x)‖
    rcases le_total (log (F x)) 0 with hl | hl
    · rw [max_eq_right hl, mul_zero, norm_zero]
      exact norm_nonneg _
    · rw [max_eq_left hl]

private lemma window_integral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Ω → ℝ}
    (hf : Density μ F) (he : FiniteH μ F)
    {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hdis : ∀ x ∈ A, x ∉ B) (s : ℝ) :
    s * (∫ x in A, F x ∂μ) ≤
      H μ F - (∫ x in B, F x * max (log (F x)) 0 ∂μ) +
        1 + exp s * μ.real A := by
  let p : Ω → ℝ := fun x => F x * max (log (F x)) 0
  have hiF : Integrable (A.indicator F) μ :=
    (density_integrable hf).indicator hA
  have hiE : Integrable (fun x => F x * log (F x)) μ := he
  have hiB : Integrable (B.indicator p) μ :=
    (window_pos_integrable hf he).indicator hB
  have hi1 : Integrable (fun _ : Ω => (1 : ℝ)) μ :=
    integrable_const _
  have hiA : Integrable (A.indicator (fun _ : Ω => exp s)) μ :=
    (integrable_const (exp s)).indicator hA
  have hiD : Integrable (fun x => F x * log (F x) - B.indicator p x) μ :=
    hiE.sub hiB
  have hiD1 : Integrable (fun x => F x * log (F x) - B.indicator p x + 1) μ :=
    hiD.add hi1
  have hle :
      (∫ x, s * A.indicator F x ∂μ) ≤
        ∫ x, F x * log (F x) - B.indicator p x + 1 +
          A.indicator (fun _ => exp s) x ∂μ := by
    apply integral_mono_ae (hiF.const_mul s) (hiD1.add hiA)
    filter_upwards [hf.nonneg] with x hx
    exact window_pointwise (A := A) (B := B) (F := F) (x := x) hx (hdis x) s
  have hone : (∫ _ : Ω, (1 : ℝ) ∂μ) = 1 := by
    simp [integral_const, Measure.real]
  rw [integral_const_mul, integral_indicator hA,
      integral_add hiD1 hiA, integral_add hiD hi1, integral_sub hiE hiB,
      integral_indicator hB, integral_indicator hA, hone,
      setIntegral_const, smul_eq_mul, mul_comm (μ.real A)] at hle
  exact hle

theorem event_entropy {n : ℕ} {F : Field n} (hf : Good F)
    {L r : ℝ} {A : Set (Gas n)} (hA : MeasurableSet A) (hB : MeasurableSet (bad n L))
    (hdis : ∀ x ∈ A, x ∉ bad n L) (hscarce : scarce A r) :
    r * testMass F A ≤ h (πN n) F - badEntropy F L + 3/Count n := by
  letI : IsProbabilityMeasure (πN n) := gas_probability n
  have hbound := window_integral hf.1 hf.2.2 hA hB hdis (Count n * r)
  have hcount : 0 < Count n := by
    unfold Count
    positivity
  unfold scarce at hscarce
  unfold testMass h badEntropy
  rw [← sub_div, ← add_div, le_div_iff₀ hcount]
  linarith only [hbound, hscarce]

end Landau
