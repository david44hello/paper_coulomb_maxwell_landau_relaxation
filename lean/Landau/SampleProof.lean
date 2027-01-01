-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SampleMean
public import Landau.SampleLaw
public import Landau.SampleDensity
public import Landau.SampleVariance
public import Landau.SampleVersion
public import Landau.SampleMeas
public import Landau.SampleEventLimit

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Sample

open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {X : ℕ → Ω → V} {f a b : V → ℝ} {δ r t : ℝ} {n : ℕ}

private theorem really_accepted (hf : Normalized f) (ha : Integrable a (lawV f))
    (hb : Integrable b (lawV f)) (hma : Measurable a) (hmb : Measurable b)
    (hδ : 0 < δ) (hr : r < ∫ v, a v ∂lawV f) (ht : (∫ v, b v ∂lawV f) < t)
    (hm : ∀ i, Measurable (X i)) (hl : ∀ i, HasLaw (X i) (lawV f) P)
    (hi : iIndepFun X P) :
    ∀ᵐ w ∂P, ∀ᶠ n : ℕ in atTop, batch X n w ∈ accepted n a b δ r t := by
  obtain ⟨hi₁,hm₁,hi₂,hm₂⟩ := stats_moments hf
  have h₁ := mean_limit hm hl hi measurable_id hi₁
  have h₂ := mean_limit hm hl hi (measurable_id.norm.pow_const (2:ℕ)) hi₂
  change ∀ᵐ w ∂P, Tendsto (fun n => mean (fun v => v) (batch X n w))
    atTop (𝓝 (∫ v, v ∂lawV f)) at h₁
  change ∀ᵐ w ∂P, Tendsto (fun n => mean (fun v => ‖v‖^2) (batch X n w))
    atTop (𝓝 (∫ v, ‖v‖^2 ∂lawV f)) at h₂
  rw [hm₁] at h₁
  rw [hm₂] at h₂
  filter_upwards [h₁,h₂,mean_limit hm hl hi hma ha,mean_limit hm hl hi hmb hb]
    with w h1 h2 haa hbb
  have htemp := ((h2.sub (h1.norm.pow 2)).div_const 3).sub_const 1
  have hmean := h1.norm
  norm_num only [norm_zero, zero_pow (by norm_num : (2:ℕ) ≠ 0),sub_zero] at htemp hmean
  have hu := htemp.abs
  norm_num at hu
  filter_upwards [hmean.eventually (gt_mem_nhds hδ), hu.eventually (gt_mem_nhds hδ),
    haa.eventually (lt_mem_nhds hr), hbb.eventually (gt_mem_nhds ht)] with n hu₁ hu₂ haa' hbb'
  have hst := stats_expansion (batch X n w)
  change (_ ∈ tempWindow δ ∧ _ ∧ _)
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rw [hst.1]; exact hu₁.le
  · rw [hst.2]; exact hu₂.le
  · simpa only [mean,smul_eq_mul,empirical,div_eq_inv_mul] using haa'.le
  · simpa only [mean,smul_eq_mul,empirical,div_eq_inv_mul] using hbb'.le

private theorem empirical_law (hf : Normalized f) (ha : Integrable a (lawV f))
    (hb : Integrable b (lawV f)) (hma : Measurable a) (hmb : Measurable b)
    (hδ : 0 < δ) (hr : r < ∫ v, a v ∂lawV f) (ht : (∫ v, b v ∂lawV f) < t) :
    Tendsto (fun n => (sampleLaw n f).real (accepted n a b δ r t)) atTop (𝓝 1) := by
  let _ := law_probability hf
  obtain ⟨Ω,m,P,X,hm,hl,hi,hp⟩ := exists_iid ℕ (lawV f)
  let _ := m
  let _ := hp
  have he (n : ℕ) := accepted_meas n hma hmb δ r t
  have hX (n : ℕ) := batch_law hm hl hi n
  have hp' := event_probability (P := P) (E := fun n => batch X n ⁻¹' accepted n a b δ r t)
    (fun n => (he n).preimage (hX n).measurable)
    (really_accepted hf ha hb hma hmb hδ hr ht hm hl hi)
  refine hp'.congr' (Eventually.of_forall fun n => ?_)
  exact congrArg ENNReal.toReal ((hX n).measure_preimage (he n).nullMeasurableSet)

/-- The empirical means can be tested with arbitrary integrable versions. -/
theorem sampling : SampleLLN := by
  intro f hf a b ha hb δ hδ r t hr ht
  have ma := ha.aestronglyMeasurable
  have mb := hb.aestronglyMeasurable
  have h₁ := ma.ae_eq_mk
  have h₂ := mb.ae_eq_mk
  rw [integral_congr_ae h₁] at hr
  rw [integral_congr_ae h₂] at ht
  have h := empirical_law hf (ha.congr h₁) (hb.congr h₂)
    ma.stronglyMeasurable_mk.measurable mb.stronglyMeasurable_mk.measurable hδ hr ht
  exact h.congr' (Eventually.of_forall fun n => (event_ae hf h₁ h₂ n δ r t).symm)

end Sample

end Landau
