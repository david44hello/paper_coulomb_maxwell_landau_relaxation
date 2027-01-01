-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.RowMeasure

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open ProbabilityTheory
variable {n : ℕ}

def paired (u : Row n) (p : Row n × Row n) : Row n × Row n :=
  (p.1,direction [u,p.1] p.2)

def jointRows (u : Row n) : Measure (Row n × Row n) :=
  ((rowLaw [u]).prod (stdGaussian (Row n))).map (paired u)

theorem paired_measurable (u : Row n) : Measurable (paired u) := by
  have h : Measurable (fun p : Row n × Row n => ((u,p.1),p.2)) :=
    (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  have h' := direction_triple_measurable.comp h
  unfold Function.comp at h'
  change Measurable (fun p : Row n × Row n => direction [u,p.1] p.2) at h'
  exact measurable_fst.prodMk h'

theorem joint_probability (u : Row n) : IsProbabilityMeasure (jointRows u) := by
  have := row_probability [u]
  constructor
  rw [jointRows,Measure.map_apply (paired_measurable u) MeasurableSet.univ,
    preimage_univ,measure_univ]

theorem joint_lintegral (u : Row n) {f : Row n × Row n → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f p ∂jointRows u) = ∫⁻ v, ∫⁻ w, f (v,w) ∂rowLaw [u,v] ∂rowLaw [u] := by
  have := row_probability [u]
  have hm : Measurable (fun p => f (paired u p)) := hf.comp (paired_measurable u)
  unfold jointRows
  rw [lintegral_map hf (paired_measurable u), lintegral_prod _ hm.aemeasurable]
  apply lintegral_congr
  intro v
  exact (lintegral_map (hf.comp measurable_prodMk_left) (row_measurable [u,v])).symm

theorem joint_bounded (u : Row n) :
    ∀ᵐ p ∂jointRows u, p ∈ Metric.closedBall (0 : Row n × Row n) 1 := by
  have := row_probability [u]
  apply (ae_map_iff (paired_measurable u).aemeasurable Metric.isClosed_closedBall.measurableSet).mpr
  have h1 : ∀ᵐ p ∂(rowLaw [u]).prod (stdGaussian (Row n)), ‖p.1‖ ≤ 1 :=
    Measure.quasiMeasurePreserving_fst.ae (row_bounded [u])
  filter_upwards [h1] with p hp
  rw [dist_zero_right,Prod.norm_def]
  refine max_le hp ?_
  change ‖direction [u,p.1] p.2‖ ≤ 1
  unfold direction
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  by_cases hz : remaining [u,p.1] p.2 = 0
  · simp [hz]
  · rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]

theorem joint_integrable (u : Row n) {f : Row n × Row n → ℝ} (hf : Continuous f) :
    Integrable f (jointRows u) := by
  have := joint_probability u
  have h := hf.continuousOn.integrableOn_compact
    (μ := jointRows u) (isCompact_closedBall (0 : Row n × Row n) 1)
  unfold IntegrableOn at h
  rw [Measure.restrict_eq_self_of_ae_mem (joint_bounded u)] at h
  exact h

theorem joint_integral (u : Row n) {f : Row n × Row n → ℝ} (hf : Continuous f) :
    (∫ p, f p ∂jointRows u) = ∫ v, ∫ w, f (v,w) ∂rowLaw [u,v] ∂rowLaw [u] := by
  have hi := joint_integrable u hf
  unfold jointRows at hi ⊢
  have := row_probability [u]
  have h : Integrable (fun p => f (paired u p)) ((rowLaw [u]).prod (stdGaussian (Row n))) :=
    hi.comp_measurable (paired_measurable u)
  rw [integral_map (paired_measurable u).aemeasurable hf.aestronglyMeasurable,
    integral_prod _ h]
  apply integral_congr_ae
  refine Eventually.of_forall fun v => ?_
  exact (integral_map (row_measurable [u,v]).aemeasurable
    (hf.measurable.comp measurable_prodMk_left).aestronglyMeasurable).symm

end Landau
