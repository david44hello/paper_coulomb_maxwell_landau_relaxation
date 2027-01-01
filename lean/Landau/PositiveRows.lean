-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Admissible
public import Landau.SmoothAverages

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

variable {n : ℕ}

theorem row_integrable {L : List (Row n)} {g : Row n → ℝ} (hg : Continuous g) :
    Integrable g (rowLaw L) := by
  have := row_probability L
  have h := hg.continuousOn.integrableOn_compact
    (μ := rowLaw L) (isCompact_closedBall (0 : Row n) 1)
  have hmem : ∀ᵐ z ∂rowLaw L, z ∈ Metric.closedBall (0 : Row n) 1 := by
    simpa [Metric.mem_closedBall] using row_bounded L
  unfold IntegrableOn at h
  rw [Measure.restrict_eq_self_of_ae_mem hmem] at h
  exact h

theorem rowSphere_compact (L : List (Row n)) : IsCompact (rowSphere L) :=
  (isCompact_closedBall (0 : Row n) 1).of_isClosed_subset (rowSphere_closed L)
    (fun x hx => by rw [Metric.mem_closedBall,dist_zero_right,hx.1])

theorem row_of_smooth (hs : RowSupport) (hn : 4 ≤ n)
    {L : List (Row n)} (hL : FrameList L) {g : Row n → ℝ}
    (hg : ContinuousOn g (rowSphere L)) : Integrable g (rowLaw L) := by
  have := row_probability L
  have hi := hg.integrableOn_compact (μ := rowLaw L) (rowSphere_compact L)
  unfold IntegrableOn at hi
  rw [Measure.restrict_eq_self_of_ae_mem (hs n hn L hL)] at hi
  exact hi

theorem positive_integral {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {g : Ω → ℝ} (hg : Integrable g μ) (hp : ∀ x, 0 < g x) :
    0 < ∫ x, g x ∂μ := by
  apply (integral_pos_iff_support_of_nonneg (fun x => (hp x).le) hg).mpr
  have hs : Function.support g = univ := eq_univ_of_forall fun x => (hp x).ne'
  rw [hs,measure_univ]
  norm_num

theorem positive_rowMean (C : Spectrum) {F : Field n} (hf : positiveSmooth F)
    (u v : Row n) : 0 < rowMean C F u v := by
  have := row_probability [u,v]
  have ha : Continuous (fun w => assemble C u v w) :=
    (assembly_diff C).continuous.comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  exact positive_integral (row_integrable (hf.1.continuous.comp ha)) fun _ => hf.2.1 _

theorem positive_rowMeanOne (C : Spectrum) {F : Field n} (hf : positiveSmooth F)
    (u : Row n) : 0 < rowMeanOne C F u := by
  have := joint_probability u
  have ha : Continuous (fun p : Row n × Row n => assemble C u p.1 p.2) :=
    (assembly_diff C).continuous.comp (continuous_const.prodMk continuous_id)
  have hc : Continuous (fun p : Row n × Row n => F (assemble C u p.1 p.2)) :=
    hf.1.continuous.comp ha
  have h := positive_integral (joint_integrable u hc) (fun _ => hf.2.1 _)
  rw [joint_integral u hc] at h
  exact h

end Landau
