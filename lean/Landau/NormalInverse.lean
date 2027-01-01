-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.GasReference

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open ProbabilityTheory

/-- The density of the standard normal law on the line is at most one. -/
private theorem ni_pdf_le_one (x : ℝ) : gaussianPDFReal 0 1 x ≤ 1 := by
  simp only [gaussianPDFReal_def, NNReal.coe_one, sub_zero, mul_one]
  refine mul_le_one₀ ?_ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr ?_)
  · refine inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr ?_)
    linarith [Real.pi_gt_three]
  · exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)

private theorem ni_real_le_volume :
    gaussianReal 0 1 ≤ (volume : Measure ℝ) := by
  have h1 : gaussianReal 0 1 = (volume : Measure ℝ).withDensity (gaussianPDF 0 1) :=
    gaussianReal_of_var_ne_zero 0 one_ne_zero
  have h2 : ∀ x : ℝ, gaussianPDF 0 1 x ≤ (1 : ℝ → ℝ≥0∞) x := by
    intro x
    rw [gaussianPDF_def]
    exact ENNReal.ofReal_le_one.mpr (ni_pdf_le_one x)
  have h3 : (volume : Measure ℝ).withDensity (gaussianPDF 0 1) ≤
      (volume : Measure ℝ).withDensity 1 := withDensity_mono (ae_of_all _ h2)
  rw [withDensity_one] at h3
  exact h1.le.trans h3

/-- Finite powers of measures on the line are monotone. -/
private theorem ni_pi_mono (μ ν : Measure ℝ) [SigmaFinite μ] [SigmaFinite ν] (h : μ ≤ ν)
    (n : ℕ) :
    Measure.pi (fun _ : Fin n => μ) ≤ Measure.pi (fun _ : Fin n => ν) := by
  induction n with
  | zero =>
    exact ((Measure.pi_of_empty (fun _ : Fin 0 => μ) (fun i => i.elim0)).trans
      (Measure.pi_of_empty (fun _ : Fin 0 => ν) (fun i => i.elim0)).symm).le
  | succ n ih =>
    have a := (MeasurePreserving.symm _
      (measurePreserving_piFinSuccAbove (α := fun _ : Fin (n + 1) => ℝ)
        (fun _ : Fin (n + 1) => μ) 0)).map_eq
    have b := (MeasurePreserving.symm _
      (measurePreserving_piFinSuccAbove (α := fun _ : Fin (n + 1) => ℝ)
        (fun _ : Fin (n + 1) => ν) 0)).map_eq
    have c : μ.prod (Measure.pi (fun _ : Fin n => μ)) ≤
        ν.prod (Measure.pi (fun _ : Fin n => ν)) := Measure.prod_mono h ih
    have d := Measure.map_mono c
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm.measurable
    exact a.symm.le.trans (d.trans b.le)

private theorem ni_std_le_volume : stdGaussian V ≤ (volume : Measure V) := by
  have e1 : Measure.map (WithLp.toLp 2 : (Fin 3 → ℝ) → V)
      (Measure.pi (fun _ : Fin 3 => gaussianReal 0 1)) = stdGaussian V :=
    map_pi_eq_stdGaussian
  have e2 : Measure.map (WithLp.toLp 2 : (Fin 3 → ℝ) → V)
      (Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ))) = (volume : Measure V) :=
    (PiLp.volume_preserving_toLp (Fin 3)).map_eq
  have hm : Measurable (WithLp.toLp 2 : (Fin 3 → ℝ) → V) :=
    (PiLp.volume_preserving_toLp (Fin 3)).measurable
  have h := Measure.map_mono
    (ni_pi_mono (gaussianReal 0 1) volume ni_real_le_volume 3) hm
  exact e1.symm.le.trans (h.trans e2.le)

private theorem ni_measurable :
    Measurable (fun v : V => ‖v‖ ^ (-(5/2 : ℝ))) :=
  measurable_norm.pow_const _

private theorem ni_ball_volume :
    IntegrableOn (fun v : V => ‖v‖ ^ (-(5/2 : ℝ))) (Metric.ball (0 : V) 1)
      (volume : Measure V) := by
  have hd : Module.finrank ℝ V = 3 := finrank_euclideanSpace_fin
  have hd1 : 1 ≤ Module.finrank ℝ V := by
    rw [hd]
    norm_num
  have hd2 : (5/2 : ℝ) < (Module.finrank ℝ V : ℝ) := by
    rw [hd]
    norm_num
  exact integrableOn_ball_of_norm_le_rpow (C := 1) (α := 5/2) hd1 hd2
    (ae_of_all _ fun v =>
      (Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg v) _)).le.trans (one_mul _).ge)
    ni_measurable.aestronglyMeasurable

private theorem ni_integrable :
    Integrable (fun v : V => ‖v‖ ^ (-(5/2 : ℝ))) (stdGaussian V) := by
  have hb : IntegrableOn (fun v : V => ‖v‖ ^ (-(5/2 : ℝ))) (Metric.ball (0 : V) 1)
      (stdGaussian V) := ni_ball_volume.mono_measure ni_std_le_volume
  have hc : IntegrableOn (fun v : V => ‖v‖ ^ (-(5/2 : ℝ))) (Metric.ball (0 : V) 1)ᶜ
      (stdGaussian V) := by
    refine IntegrableOn.of_bound (measure_lt_top _ _)
      ni_measurable.aestronglyMeasurable 1 ?_
    refine (ae_restrict_iff' measurableSet_ball.compl).mpr (ae_of_all _ fun v hv => ?_)
    have h1 : 1 ≤ ‖v‖ := not_lt.mp fun h => hv (mem_ball_zero_iff.mpr h)
    exact (Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg v) _)).le.trans
      (Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num))
  have h := hb.union hc
  rwa [Set.union_compl_self, integrableOn_univ] at h

theorem normal_inverse_moment :
    MemLp (fun v : V => ‖v‖⁻¹) (5/2) (stdGaussian V) := by
  have hm : Measurable (fun v : V => ‖v‖⁻¹) := measurable_norm.inv
  have hp0 : (5/2 : ℝ≥0∞) ≠ 0 := ENNReal.div_ne_zero.mpr ⟨by simp, by simp⟩
  have hpt : (5/2 : ℝ≥0∞) ≠ ∞ := ENNReal.div_ne_top (by simp) (by simp)
  have hr : (5/2 : ℝ≥0∞).toReal = (5/2 : ℝ) := by
    rw [ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_ofNat]
  refine (integrable_norm_rpow_iff hm.aestronglyMeasurable hp0 hpt).1 ?_
  rw [hr]
  refine ni_integrable.congr (ae_of_all _ fun v => ?_)
  have e : ‖(‖v‖⁻¹ : ℝ)‖ ^ (5/2 : ℝ) = ‖v‖ ^ (-(5/2 : ℝ)) := by
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      Real.inv_rpow (norm_nonneg v), Real.rpow_neg (norm_nonneg v)]
  exact e.symm

end Landau
