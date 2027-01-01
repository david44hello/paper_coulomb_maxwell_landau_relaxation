-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BlockTest

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

private lemma window_measurable (δ : ℝ) : MeasurableSet (tempWindow δ) := by
  have h₁ : IsClosed {z : Parameters | ‖z.1‖ ≤ δ} :=
    isClosed_le continuous_fst.norm continuous_const
  have h₂ : IsClosed {z : Parameters | |z.2 - 1| ≤ δ} :=
    isClosed_le (continuous_snd.sub continuous_const).abs continuous_const
  exact (h₁.inter h₂).measurableSet

private lemma window_radial_measurable (n : ℕ) :
    Measurable (gasRadial (n := n)) := by
  have hc : Continuous (center (n := n)) := by
    unfold center
    fun_prop
  have he : Continuous (fun v : Gas n => √(energy (center v))) := by
    unfold energy
    fun_prop
  have hscale : Measurable
      (fun v : Gas n => √(3 * Count n) / √(energy (center v))) :=
    measurable_const.div he.measurable
  unfold gasRadial
  refine measurable_pi_lambda ?_
  intro i
  exact hscale.smul ((measurable_pi_apply i).comp hc.measurable)

private lemma window_raw_measurable {n : ℕ} {f : V → ℝ} (hf : Measurable f) :
    Measurable (raw (n := n) f) := by
  have hprod : ∀ s : Finset (Idx n),
      Measurable (fun x : Gas n => ∏ i ∈ s, f (x i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      exact measurable_const
    | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact (hf.comp (measurable_pi_apply i)).mul ih
  exact hprod Finset.univ

theorem window_radial_prob {n : ℕ} {ν : Measure Parameters} (hp : PolarProduct n ν)
    {f : V → ℝ} (hf : Normalized f)
    {A : Set (Gas n)} (hA : MeasurableSet A) (δ : ℝ)
    (hraw : sampleLaw n f =
      (Measure.pi (fun _ : Idx n => (volume : Measure V))).withDensity
        (fun x => ENNReal.ofReal (raw f x)))
    (hr : ∀ z : Parameters, 0 < z.2 → ∀ x ∈ shell n, gasRadial (affineTest z x) = x) :
    (sampleLaw n f) (eventAt n δ A) =
      ∫⁻ z in tempWindow δ, ∫⁻ x in A, ENNReal.ofReal (profile f z x) ∂πN n ∂ν := by
  classical
  letI : SigmaFinite ν := hp.1
  letI : IsProbabilityMeasure (πN n) := gas_probability n
  have hW := window_measurable δ
  have hE : MeasurableSet (eventAt n δ A) :=
    (hW.preimage (stats_measurable n)).inter
      (hA.preimage (window_radial_measurable n))
  have hD : Measurable (fun x : Gas n => ENNReal.ofReal (raw f x)) :=
    (window_raw_measurable (n := n) hf.density.meas).ennreal_ofReal
  have hI := hD.indicator hE
  have hP : Measurable (fun p : Parameters × Gas n =>
      (eventAt n δ A).indicator (fun x => ENNReal.ofReal (raw f x))
        (affineTest p.1 p.2)) :=
    hI.comp hp.2.2.measurable
  rw [hraw, withDensity_apply _ hE, ← lintegral_indicator hE,
    ← hp.2.2.map_eq, lintegral_map hI hp.2.2.measurable,
    lintegral_prod _ hP.aemeasurable, ← lintegral_indicator hW]
  refine lintegral_congr_ae ?_
  filter_upwards [hp.2.1] with z hz
  trans ∫⁻ x, (if z ∈ tempWindow δ then
      A.indicator (fun y => ENNReal.ofReal (profile f z y)) x else 0) ∂πN n
  · refine lintegral_congr_ae ?_
    filter_upwards [gas_shell n] with x hx
    have hxs : x ∈ shell n := hx
    have hs : sampleStats (affineTest z x) = z :=
      stats_affine hxs z.1 hz
    have he : affineTest z x ∈ eventAt n δ A ↔
        z ∈ tempWindow δ ∧ x ∈ A := by
      change (sampleStats (affineTest z x) ∈ tempWindow δ ∧
        gasRadial (affineTest z x) ∈ A) ↔ _
      rw [hs, hr z hz x hxs]
    by_cases hw : z ∈ tempWindow δ <;>
      simp [Set.indicator, he, hw, profile]
  · by_cases hw : z ∈ tempWindow δ
    · rw [Set.indicator_of_mem hw]
      simp only [if_pos hw, lintegral_indicator hA]
    · simp [Set.indicator, hw]

end Landau
