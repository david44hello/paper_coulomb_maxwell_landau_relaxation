-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BasePointwise

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
open ProbabilityTheory

variable {n : ℕ}

theorem rows_supported_two (hn : 2 ≤ n) {L : List (Row n)} (h : FrameList L) :
    ∀ᵐ x ∂rowLaw L, x ∈ rowSphere L := by
  have hlen : L.length ≤ n := by cases h <;> simp <;> omega
  exact (ae_map_iff (row_measurable L).aemeasurable (rowSphere_closed L).measurableSet).mpr
    ((remaining_nonzero hlen).mono fun _ hx => direction_valid h hx)

theorem fiber_gradient (P : CovarianceLaw n) (hn : 2 ≤ n) {f : Field n}
    (hf : ContDiff ℝ ∞ f) (hconst : ∀ C : Spectrum, FrameConstant (n := n) C f) :
    round f ≤ 2 * reduced f := by
  let A := fun x => ENNReal.ofReal (energy (sphereGrad f x))
  let B := fun x => ENNReal.ofReal (reducedAt x (sphereGrad f x))
  have hA : Measurable A := by
    have hc : Continuous (fun z : Gas n => energy z) := by unfold energy; fun_prop
    exact (hc.comp (sphereGrad_continuous hf)).measurable.ennreal_ofReal
  have hB : Measurable B := (reduced_continuous hf).measurable.ennreal_ofReal
  have htwo : (2:ℝ≥0∞) ≠ ⊤ := by norm_num
  change (∫⁻ x, A x ∂πN n) ≤ 2 * ∫⁻ x, B x ∂πN n
  rw [← (P.stationary A hA).2,← (P.stationary B hB).2,← lintegral_const_mul' _ _ htwo]
  apply lintegral_mono_ae
  filter_upwards [P.spectral] with x hx
  obtain ⟨C,_,hC⟩ := hx
  unfold avgNN
  rw [hC A hA,hC B hB]
  unfold three
  rw [← lintegral_const_mul' _ _ htwo]
  apply lintegral_mono_ae
  filter_upwards [rows_supported_two hn .nil] with u hu
  rw [← lintegral_const_mul' _ _ htwo]
  apply lintegral_mono_ae
  filter_upwards [rows_supported_two hn (.single hu)] with v hv
  rw [← lintegral_const_mul' _ _ htwo]
  apply lintegral_mono_ae
  filter_upwards [rows_supported_two hn (.pair hu hv)] with w hw
  have h := ENNReal.ofReal_le_ofReal (frame_invariant_energy C hf (hconst C) hu hv hw)
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat] at h
  exact h

end Landau
