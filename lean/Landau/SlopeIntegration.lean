-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.MoveAverage
public import Landau.LinePenalty

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

variable {n : ℕ}

def rowEnergy (C : Spectrum) (f : Field n) (u v w : Row n) : ℝ :=
  reducedAt (assemble C u v w) (sphereGrad f (assemble C u v w))

theorem row_energy_continuous (C : Spectrum) {f : Field n} {T : ℝ → ℝ} (hf : Transform f T)
    (u : Row n) :
    Continuous (fun p : Row n × Row n => ENNReal.ofReal (rowEnergy C (T ∘ f) u p.1 p.2)) := by
  have ha : Continuous (fun p : Row n × Row n => assemble C u p.1 p.2) :=
    (assembly_diff C).continuous.comp (continuous_const.prodMk continuous_id)
  exact ENNReal.continuous_ofReal.comp ((reduced_continuous hf.2.1).comp ha)

theorem slope_integration (hn : 4 ≤ n) (C : Spectrum) {f : Field n} {T : ℝ → ℝ}
    (hf : Transform f T)
    (h3 : ∀ u v w : Row n, u ∈ rowSphere [] → v ∈ rowSphere [u] → w ∈ rowSphere [u,v] →
      level3 C f T u v w ≤ ENNReal.ofReal (Count n) *
        ENNReal.ofReal (rowEnergy C (T ∘ f) u v w))
    (h2 : ∀ u v : Row n, u ∈ rowSphere [] → v ∈ rowSphere [u] →
      level2 C f T u v ≤ ENNReal.ofReal (2*Count n) *
        ∫⁻ w, ENNReal.ofReal (rowEnergy C (T ∘ f) u v w) ∂rowLaw [u,v])
    (h1 : ∀ u : Row n, u ∈ rowSphere [] →
      ENNReal.ofReal C.u * level1 C f T u ≤ ENNReal.ofReal (3*Count n) *
        ∫⁻ p, ENNReal.ofReal (rowEnergy C (T ∘ f) u p.1 p.2) ∂jointRows u) :
    FrameBounds C f T := by
  have hs := supported_rows n hn
  have h0 := hs _ .nil
  unfold FrameBounds fiberEnergy three
  constructor
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [h0] with u hu
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [hs _ (.single hu)] with v hv
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [hs _ (.pair hu hv)] with w hw
    exact h3 u v w hu hv hw
  constructor
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [h0] with u hu
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [hs _ (.single hu)] with v hv
    exact h2 u v hu hv
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' (ENNReal.ofReal (3*Count n)) _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [h0] with u hu
    have h := h1 u hu
    rw [joint_lintegral u (row_energy_continuous C hf u).measurable] at h
    exact h

end Landau
