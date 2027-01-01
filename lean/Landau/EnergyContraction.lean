-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.CombineRows

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

variable {n : ℕ}

def PreservesMatrices (P : CovarianceLaw n) : Prop :=
  ∀ x ∈ shell n, ∀ᵐ y ∂P.K x, ∀ e : V,
    (∑ i, inner ℝ (y i) e ^ 2) / Count n = (∑ i, inner ℝ (x i) e ^ 2) / Count n

def energyNN (f : Field n) (x : Gas n) := ENNReal.ofReal (reducedAt x (sphereGrad f x))

theorem energyNN_meas {f : Field n} (hf : ContDiff ℝ ∞ f) :
    Measurable (energyNN f) := (reduced_continuous hf).measurable.ennreal_ofReal

theorem orbit_energy {P : CovarianceLaw n} (hP : PreservesMatrices P) (h : RowContraction P)
    (C : Spectrum) {f : Field n} {T : ℝ → ℝ} (hf : Transform f T)
    (ht : ContDiff ℝ ∞ (T ∘ avg P.K f)) {u v w : Row n}
    (hu : u ∈ rowSphere []) (hv : v ∈ rowSphere [u]) (hw : w ∈ rowSphere [u,v]) :
    let x := assemble C u v w
    energyNN (T ∘ avg P.K f) x ≤ avgNN P.K (energyNN (T ∘ f)) x := by
  intro x
  have hx : x ∈ shell n := assembled_shell C u v w hu.1 hv.1 hw.1 hu.2.1 hv.2.1 hw.2.1
  have he : ∀ z : Gas n, reducedAt x z = weightedRows C z :=
    frame_reduced C hu hv hw
  have hleft : energyNN (T ∘ avg P.K f) x = spectralEnergy C (T ∘ avg P.K f) x := by
    rw [spectral_eq,energyNN,he]
  rw [hleft]
  refine (spectral_jensen h C hf ht hx).trans (le_of_eq ?_)
  apply lintegral_congr_ae
  filter_upwards [hP x hx] with y hy
  rw [spectral_eq,energyNN,← he]
  unfold reducedAt
  simp_rw [hy]

theorem contract_integrated {P : CovarianceLaw n} (hn : 2 ≤ n)
    (hP : PreservesMatrices P) (h : RowContraction P)
    {f : Field n} {T : ℝ → ℝ} (hf : Transform f T)
    (ht : ContDiff ℝ ∞ (T ∘ avg P.K f)) :
    reduced (T ∘ avg P.K f) ≤ reduced (T ∘ f) := by
  let g := energyNN (T ∘ avg P.K f)
  let k := energyNN (T ∘ f)
  have hg := energyNN_meas ht
  have hk := energyNN_meas hf.2.1
  have hkg := (P.stationary k hk).1
  change (∫⁻ x, g x ∂πN n) ≤ ∫⁻ x, k x ∂πN n
  rw [← (P.stationary g hg).2,← (P.stationary k hk).2,
    ← (P.stationary _ hkg).2]
  apply lintegral_mono_ae
  filter_upwards [P.spectral] with x hx
  obtain ⟨C,_,hc⟩ := hx
  change (∫⁻ y, g y ∂P.K x) ≤ ∫⁻ y, avgNN P.K k y ∂P.K x
  rw [hc g hg,hc _ hkg]
  unfold three
  apply lintegral_mono_ae
  filter_upwards [rows_supported_two hn .nil] with u hu
  apply lintegral_mono_ae
  filter_upwards [rows_supported_two hn (.single hu)] with v hv
  apply lintegral_mono_ae
  filter_upwards [rows_supported_two hn (.pair hu hv)] with w hw
  exact orbit_energy hP h C hf ht hu hv hw

end Landau
