-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.WindowMean

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem window_lower (ll : SampleLLN) {f : V → ℝ} (hf : Normalized f)
    {K δ L r : ℝ} {a : V → ℝ}
    (hk : 0 < K) (ha : ∀ u v : V, |a u - a v| ≤ K*‖u-v‖)
    (hi : Integrable a (lawV f)) (hd : δ ∈ Ioc (0:ℝ) (1/4))
    (hL : 48 ≤ L) (ht : nlTail f (L/6) < 1/4)
    (hr : r+3*K*δ < ∫ v, a v ∂lawV f)
    (hh : ∀ {n : ℕ} {v : Gas n}, sampleStats v ∈ tempWindow δ →
      r+3*K*δ ≤ empirical a v → empirical (energyTail (L/6)) v ≤ 1/3 →
      gasRadial v ∈ goodTest n a r L) :
    Tendsto (fun n => (sampleLaw n f).real (eventAt n δ (goodTest n a r L))) atTop (𝓝 1) := by
  haveI : IsProbabilityMeasure (lawV f) := law_probability hf
  haveI (n : ℕ) : IsProbabilityMeasure (sampleLaw n f) := by
    unfold sampleLaw
    infer_instance
  obtain ⟨hb, hmean⟩ := energy_tail_mean hf (L / 6)
  have hbt : (∫ v, energyTail (L / 6) v ∂lawV f) < 1 / 3 := by
    rw [hmean]
    linarith
  have hll := ll f hf a (energyTail (L / 6)) hi hb δ hd.1
    (r + 3 * K * δ) (1 / 3) hr hbt
  have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) :=
    tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hll hone ?_ ?_
  · intro n
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
    intro v hv
    exact ⟨hv.1, hh hv.1 hv.2.1 hv.2.2⟩
  · intro n
    calc
      (sampleLaw n f).real (eventAt n δ (goodTest n a r L))
          ≤ ((sampleLaw n f) Set.univ).toReal :=
            ENNReal.toReal_mono (measure_ne_top _ _)
              (measure_mono (Set.subset_univ _))
      _ = 1 := by rw [measure_univ, ENNReal.toReal_one]

end Landau
