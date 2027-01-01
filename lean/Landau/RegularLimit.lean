-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Normalize
public import Landau.GasReference
public import Landau.EntropyBasic

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem density_converges {n : ℕ} {F : Field n} (hf : Density (πN n) F)
    (u : ℕ → Field n)
    (hu : Tendsto (fun k => eLpNorm (u k - fun x => √(F x)) 2 (πN n)) atTop (𝓝 0))
    (ε : ℕ → ℝ) (he : Tendsto ε atTop (𝓝 0))
    (hc : Tendsto (fun k => normalizer (u k) (ε k)) atTop (𝓝 1)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧
      ∀ᵐ x ∂πN n, Tendsto (fun k => regularDensity (u (s k)) (ε (s k)) x)
        atTop (𝓝 (F x)) := by
  obtain ⟨s, hs, hlim⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) hu).exists_seq_tendsto_ae
  refine ⟨s, hs, ?_⟩
  filter_upwards [hlim, hf.nonneg] with x hx hFx
  have hx' : Tendsto (fun k => u (s k) x) atTop (𝓝 (√(F x))) := hx
  have hnum := (hx'.pow 2).add (he.comp hs.tendsto_atTop)
  have hquot := hnum.div (hc.comp hs.tendsto_atTop) (one_ne_zero : (1 : ℝ) ≠ 0)
  rw [Real.sq_sqrt hFx, add_zero, div_one] at hquot
  exact hquot

end Landau
