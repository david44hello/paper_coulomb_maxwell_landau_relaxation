-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.FormSlope

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace FormSlope
variable {n : ℕ} {Q : Field n → ℝ≥0∞} {S : Flow n} {f g u : Field n} {t : ℝ}

theorem form_of_limit (th : MarkovTheory) (hs : Generated Q S)
    (hf : MemLp f 2 (πN n)) {a : ℝ}
    (lim : Tendsto (fun h => increment S h f f / h) (𝓝[>] (0:ℝ)) (𝓝 a)) :
    Q f ≠ ⊤ ∧ (Q f).toReal = a := by
  have ha : 0 ≤ a := by
    refine ge_of_tendsto lim ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh' : 0 < h := hh
    obtain ⟨J, _, _, hJ⟩ := th.pair hs h hh'
    have hnonneg : 0 ≤ 2 * increment S h f f := by
      rw [← (hJ f f hf hf).2]
      exact integral_nonneg (fun z => mul_self_nonneg _)
    exact div_nonneg (by linarith only [hnonneg]) hh'.le
  have hQ : Q f = ENNReal.ofReal a := by
    exact tendsto_nhds_unique (th.form_limit hs f hf)
      ((ENNReal.continuous_ofReal.tendsto a).comp lim)
  rw [hQ]
  exact ⟨ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal ha⟩

end FormSlope

end Landau
