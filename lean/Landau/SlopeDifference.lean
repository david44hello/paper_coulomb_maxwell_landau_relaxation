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

private lemma increment_self_nonneg (th : MarkovTheory) (hs : Generated Q S)
    (hf : MemLp f 2 (πN n)) (ht : 0 < t) :
    0 ≤ increment S t f f := by
  obtain ⟨J, _, _, hJ⟩ := th.pair hs t ht
  have hnonneg : 0 ≤ 2 * increment S t f f := by
    rw [← (hJ f f hf hf).2]
    exact integral_nonneg (fun z => mul_self_nonneg _)
  linarith only [hnonneg]

theorem limit_increment (th : MarkovTheory) (hs : Generated Q S)
    (hf : MemLp f 2 (πN n)) (hfin : Q f ≠ ⊤) :
    Tendsto (fun h => increment S h f f / h) (𝓝[>] (0:ℝ)) (𝓝 (Q f).toReal) := by
  refine ((ENNReal.tendsto_toReal hfin).comp (th.form_limit hs f hf)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hpos : 0 < h := hh
  exact ENNReal.toReal_ofReal
    (div_nonneg (increment_self_nonneg th hs hf hpos) hpos.le)

end FormSlope

end Landau
