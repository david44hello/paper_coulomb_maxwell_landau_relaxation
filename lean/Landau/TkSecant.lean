-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.StepData

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

namespace TimeStep
variable {n : ℕ} {Q : Field n → ℝ≥0∞} {S : Flow n} {f g u v : Field n} {h t s : ℝ}
variable {A : ℝ → Field n → ℝ≥0∞} {U : ℝ → Flow n}

theorem form_estimate (th : MarkovTheory) (hs : Generated Q S)
    (hf : MemLp f 2 (πN n)) (ht : 0 < h) {a : ℝ} (ha : 0 ≤ a)
    (hle : ∀ k : ℕ, increment S (h/((k:ℝ)+1)) f f / (h/((k:ℝ)+1)) ≤ a) :
    Q f ≠ ⊤ ∧ (Q f).toReal ≤ a := by
  have hl : Tendsto level atTop (𝓝 (0 : ℝ)) :=
    level_tendsto.mono_right nhdsWithin_le_nhds
  have hc : Tendsto (fun _ : ℕ => h) atTop (𝓝 h) :=
    tendsto_const_nhds
  have hseq : Tendsto (fun k : ℕ => h / ((k : ℝ) + 1)) atTop
      (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa only [level, div_eq_mul_inv, mul_zero] using hc.mul hl
    · apply Eventually.of_forall
      intro k
      change 0 < h / ((k : ℝ) + 1)
      exact div_pos ht (by positivity)
  have hbound : Q f ≤ ENNReal.ofReal a := by
    apply le_of_tendsto ((th.form_limit hs f hf).comp hseq)
    exact Eventually.of_forall fun k => ENNReal.ofReal_le_ofReal (hle k)
  refine ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound, ?_⟩
  simpa only [ENNReal.toReal_ofReal ha] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound

end TimeStep

end Landau
