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

theorem cross_le (th : MarkovTheory) (hs : Generated Q S) (ht : 0 < h)
    (hf : MemLp f 2 (πN n)) (hu : MemLp u 2 (πN n)) :
    2 * increment S h f u ≤ increment S h f f + increment S h u u := by
  obtain ⟨J, _, _, hp⟩ := th.pair hs h ht
  obtain ⟨hfu, efu⟩ := hp f u hf hu
  obtain ⟨hff, eff⟩ := hp f f hf hf
  obtain ⟨huu, euu⟩ := hp u u hu hu
  have hscalar (a b : ℝ) : a * b + a * b ≤ a * a + b * b := by
    linarith only [sq_nonneg (a - b)]
  suffices 2 * (2 * increment S h f u) ≤
      2 * increment S h f f + 2 * increment S h u u by
    linarith only [this]
  rw [← efu, ← eff, ← euu, two_mul, ← integral_add hfu hfu,
    ← integral_add hff huu]
  exact integral_mono (hfu.add hfu) (hff.add huu)
    (fun z => hscalar (f z.1 - f z.2) (u z.1 - u z.2))

end TimeStep

end Landau
