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

theorem selection (hr : hasResolvents Q) : ∃ J, Choose Q J := by
  classical
  have hex : ∀ (h : ℝ) (f : Field n), ∃ u : Field n,
      0 < h → MemLp f 2 (πN n) → Resolves Q h f u := by
    intro h f
    by_cases hgood : 0 < h ∧ MemLp f 2 (πN n)
    · obtain ⟨u, hu⟩ := hr h hgood.1 f hgood.2
      exact ⟨u, fun _ _ => hu⟩
    · exact ⟨0, fun hh hf => (hgood ⟨hh, hf⟩).elim⟩
  refine ⟨fun h f => Classical.choose (hex h f), ?_⟩
  intro h hh f hf
  exact Classical.choose_spec (hex h f) hh hf

end TimeStep

end Landau
