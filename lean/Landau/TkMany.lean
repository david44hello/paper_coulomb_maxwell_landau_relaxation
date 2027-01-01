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

theorem selection_many (hr : ∀ ε ∈ Ioc (0:ℝ) 1, hasResolvents (A ε))
    (sel : ∀ Q : Field n → ℝ≥0∞, hasResolvents Q → ∃ J, Choose Q J) :
    ∃ K : ℝ → ℝ → Field n → Field n, ∀ ε ∈ Ioc (0:ℝ) 1, Choose (A ε) (K ε) := by
  have hp (ε : ℝ) : ∃ J, ε ∈ Ioc (0:ℝ) 1 → Choose (A ε) J := by
    by_cases he : ε ∈ Ioc (0:ℝ) 1
    · obtain ⟨J,hJ⟩ := sel _ (hr ε he)
      exact ⟨J,fun _ => hJ⟩
    exact ⟨fun _ _ => 0,fun ha => (he ha).elim⟩
  choose K hk using hp
  exact ⟨K,hk⟩

end TimeStep

end Landau
