-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.VerySoftProof

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

/-- The explicit seventh and tenth moment bounds in Propositions 4.2(b) and 4.4.
The canonical flow exists by landau_semigroup with the same inputs. -/
theorem coulomb_endpoints (fr : ClosureForm.FormRepresentation) (theory : MarkovTheory) :
    (∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ), 2 ≤ m → ∀ F : Path m, evolves (-3) F → Good (F 0) →
      ∀ t, 0 ≤ t → moment (πN m) (F t) (7/2) ≤
        (2:ℝ)^(7/2:ℝ) * (moment (πN m) (F 0) (7/2) + 1) +
        C * (1+h (πN m) (F 0)) * t) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ), 2 ≤ m → ∀ F : Path m, evolves (-3) F → Good (F 0) →
      ∀ t, 0 ≤ t → moment (πN m) (F t) 5 ≤ 32 * (moment (πN m) (F 0) 5 + 1) +
        C * (t + h (πN m) (F 0) * t^2)) := by
  have law := evolution_law theory (TimeStep.trotter_kato theory) (-3)
  obtain ⟨h7,h10⟩ := coulomb_moments fr theory
  exact ⟨linear_endpoint h7 law,critical_endpoint h10 law⟩

end Landau
