-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.VariationData

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace Variation
variable {n : ℕ} {x : Gas n} {M : Forms3 n} {e : Frame3} {d : Fin 3 → ℝ}
variable {a b c r s h L : Field n}

theorem nonzero (e : Frame3) {v : V} (hv : ‖v‖ = 1)
    (hs : (∑ i, inner ℝ (e i) v ^ 2) = ‖v‖ ^ 2) :
    ¬(inner ℝ (e 0) v = 0 ∧ inner ℝ (e 1) v = 0 ∧ inner ℝ (e 2) v = 0) := by
  rintro ⟨h0, h1, h2⟩
  have hz : ∀ i : Fin 3, inner ℝ (e i) v = 0 := by
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  simp only [Fin.sum_univ_succ] at hs
  simp [hz, hv] at hs

end Variation

end Landau
