-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.FactorizationDefs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Factorization

variable {I : Type} [Fintype I] [DecidableEq I] {R b B : ℝ}
variable {u : (I → V) → ℝ} {S : Finset I}

theorem depends_collapse {i : I} (hd : Depends R (insert i S) u) (hu : Window R b B u) :
    Depends R S (collapse R i u) := by
  intro x hx y hy hxy
  have hrow : row i u x = row i u y := by
    unfold row
    apply integral_congr_ae
    filter_upwards with t
    change u (Function.update x i t) = u (Function.update y i t)
    have hmem (z : I → V) (hz : z ∈ Peel.cube R) :
        Function.update z i t ∈ Peel.cube R ↔ ‖t‖ ≤ R := by
      constructor
      · intro h
        simpa only [Function.update_self] using h i
      · intro ht j
        by_cases hj : j = i
        · subst j
          simpa only [Function.update_self] using ht
        · rw [Function.update_of_ne hj]
          exact hz j
    by_cases ht : ‖t‖ ≤ R
    · apply hd _ ((hmem x hx).2 ht) _ ((hmem y hy).2 ht)
      intro j hj
      by_cases hji : j = i
      · subst j
        simp only [Function.update_self]
      · rw [Function.update_of_ne hji, Function.update_of_ne hji]
        exact hxy j ((Finset.mem_insert.mp hj).resolve_left hji)
    · rw [hu.vanish _ (mt (hmem x hx).1 ht),
          hu.vanish _ (mt (hmem y hy).1 ht)]
  unfold collapse
  rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy]
  exact congrArg (fun a : ℝ => a / size R) hrow

end Factorization

end Landau
