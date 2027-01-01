-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SoftTerms
public import Landau.MarkGraph

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Soft

variable {n : ℕ} {k α σ Λ ε γ : ℝ} {φ : ℝ → ℝ}

theorem graph_cost {F : Field n} {d : ℝ} (hg : γ ≤ 0) (hd : atCost γ F d)
    (he : 0 < ε) :
    ∃ g : Flux n, InGraph (fun x => √(F x)) g ∧ regularCost γ ε g ≤ ENNReal.ofReal d := by
  obtain ⟨g, hG, _⟩ := charge_graph hg hd
  refine ⟨g, hG, ?_⟩
  calc
    regularCost γ ε g ≤ regularCost γ 0 g := regular_cost_mono hg he.le g
    _ = cost γ g := by
      simp only [regularCost, cost, pairWeight, add_zero]
    _ ≤ production γ F := by
      unfold production
      refine le_iInf fun g' => ?_
      have hu := unique_rotation hG g'.property
      apply le_of_eq
      unfold cost
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      apply lintegral_congr_ae
      filter_upwards [hu i j] with x hx
      rw [hx]
    _ ≤ ENNReal.ofReal d := hd.2

end Soft

end Landau
