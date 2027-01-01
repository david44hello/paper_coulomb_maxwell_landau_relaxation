-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SphereData

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace SphereCalculus
variable {n : ℕ} {x u v : Gas n} {q g : Field n} {b : ℝ → ℝ}
variable {ι : Type} [Fintype ι] {w : ι → Gas n}

theorem dot_pos (hu : u ≠ 0) : 0 < dot u u := by
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra! h
    exact hu (funext h)
  unfold dot
  simp only [real_inner_self_eq_norm_sq]
  refine Finset.sum_pos' (fun j _ => sq_nonneg _) ?_
  exact ⟨i, Finset.mem_univ i, pow_pos (norm_pos_iff.mpr hi) 2⟩

end SphereCalculus

end Landau
