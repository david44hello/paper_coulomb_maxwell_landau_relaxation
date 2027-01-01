-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.PeelTerms

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Peel

variable {n : ℕ} {B K L γ : ℝ} {f : Gas n → ℝ} {v : Gas n} {A : Finset (Idx n)}

variable {k : ℕ} {r : Frame A k}
variable {ν : Measure (Data A)}
variable {u : Field n} {ψ : ℝ → ℝ}

theorem Frame.reindex (r : Frame A k) (f : Idx n → ℝ) :
    (∑ i, f (r.inc i)) = ∑ i ∈ Aᶜ, f i := by
  refine Finset.sum_bij (fun i _ => r.inc i) ?_ ?_ ?_ ?_
  · intro i _
    exact Finset.mem_compl.mpr (r.outside i)
  · intro i _ j _ hij
    exact r.inc.injective hij
  · intro j hj
    exact ⟨r.back j, Finset.mem_univ _, r.right j (Finset.mem_compl.mp hj)⟩
  · intro i _
    rfl

theorem Frame.reindex_pair (r : Frame A k) (f : Idx n → Idx n → ℝ) :
    (∑ i, ∑ j, f (r.inc i) (r.inc j)) = ∑ i ∈ Aᶜ, ∑ j ∈ Aᶜ, f i j := by
  calc
    (∑ i, ∑ j, f (r.inc i) (r.inc j)) =
        ∑ i, ∑ j ∈ Aᶜ, f (r.inc i) j := by
      refine Finset.sum_congr rfl ?_
      intro i _
      exact r.reindex (f (r.inc i))
    _ = ∑ i ∈ Aᶜ, ∑ j ∈ Aᶜ, f i j :=
      r.reindex (fun i => ∑ j ∈ Aᶜ, f i j)

end Peel

end Landau
