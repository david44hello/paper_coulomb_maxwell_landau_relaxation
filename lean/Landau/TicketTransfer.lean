-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.PeelRewards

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

theorem ticket_transfer {J : Finset (Idx n)} {q : Idx n → Field n}
    (hp : Factor J q) (r : Frame A 5) (a : Data A) (i : Idx 5)
    (hJ : ∀ j ∈ J, j ≠ r.inc i → j ∉ Aᶜ) (y : Gas 5) :
    q (r.inc i) (fill r a y) =
      q (r.inc i) (Function.update (fill r a 0) (r.inc i)
        (offset 5 a + √(variance 5 a) • y i)) := by
  apply hp.localize
  intro j hj
  by_cases h : j = r.inc i
  · subst j
    rw [Function.update_self, r.fill_at]
  · have hjA : j ∈ A := by
      by_contra hn
      exact hJ j hj h (Finset.mem_compl.mpr hn)
    rw [Function.update_of_ne h]
    simp only [fill, dif_pos hjA]

end Peel

end Landau
