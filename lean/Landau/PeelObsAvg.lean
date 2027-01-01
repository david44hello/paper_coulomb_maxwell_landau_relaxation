-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.PeelRewards
public import Landau.PeelObserved
public import Landau.PeelBulkMeasure
public import Landau.MarkTailData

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

theorem obs_sum (hc : MarkCut L ψ) (hu : ContDiff ℝ ∞ u)
    (hd : Density (πN n) (squareData u)) : (∑ J, obsCost u ψ J) ≤ markT L (squareData u) := by
  let g : Finset (Idx n) → Gas n → ℝ :=
    fun J x => markEnergy J x * bulk u ψ J x
  have hg : ∀ J ∈ (Finset.univ : Finset (Finset (Idx n))),
      Integrable (g J) (πN n) := by
    intro J _
    exact (bulk_integrals hc hu (zero_factor J)).2.1.2
  calc
    (∑ J, obsCost u ψ J) = ∫ x, ∑ J, g J x ∂πN n :=
      (integral_finsetSum Finset.univ hg).symm
    _ ≤ markT L (squareData u) := by
      apply integral_mono (integrable_finsetSum Finset.univ hg)
        (mark_tail_integrable L hd)
      intro x
      exact observed_total hc u x

end Peel

end Landau
