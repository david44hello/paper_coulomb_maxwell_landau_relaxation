-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.TicketConditional
public import Landau.TicketDebt
public import Landau.TicketSelectInt
public import Landau.PeelAssembly

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

namespace Peel

open scoped ContDiff
variable {n : ℕ} {B K L γ : ℝ} {f : Gas n → ℝ} {v : Gas n} {A : Finset (Idx n)}

variable {k : ℕ} {r : Frame A k}
variable {ν : Measure (Data A)}
variable {u : Field n} {ψ : ℝ → ℝ} {p : Family n}


theorem fast_total (hproj : ProjectionLaw) (h7 : Seven 39 1860)
    (hγ : -4 ≤ γ) (hg : γ ≤ 0) : fastTarget γ := by
  intro n hn L hl ψ hc u hu hpos p hp
  exact bill_sum hn projection_positive.le (sum_hot_debt γ L hu)
    (bill_block hproj h7 hγ hg hc hl hu hpos hp)
    (integrate_requests hc hl hn hu hp
      (fun S i => (bill_integrable hc hp hu.continuous S i).2))

theorem smooth_master (hproj : ProjectionLaw) (hchain : ChainRule)
    {C : ℝ} (hC : 0 < C) (hm : MaxwellLSI C) (h7 : Seven 39 1860)
    (hγ : -4 ≤ γ) (hg : γ ≤ 0) : SmoothMaster γ (combinedConstant C projectionBound) :=
  smooth_split hproj hchain hC hm hγ hg (fast_total hproj h7 hγ hg)

end Peel

end Landau
