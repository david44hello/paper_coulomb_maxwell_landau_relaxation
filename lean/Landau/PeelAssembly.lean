-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.PeelActive
public import Landau.PeelSlow
public import Landau.PeelObsAvg
public import Landau.TicketProject
public import Landau.PeelConstants
public import Landau.MarkDReal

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


def fastTarget (γ : ℝ) : Prop :=
  ∀ n : ℕ, 10 ≤ n → ∀ L : ℝ, 48 ≤ L → ∀ ψ, MarkCut L ψ →
  ∀ u : Field n, ContDiff ℝ ∞ u → (∀ x, 0 < u x) →
  ∀ p : Family n, (∀ A, Factor A (p A)) →
  (∑ J, scoreCost u ψ J (p J)) ≤ fastConstant projectionBound *
    (markD γ (rotation u) + markT (L/7) (squareData u))

theorem smooth_split (proj : ProjectionLaw) (chain : ChainRule) {C : ℝ}
    (hC : 0 < C) (hm : MaxwellLSI C) (hγ : -4 ≤ γ) (hg : γ ≤ 0)
    (fast : fastTarget γ) : SmoothMaster γ (combinedConstant C projectionBound) := by
  intro n hn L hl ψ hc u hu hp hd
  obtain ⟨p,hp',hs⟩ := split_entropy proj chain hC hm hc hl hn hu hp hd
  have hz : 1 ≤ L^(|γ|/2) :=
    Real.one_le_rpow (by linarith) (by positivity)
  have ht : 0 ≤ markT L (squareData u) := by
    apply integral_nonneg
    intro x
    exact mul_nonneg (Finset.sum_nonneg fun _ _ => by split <;> positivity) (sq_nonneg _)
  exact recombine_costs hC projection_positive.le (count_pos n) hz (markd_real γ hu).1
    ht (mark_tail_compare (show L/7 ≤ L by linarith) hd) hs
    (slow_total hc hl hg hγ hu hd) (obs_sum hc hu hd) (fast _ hn L hl ψ hc u hu hp p hp')

end Peel

end Landau
