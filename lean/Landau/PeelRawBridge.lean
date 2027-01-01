-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.PeelRewards
public import Landau.PeelScoreEq
public import Landau.PeelBulk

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

theorem raw_bridge (hc : MarkCut L ψ) (hu : Continuous u) (r : Frame A k) (a : Data A)
    {q : Idx n → Field n} (hp : Factor A q)
    (hlog : 0 < avg r (bulk u ψ A) a →
      log (avg r (bulk u ψ A) a) ≤ 5 * observed a + total A q (fill r a 0))
    {d : ℝ} (hd : rawH (bulk u ψ A ∘ fill r a) ≤ d) :
    avg r (fun x => bulk u ψ A x * log (bulk u ψ A x)) a ≤ d +
      5 * avg r (fun x => markEnergy A x * bulk u ψ A x) a +
      avg r (fun x => bulk u ψ A x * total A q x) a := by
  obtain ⟨hs, he⟩ := score_slice r a hp (bulk u ψ A)
  rw [he, hs]
  have hnonneg : 0 ≤ avg r (bulk u ψ A) a := by
    unfold avg
    exact integral_nonneg (fun y => ((bulk_data hc hu A).2.2 (fill r a y)).1)
  change avg r (fun x => bulk u ψ A x * log (bulk u ψ A x)) a -
    avg r (bulk u ψ A) a * log (avg r (bulk u ψ A) a) ≤ d at hd
  have hbound : avg r (bulk u ψ A) a * log (avg r (bulk u ψ A) a) ≤
      avg r (bulk u ψ A) a * (5 * observed a + total A q (fill r a 0)) := by
    rcases eq_or_lt_of_le hnonneg with hz | hpos
    · simp [← hz]
    · exact mul_le_mul_of_nonneg_left (hlog hpos) hnonneg
  linarith only [hd, hbound]

end Peel

end Landau
