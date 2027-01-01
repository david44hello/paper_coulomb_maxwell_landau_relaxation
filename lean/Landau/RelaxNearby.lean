-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.PreEnergy

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace ClosureForm
variable {n : ℕ} {q : Field n → ℝ≥0∞}

theorem nearby (q : Field n → ℝ≥0∞) : Nearby q := by
  intro f _ r hr ε hε
  unfold relaxedForm at hr
  obtain ⟨⟨u, hu, hlim⟩, hlt⟩ := iInf_lt_iff.mp hr
  have hfreq : ∃ᶠ k in atTop, q (u k) < r :=
    frequently_lt_of_liminf_lt (by isBoundedDefault) hlt
  have hev : ∀ᶠ k in atTop, eLpNorm (u k - f) 2 (πN n) < ε :=
    (tendsto_order.1 hlim).2 ε hε
  obtain ⟨k, hk, he⟩ := (hfreq.and_eventually hev).exists
  exact ⟨u k, hu k, he, hk⟩

end ClosureForm

end Landau
