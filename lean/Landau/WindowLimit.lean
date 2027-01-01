-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BlockTest

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem probability_lower {p : ℕ → ℝ} {r b : ℝ}
    (hp : Tendsto p atTop (𝓝 1)) (he : ∀ᶠ n in atTop, r * p n ≤ b + 3/Count n) :
    r ≤ b := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hshift : Tendsto (fun n : ℕ => n + 2) atTop atTop := by
    refine tendsto_atTop.2 fun m => ?_
    filter_upwards [eventually_ge_atTop m] with n hn
    exact hn.trans (Nat.le_add_right n 2)
  have hcount : Tendsto Count atTop atTop :=
    hcast.comp hshift
  have hzero : Tendsto (fun n : ℕ => (3 : ℝ) / Count n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hcount
  have hleft : Tendsto (fun n : ℕ => r * p n) atTop (𝓝 (r * 1)) :=
    tendsto_const_nhds.mul hp
  have hright : Tendsto (fun n : ℕ => b + 3 / Count n) atTop (𝓝 (b + 0)) :=
    tendsto_const_nhds.add hzero
  simpa only [mul_one, add_zero] using le_of_tendsto_of_tendsto hleft hright he

end Landau
