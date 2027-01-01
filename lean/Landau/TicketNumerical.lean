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

theorem hot_number {e m d t a w H b : ℝ} (hB : 0 ≤ B)
    (he : 6 ≤ e) (hm : 0 ≤ m) (hd : 0 ≤ d) (ht : 0 ≤ t)
    (hb : b ≤ H + (1+B)*m) (hH : H ≤ 2*a*w + 500*e*m)
    (ha : a*w ≤ 4*d) (hm' : e*m ≤ 7*t) :
    b ≤ (4000+7*B) * (d+t) := by
  have hmt : m ≤ 7*t := by
    linarith only [hm, hm', mul_le_mul_of_nonneg_right he hm]
  have hBm : B*m ≤ B*(7*t) := mul_le_mul_of_nonneg_left hmt hB
  have hBd : 0 ≤ B*d := mul_nonneg hB hd
  linarith only [hb, hH, ha, hm', hmt, hBm, hBd, hd, ht]

end Peel

end Landau
