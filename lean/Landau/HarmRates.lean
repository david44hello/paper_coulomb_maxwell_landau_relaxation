-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.HarmonicData

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace Harmonics
open SphereCalculus
variable {n k j : ℕ} {f g h p u : Field n} {x : Gas n} {a : ℝ}

theorem rates (n : ℕ) :
    StrictMono (rate n) ∧ rate n 0 = 0 ∧ 0 < rate n 1 ∧
    (rate n 1)⁻¹ = 3 * Count n / (3 * Count n - 4) := by
  have hc : 2 ≤ Count n := by
    unfold Count
    exact_mod_cast (show 2 ≤ n + 2 by omega)
  have hd : 0 < 3 * Count n := by linarith
  have hm : StrictMono (rate n) := by
    apply strictMono_nat_of_lt_succ
    intro k
    unfold rate
    apply div_lt_div_of_pos_right _ hd
    rw [Nat.cast_succ]
    have hk : 0 ≤ (k : ℝ) := by positivity
    nlinarith only [hc, hk]
  have hz : rate n 0 = 0 := by simp [rate]
  refine ⟨hm, hz, ?_, ?_⟩
  · simpa only [hz] using hm (show (0 : ℕ) < 1 by decide)
  · rw [rate, Nat.cast_one, one_mul, inv_div]
    rw [show (1 : ℝ) + 3 * Count n - 5 = 3 * Count n - 4 by ring]

end Harmonics

end Landau
