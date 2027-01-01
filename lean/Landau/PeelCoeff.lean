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

theorem coeff_block (r : Frame A k) (hn : 10 ≤ n) (ha : 32 * A.card ≤ n+2)
    {M : ℝ} (hm : 0 < M) :
    4 ≤ k ∧ 2*M / (Count k - 1) ≤ 4*M / Count n := by
  have hs := r.size
  constructor
  · omega
  · have hn' : (12 : ℝ) ≤ Count n := by
      unfold Count
      exact_mod_cast (show 12 ≤ n + 2 by omega)
    have ha' : (32 : ℝ) * (A.card : ℝ) ≤ Count n := by
      unfold Count
      exact_mod_cast ha
    have hhalf : Count n ≤ 2 * (Count k - 1) := by
      linarith only [hn', ha', r.count]
    have hkpos : 0 < Count k - 1 := by
      linarith only [hn', hhalf]
    have hnpos : 0 < Count n := by
      linarith only [hn']
    apply (div_le_div_iff₀ hkpos hnpos).2
    calc
      2 * M * Count n ≤ 2 * M * (2 * (Count k - 1)) :=
        mul_le_mul_of_nonneg_left hhalf (by positivity)
      _ = 4 * M * (Count k - 1) := by ring

end Peel

end Landau
