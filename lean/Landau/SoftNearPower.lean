-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SoftCut

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Soft

variable {n : ℕ} {k α σ Λ ε γ : ℝ} {φ : ℝ → ℝ}

theorem near_power (ha : 0 < α) (ha' : α ≤ 1) (hk : 2 ≤ k)
    (he : 0 < ε) (hl : 0 < Λ) (hs : 2*k-2 - σ*(1-α/2) ≤ k+1)
    {S r : ℝ} (hS : 1 ≤ S) (hr : 0 ≤ r) (hm : r ≤ Λ^2*S^(-σ)) :
    (r+ε)^((-2-α)/2) * (S^(2*k-2) * r^2) ≤ Λ^(2-α) * S^(k+1) := by
  have hSp : 0 < S := by linarith
  have hexp : 0 ≤ 1 - α/2 := by linarith
  have hlocal : (r+ε)^((-2-α)/2) * r^2 ≤ r^(1-α/2) := by
    rcases eq_or_lt_of_le hr with h | hp
    · rw [← h, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
      exact Real.rpow_nonneg le_rfl _
    · have hreg : (r+ε)^((-2-α)/2) ≤ r^((-2-α)/2) :=
        Real.rpow_le_rpow_of_nonpos hp (le_add_of_nonneg_right he.le)
          (by linarith)
      calc
        _ ≤ r^((-2-α)/2) * r^2 :=
          mul_le_mul_of_nonneg_right hreg (sq_nonneg r)
        _ = r^(1-α/2) := by
          rw [← Real.rpow_two r, ← Real.rpow_add hp,
            show (-2-α)/2 + 2 = 1-α/2 by ring]
  have hΛ : (Λ^2)^(1-α/2) = Λ^(2-α) := by
    rw [← Real.rpow_two Λ, ← Real.rpow_mul hl.le,
      show (2 : ℝ) * (1-α/2) = 2-α by ring]
  calc
    _ = ((r+ε)^((-2-α)/2) * r^2) * S^(2*k-2) := by ring
    _ ≤ (Λ^2*S^(-σ))^(1-α/2) * S^(2*k-2) :=
      mul_le_mul_of_nonneg_right
        (hlocal.trans (Real.rpow_le_rpow hr hm hexp))
        (Real.rpow_nonneg hSp.le _)
    _ = Λ^(2-α) * S^(2*k-2 - σ*(1-α/2)) := by
      rw [Real.mul_rpow (sq_nonneg Λ) (Real.rpow_nonneg hSp.le _),
        hΛ, ← Real.rpow_mul hSp.le, mul_assoc, ← Real.rpow_add hSp,
        show -σ * (1-α/2) + (2*k-2) = 2*k-2 - σ*(1-α/2) by ring]
    _ ≤ Λ^(2-α) * S^(k+1) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hS hs)
        (Real.rpow_nonneg hl.le _)

end Soft

end Landau
