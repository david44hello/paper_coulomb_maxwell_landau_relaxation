-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterDefs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Cluster

variable {n m : ℕ} {R δ a α k ε Z : ℝ} {A : Finset (Idx n)} {u : Field n}

theorem far_penalty {B c : ℝ} (hc : 0 < c) (hb : 0 < B) :
    ∃ K : ℝ, 128 ≤ K ∧ ∀ R r a δ : ℝ, 0 < R → 0 < a → 0 < δ → K*a*δ ≤ r →
      B * (16*R*a*δ)^2 ≤ c * (R^2*r^2/16) := by
  refine ⟨128 + 64 * √(B / c), le_add_of_nonneg_right (by positivity), ?_⟩
  intro R r a δ _hR ha hδ hr
  have hroot : c * (√(B / c))^2 = B := by
    rw [Real.sq_sqrt (div_pos hb hc).le, mul_comm c, div_mul_cancel₀ _ hc.ne']
  have hK : 64 * √(B / c) ≤ 128 + 64 * √(B / c) :=
    le_add_of_nonneg_left (by norm_num)
  have hle : 64 * √(B / c) * a * δ ≤ r :=
    le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hK ha.le) hδ.le) hr
  have hsq : (64 * √(B / c) * a * δ)^2 ≤ r^2 :=
    pow_le_pow_left₀ (by positivity) hle 2
  calc
    B * (16*R*a*δ)^2 =
        (c * (√(B / c))^2) * (16*R*a*δ)^2 := by rw [hroot]
    _ = c * (R^2 * (64 * √(B / c) * a * δ)^2 / 16) := by ring
    _ ≤ c * (R^2*r^2/16) := by
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsq (sq_nonneg R)) (by norm_num)) hc.le

end Cluster

end Landau
