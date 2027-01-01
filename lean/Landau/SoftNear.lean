-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SoftSeparated
public import Landau.SoftGradient
public import Landau.SoftNearPower

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Soft

variable {n : ℕ} {k α σ Λ ε γ : ℝ} {φ : ℝ → ℝ}

theorem near_total (ha : 0 < α) (ha' : α ≤ 1) (hk : 2 ≤ k)
    (hs : 2*k-2 - σ*(1-α/2) ≤ k+1) :
    ∃ C : ℝ, 0 < C ∧ ∀ φ, testPower k φ → ∀ ε : ℝ, 0 < ε →
      ∀ Λ : ℝ, 0 < Λ → ∀ n, ∀ x ∈ shell n,
      totalQ (nearQ (-2-α) ε σ Λ φ) x ≤ C * Λ^(2-α) * levelMoment k x := by
  let K := 8*k^2*(k-1)^2
  have hK : 0 < K := by
    have : 0 < k-1 := by linarith
    have : 0 < k := by linarith
    unfold K
    positivity
  refine ⟨4*K*4^(k+1),by positivity,?_⟩
  intro φ hφ ε he Λ hΛ n x hx
  let C := K * Λ^(2-α) * 4^(k+1)
  have hC : 0 ≤ C := by unfold C; positivity
  have hbound (v w : V) :
      nearQ (-2-α) ε σ Λ φ v w ≤ C * weight v^k * weight w := by
    unfold nearQ
    split
    next h =>
      have hs1 : 1 ≤ size v w := by unfold size weight; nlinarith [sq_nonneg ‖v‖,sq_nonneg ‖w‖]
      have hp := near_power ha ha' hk he hΛ hs hs1 (sq_nonneg _) h.2.le
      have hb := pair_gradient_size hk hφ v w
      let r := ‖v-w‖^2
      let W := (r+ε)^((-2-α)/2)
      have hW : 0 ≤ W := by unfold W r; positivity
      refine (mul_le_mul_of_nonneg_left hb hW).trans ?_
      calc
        _ = K * (W * (size v w ^ (2*k-2) * r^2)) := by unfold K r; ring
        _ ≤ K * (Λ^(2-α) * size v w ^ (k+1)) :=
          mul_le_mul_of_nonneg_left hp hK.le
        _ ≤ K * (Λ^(2-α) * (4^(k+1) * weight v^k * weight w)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (size_to_pair (by linarith : 0 ≤ k) v w h.1) (by positivity)) hK.le
        _ = _ := by unfold C; ring
    · unfold weight; positivity
  exact (weighted_total hC x hx _ hbound).trans_eq (by unfold C; ring)

end Soft

end Landau
