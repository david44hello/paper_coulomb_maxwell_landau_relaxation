-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterOuterPenalty
public import Landau.ClusterSlabLimit

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Cluster

variable {n m : ℕ} {R δ a α k ε Z : ℝ} {A : Finset (Idx n)} {u : Field n}
open Peel
variable {f : V → ℝ} {r : Frame A m} {ν : Measure (Data A)}

private lemma mixed_weight_bound {X Y S T D : ℝ}
    (hX : 1 ≤ X) (hY : 0 ≤ Y) (hS : 0 ≤ S) (hT : 0 ≤ T)
    (hD : 0 ≤ D)
    (hsplit : Y ≤ D * X ∨ (S ≤ 1 ∧ Y ≤ 1 + T)) :
    (X + Y) * S ≤ (2 + D) * X * (1 + S + T) := by
  have hx : 0 ≤ X := by linarith
  have hb : 1 ≤ 1 + S + T := by linarith
  have hb0 : 0 ≤ 1 + S + T := by linarith
  rcases hsplit with hnear | ⟨hfar, hy⟩
  · have hxy : X + Y ≤ (2 + D) * X := by
      rw [add_mul]
      linarith only [hnear, hx]
    exact mul_le_mul hxy (by linarith only [hT]) hS
      (mul_nonneg (by linarith only [hD]) hx)
  · have hx' : X ≤ X * (1 + S + T) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hb hx
    have hy' : Y ≤ X * (1 + S + T) := by
      calc
        Y ≤ 1 + S + T := by linarith only [hy, hS]
        _ ≤ X * (1 + S + T) := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hX hb0
    calc
      (X + Y) * S ≤ (X + Y) * 1 :=
        mul_le_mul_of_nonneg_left hfar (add_nonneg hx hY)
      _ ≤ X * (1 + S + T) + X * (1 + S + T) := by
        rw [mul_one]
        exact add_le_add hx' hy'
      _ = 2 * X * (1 + S + T) := by ring
      _ ≤ (2 + D) * X * (1 + S + T) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith only [hD]) hx) hb0

theorem mixed_envelope (hk : 5 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 100 ≤ R → ∀ α : ℝ, 0 < α → α ≤ 1 →
    ∀ ε : ℝ, 0 < ε → ∀ v w : V, ‖v‖ ≤ 2*R →
    -changeQ α ε k v w ≤
      C * R^(2*k-2) * (1 + singular α ε v w + ‖w‖^(2*k)) := by
  have hp : 0 ≤ 2*k-2 := by linarith
  have hC : 0 < 64 * upper k :=
    mul_pos (by norm_num) (positive_constants hk).2
  have hD : 0 ≤ (3 : ℝ)^(2*k-2) :=
    Real.rpow_nonneg (by norm_num) _
  refine ⟨(64 * upper k) * (2 + (3 : ℝ)^(2*k-2)),
    mul_pos hC (by linarith only [hD]), ?_⟩
  intro R hr α ha ha' ε he v w hv
  have hR : 1 ≤ R := by linarith
  have hR0 : 0 ≤ R := by linarith
  have hX : 1 ≤ R^(2*k-2) := Real.one_le_rpow hR hp
  have hY : 0 ≤ ‖w‖^(2*k-2) := Real.rpow_nonneg (norm_nonneg w) _
  have hT : 0 ≤ ‖w‖^(2*k) := Real.rpow_nonneg (norm_nonneg w) _
  have hS : 0 ≤ singular α ε v w := (limited_singular ha ha' he v w).1
  have hsplit :
      ‖w‖^(2*k-2) ≤ (3 : ℝ)^(2*k-2) * R^(2*k-2) ∨
      (singular α ε v w ≤ 1 ∧ ‖w‖^(2*k-2) ≤ 1 + ‖w‖^(2*k)) := by
    rcases lt_or_ge ‖v-w‖ 1 with hnear | hfar
    · left
      have htri : ‖w‖ ≤ ‖v‖ + ‖v-w‖ := by
        simpa only [sub_sub_cancel] using norm_sub_le v (v-w)
      have hw : ‖w‖ ≤ 3*R := by
        linarith only [htri, hv, hnear, hR]
      calc
        ‖w‖^(2*k-2) ≤ (3*R)^(2*k-2) :=
          Real.rpow_le_rpow (norm_nonneg w) hw hp
        _ = (3 : ℝ)^(2*k-2) * R^(2*k-2) :=
          Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hR0
    · right
      refine ⟨singular_far ha ha' he hfar, ?_⟩
      rcases le_total ‖w‖ 1 with hw | hw
      · have hsmall : ‖w‖^(2*k-2) ≤ 1 := by
          simpa only [Real.one_rpow] using
            Real.rpow_le_rpow (norm_nonneg w) hw hp
        linarith only [hsmall, hT]
      · have hlarge : ‖w‖^(2*k-2) ≤ ‖w‖^(2*k) :=
          Real.rpow_le_rpow_of_exponent_le hw (by linarith)
        linarith only [hlarge]
  have hbound := mixed_weight_bound hX hY hS hT hD hsplit
  have hq := neg_le_neg (pair_lower hk hr he α v w hv)
  rw [neg_mul, neg_mul, neg_neg] at hq
  refine hq.trans ?_
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hbound hC.le

end Cluster

end Landau
