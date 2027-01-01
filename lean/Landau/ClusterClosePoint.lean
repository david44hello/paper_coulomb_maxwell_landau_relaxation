-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterProjection
public import Landau.ClusterGain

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

theorem positive_with_loss (hk : 5 ≤ k) :
    ∃ K : ℝ, 128 ≤ K ∧ ∀ α : ℝ, 0 < α → α ≤ 1 → ∀ R δ a, Regime R δ a →
    ∀ ε : ℝ, 0 < ε → ε ≤ (a*δ)^2 →
    ∀ v ∈ slab R δ a, ∀ w ∈ slab R δ a,
      lower k/136 * R^(2*k-2) * δ^(-α) -
        (64 * upper k + 17*(lower k/136)) * R^(2*k-2) *
        (Metric.ball w (K*a*δ)).indicator (fun z => singular α ε z w) v ≤
      changeQ α ε k v w := by
  obtain ⟨K, hK, hgain⟩ := positive_change hk
  refine ⟨K, hK, ?_⟩
  intro α ha ha' R δ a h ε he he' v hv w hw
  by_cases hball : v ∈ Metric.ball w (K*a*δ)
  · rw [Set.indicator_of_mem hball]
    have hR : 0 < R := h.bounds.1
    have hd : 0 < δ := h.thin
    have hap : 0 < a := h.bounds.2.1
    have had : a*δ ≤ δ := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (show a ≤ 1 by linarith [h.aspect]) hd.le
    have heδ : ε ≤ δ^2 := by
      refine he'.trans ?_
      rw [sq, sq]
      exact mul_self_le_mul_self (mul_nonneg hap.le hd.le) had
    have hs : δ^(-α) ≤ 17 * singular α ε v w := by
      linarith only [singular_lower ha ha' hd he heδ (slab_pair h hv hw).1]
    have hl : 0 < lower k := (positive_constants hk).1
    have hc : 0 ≤ lower k/136 * R^(2*k-2) := by positivity
    calc
      _ ≤ lower k/136 * R^(2*k-2) * (17 * singular α ε v w) -
          (64 * upper k + 17*(lower k/136)) * R^(2*k-2) *
            singular α ε v w :=
        sub_le_sub (mul_le_mul_of_nonneg_left hs hc) le_rfl
      _ = -(64 * upper k) * R^(2*k-2) * singular α ε v w := by ring
      _ ≤ changeQ α ε k v w :=
        mixed_loss hk h.large v w (slab_size h hv).2 (slab_size h hw).2 he α
  · rw [Set.indicator_of_notMem hball, mul_zero, sub_zero]
    have hfar : K*a*δ ≤ ‖v-w‖ := by
      rw [Metric.mem_ball, dist_eq_norm] at hball
      exact le_of_not_gt hball
    exact hgain α ha ha' R δ a h ε he he' v hv w hw hfar

end Cluster

end Landau
