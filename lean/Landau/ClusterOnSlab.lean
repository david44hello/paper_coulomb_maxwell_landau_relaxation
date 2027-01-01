-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterProjection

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

private lemma slab_closed (R δ a : ℝ) : IsClosed (slab R δ a) := by
  have h₁ : IsClosed {v : V | ‖v - pole R‖ ≤ 2 * δ} :=
    isClosed_le (by fun_prop) continuous_const
  have h₂ : IsClosed {v : V | |v 0 - R| ≤ 2 * a * δ} :=
    isClosed_le (by fun_prop) continuous_const
  exact h₁.inter h₂

theorem slab_meas (R δ a : ℝ) : MeasurableSet (slab R δ a) := by
  exact (slab_closed R δ a).measurableSet

theorem slab_compact (R δ a : ℝ) : IsCompact (slab R δ a) := by
  refine (isCompact_closedBall (pole R) (2 * δ)).of_isClosed_subset
    (slab_closed R δ a) ?_
  intro v hv
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact hv.1

theorem core_inside (h : Regime R δ a) : innerBox R δ a ⊆ slab R δ a := by
  intro v hv
  obtain ⟨h₀, h₁, h₂⟩ := hv
  have hR : 0 < R := by linarith [h.large]
  have hδ : 0 < δ := h.thin
  have ha : 0 < a := lt_of_lt_of_le (mul_pos hR hδ) h.scale
  have had : a * δ ≤ δ :=
    mul_le_of_le_one_left hδ.le (by linarith [h.aspect])
  have h₀' : |v 0 - R| ≤ δ / 2 := by linarith
  have hsq : ∀ x : ℝ, |x| ≤ δ / 2 → x ^ 2 ≤ (δ / 2) ^ 2 := by
    intro x hx
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) hx 2
  constructor
  · have hsub (i : Fin 3) :
        (v - pole R) i =
          v i - R * (Pi.single (0 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) i := by
      rfl
    have hnorm : ‖v - pole R‖ ^ 2 =
        (v 0 - R) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp only [hsub]
      simp [Pi.single_apply, add_assoc]
    have hb : ‖v - pole R‖ ^ 2 ≤ (2 * δ) ^ 2 := by
      rw [hnorm]
      linarith only [hsq _ h₀', hsq _ h₁, hsq _ h₂, sq_nonneg δ]
    exact le_of_sq_le_sq hb (by positivity)
  · linarith only [h₀, mul_pos ha hδ]

end Cluster

end Landau
