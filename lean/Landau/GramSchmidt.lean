-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.GasReference
public import Landau.Frame

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem centerRow_sum {n : ℕ} (x : Row n) : ∑ j, centerRow x j = 0 := by
  have hcount : Count n ≠ 0 := by
    unfold Count
    positivity
  have hcard : ((Finset.univ : Finset (Idx n)).card : ℝ) = Count n := by
    simp [Idx, Count]
  change (∑ j : Idx n, (x j - (∑ k, x k) / Count n)) = 0
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard,
    mul_comm (Count n), div_mul_cancel₀ _ hcount, sub_self]

theorem row_orthogonal {n : ℕ} {x u v : Row n}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hc : inner ℝ u v = 0)
    (h1 : ∑ j, u j = 0) (h2 : ∑ j, v j = 0)
    (hn : remaining [u,v] x ≠ 0) :
    (∑ j, direction [u,v] x j) = 0 ∧ ‖direction [u,v] x‖ = 1 ∧
    inner ℝ u (direction [u,v] x) = 0 ∧ inner ℝ v (direction [u,v] x) = 0 := by
  have hr : remaining [u,v] x =
      centerRow x - (inner ℝ u (centerRow x) • u +
        inner ℝ v (centerRow x) • v) := by
    simp [remaining]
  have hs : (∑ j, remaining [u,v] x j) = 0 := by
    rw [hr]
    change (∑ j : Idx n, (centerRow x j -
      (inner ℝ u (centerRow x) * u j +
        inner ℝ v (centerRow x) * v j))) = 0
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, centerRow_sum, h1, h2]
    ring
  have hcu : inner ℝ v u = 0 := by
    rw [real_inner_comm, hc]
  have hru : inner ℝ u (remaining [u,v] x) = 0 := by
    rw [hr, inner_sub_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hu, hc]
    ring
  have hrv : inner ℝ v (remaining [u,v] x) = 0 := by
    rw [hr, inner_sub_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hv, hcu]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (∑ j : Idx n,
      ‖remaining [u,v] x‖⁻¹ * remaining [u,v] x j) = 0
    rw [← Finset.mul_sum, hs, mul_zero]
  · rw [direction, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  · rw [direction, real_inner_smul_right, hru, mul_zero]
  · rw [direction, real_inner_smul_right, hrv, mul_zero]

end Landau
