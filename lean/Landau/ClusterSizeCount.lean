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

theorem sum_tiers {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V)
    (Q : Idx n → Idx n → ℝ) (A : Finset (Idx n))
    (h1 : ∀ i ∈ A, ∀ j ∈ A, Q i j ≤ U)
    (h2 : ∀ i ∈ A, ∀ j ∉ A, Q i j ≤ V)
    (h3 : ∀ i ∉ A, ∀ j ∈ A, Q i j ≤ V)
    (h4 : ∀ i ∉ A, ∀ j ∉ A, Q i j ≤ 0) :
    (∑ i, ∑ j, Q i j) ≤ (A.card : ℝ)^2 * U + 2 * A.card * Count n * V := by
  let w : Idx n → ℝ := fun i => if i ∈ A then 1 else 0
  have hw : (∑ i, w i) = (A.card : ℝ) := by
    have hf : (Finset.univ : Finset (Idx n)).filter (fun i => i ∈ A) = A := by
      ext i
      simp
    dsimp only [w]
    rw [← Finset.sum_filter, hf]
    simp
  have hconst (c : ℝ) : (∑ _i : Idx n, c) = Count n * c := by
    simp [Finset.sum_const, nsmul_eq_mul, Idx, Count]
  calc
    (∑ i, ∑ j, Q i j) ≤
        ∑ i, ∑ j, (w i * w j * U + w i * V + w j * V) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      by_cases hi : i ∈ A
      · by_cases hj : j ∈ A
        · simp only [w, if_pos hi, if_pos hj, one_mul]
          linarith [h1 i hi j hj]
        · simpa [w, hi, hj] using h2 i hi j hj
      · by_cases hj : j ∈ A
        · simpa [w, hi, hj] using h3 i hi j hj
        · simpa [w, hi, hj] using h4 i hi j hj
    _ = (A.card : ℝ)^2 * U + 2 * A.card * Count n * V := by
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
        hw, hconst]
      ring

end Cluster

end Landau
