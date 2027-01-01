-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Signature

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem frobenius_sum {ι : Type} [Fintype ι] (v w : ι → Fin 3 → ℝ) :
    (∑ i, ∑ j, (v i ⬝ᵥ v j) * (w i ⬝ᵥ w j)) =
      ∑ a, ∑ b, (∑ i, v i a * w i b)^2 := by
  simp only [dotProduct, pow_two, Finset.sum_mul]
  simp only [Finset.mul_sum]
  conv_lhs =>
    enter [2, i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  conv_lhs =>
    enter [2, i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem centered_coercivity {ι : Type} [Fintype ι] (v w : ι → Fin 3 → ℝ)
    (hs : ∑ i, v i ⬝ᵥ v i = 3 * (Fintype.card ι : ℝ)) :
    (∑ i, ∑ j, ((v i ⬝ᵥ v i) * (w j ⬝ᵥ w j) - (v i ⬝ᵥ w j)^2)) =
      ∑ j, (3 * (Fintype.card ι : ℝ) * (w j ⬝ᵥ w j) - ∑ i, (v i ⬝ᵥ w j)^2) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hs]

end Landau
