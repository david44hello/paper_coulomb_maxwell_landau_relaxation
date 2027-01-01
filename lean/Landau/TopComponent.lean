-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.TopVariation

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private lemma component_axis_step {n : ℕ} (i : Idx n) (u v : V) :
    component u (axisStep i v) =
      (1 - (Count n)⁻¹) * inner ℝ u v ^ 2 := by
  have hs : (∑ j : Idx n, (Pi.single i v : Gas n) j) = v := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · simp
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj]
  have hcard : (Fintype.card (Idx n) : ℝ) = Count n := by
    simp [Idx, Count]
  calc
    component u (axisStep i v) =
        ∑ j : Idx n,
          ((if j = i then (1 - 2 * (Count n)⁻¹) * inner ℝ u v ^ 2 else 0) +
            ((Count n)⁻¹ * inner ℝ u v) ^ 2) := by
      unfold component
      refine Finset.sum_congr rfl ?_
      intro j _
      simp only [axisStep, center, hs, inner_sub_right, inner_smul_right]
      by_cases hj : j = i
      · subst j
        rw [Pi.single_eq_same, if_pos rfl]
        ring
      · rw [Pi.single_eq_of_ne hj, inner_zero_right, if_neg hj]
        ring
    _ = (1 - (Count n)⁻¹) * inner ℝ u v ^ 2 := by
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
        if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
      have hinv : Count n * (Count n)⁻¹ = 1 :=
        mul_inv_cancel₀ (count_pos n).ne'
      linear_combination (Count n)⁻¹ * inner ℝ u v ^ 2 * hinv

private lemma sum_component_axis_step {n : ℕ} (u v : V) :
    (∑ i : Idx n, component u (axisStep i v)) =
      (Count n - 1) * inner ℝ u v ^ 2 := by
  have hcard : (Fintype.card (Idx n) : ℝ) = Count n := by
    simp [Idx, Count]
  simp only [component_axis_step, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, hcard]
  rw [← mul_assoc, mul_sub, mul_one, mul_inv_cancel₀ (count_pos n).ne']

theorem step_component {n : ℕ} (e : Fin 3 → V) (he : Orthonormal ℝ e) :
    (∑ a, ∑ i : Idx n, component (e 0) (axisStep i (e a))) = Count n - 1 := by
  have h00 : inner ℝ (e 0) (e 0) = 1 := by
    rw [real_inner_self_eq_norm_sq, he.1 0, one_pow]
  have h01 : inner ℝ (e 0) (e 1) = 0 :=
    he.2 (by decide : (0 : Fin 3) ≠ 1)
  have h02 : inner ℝ (e 0) (e 2) = 0 :=
    he.2 (by decide : (0 : Fin 3) ≠ 2)
  rw [Fin.sum_univ_three]
  simp only [sum_component_axis_step, h00, h01, h02]
  ring

end Landau
