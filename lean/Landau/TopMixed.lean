-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.TopVariation

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private lemma step_contraction {n : ℕ} {x : Gas n} (hx : x ∈ shell n)
    (i : Idx n) (u v w : V) :
    (∑ j, inner ℝ u (x j) * inner ℝ v (axisStep i w j)) =
      inner ℝ u (x i) * inner ℝ v w := by
  have hzero (c : ℝ) : (∑ j, inner ℝ u (x j) * c) = 0 := by
    rw [← Finset.sum_mul, ← inner_sum, hx.2, inner_zero_right, zero_mul]
  simp only [axisStep, center, inner_sub_right, mul_sub, Finset.sum_sub_distrib]
  rw [hzero, sub_zero, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    rw [Pi.single_eq_of_ne hji, inner_zero_right, mul_zero]
  · simp

theorem step_mixed {n : ℕ} {x : Gas n} (hx : x ∈ shell n)
    (e : Fin 3 → V) (he : Orthonormal ℝ e) (b : Fin 3) (hb : b ≠ 0) :
    (∑ a, ∑ i, mixed x (axisStep i (e a)) (e 0) (e b) ^ 2) =
      component (e 0) x + component (e b) x := by
  have hinner (r s : Fin 3) :
      inner ℝ (e r) (e s) = if s = r then 1 else 0 := by
    by_cases h : s = r
    · subst s
      rw [if_pos rfl, real_inner_self_eq_norm_sq, he.1 r, one_pow]
    · rw [if_neg h]
      exact he.2 (Ne.symm h)
  rw [Finset.sum_comm]
  unfold component
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  have hsq (a : Fin 3) :
      mixed x (axisStep i (e a)) (e 0) (e b) ^ 2 =
        (if a = b then inner ℝ (e 0) (x i) ^ 2 else 0) +
        (if a = 0 then inner ℝ (e b) (x i) ^ 2 else 0) := by
    rw [mixed, Finset.sum_add_distrib,
      step_contraction hx i (e 0) (e b) (e a),
      step_contraction hx i (e b) (e 0) (e a),
      hinner b a, hinner 0 a]
    by_cases hab : a = b
    · subst a
      simp [hb]
    · by_cases ha : a = 0
      · subst a
        simp [Ne.symm hb]
      · simp [hab, ha]
  simp only [hsq, Finset.sum_add_distrib]
  simp

end Landau
