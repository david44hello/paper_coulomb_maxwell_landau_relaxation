-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.PeelRewards
public import Landau.BallDiameter

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Peel

variable {n : ℕ} {B K L γ : ℝ} {f : Gas n → ℝ} {v : Gas n} {A : Finset (Idx n)}

variable {k : ℕ} {r : Frame A k}
variable {ν : Measure (Data A)}
variable {u : Field n} {ψ : ℝ → ℝ}

private lemma seven_shell_energy {y : Gas 5} (hy : y ∈ shell 5) :
    (∑ j, ‖y j‖ ^ 2) = 21 := by
  change energy y = 21
  rw [hy.1]
  norm_num [Count]

private lemma seven_pair_energy {y : Gas 5} (hy : y ∈ shell 5)
    (p q : Idx 5) (hpq : p ≠ q) :
    ‖y p‖ ^ 2 + ‖y q‖ ^ 2 ≤ 21 := by
  have hm : p ∉ ({q} : Finset (Idx 5)) := by simp [hpq]
  calc
    ‖y p‖ ^ 2 + ‖y q‖ ^ 2 =
        ∑ j ∈ ({p, q} : Finset (Idx 5)), ‖y j‖ ^ 2 := by
      rw [Finset.sum_insert hm, Finset.sum_singleton]
    _ ≤ ∑ j, ‖y j‖ ^ 2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro j _ _
      exact sq_nonneg _
    _ = 21 := seven_shell_energy hy

private lemma seven_affine_energy {y : Gas 5} (hy : y ∈ shell 5)
    (z : V) (t : ℝ) :
    (∑ j, ‖z + t • y j‖ ^ 2) = 7 * ‖z‖ ^ 2 + t ^ 2 * 21 := by
  have hinner (s : Finset (Idx 5)) :
      (∑ j ∈ s, inner ℝ z (t • y j)) =
        inner ℝ z (t • ∑ j ∈ s, y j) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, ih,
        smul_add, inner_add_right]
  have hz : (∑ j, inner ℝ z (t • y j)) = 0 := by
    rw [hinner, hy.2, smul_zero, inner_zero_right]
  have hterm (j : Idx 5) :
      ‖z + t • y j‖ ^ 2 =
        ‖z‖ ^ 2 + 2 * inner ℝ z (t • y j) + t ^ 2 * ‖y j‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hz, seven_shell_energy hy, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  norm_num [Idx]

private lemma seven_fill_energy (r : Frame A 5) (a : Data A)
    {y : Gas 5} (hy : y ∈ shell 5) (hv : 0 ≤ variance 5 a) :
    (∑ j, ‖fill r a y (r.inc j)‖ ^ 2) = 3 * Count n - observed a := by
  simp only [r.fill_at]
  rw [seven_affine_energy hy, Real.sq_sqrt hv]
  unfold offset variance used
  rw [norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hc : Count 5 = 7 := by norm_num [Count]
  rw [hc]
  ring

theorem hot_special (r : Frame A 5) (a : Data A) {y : Gas 5} (hy : y ∈ shell 5)
    (hl : 48 ≤ L) {i : Idx n} (hi : i ∈ Aᶜ) (hx : fill r a y ∈ special L Aᶜ i) :
    6 ≤ 21 * variance 5 a ∧ L < 3 * Count n - observed a := by
  have hi' : r.inc (r.back i) = i :=
    r.right i (Finset.mem_compl.mp hi)
  have hfast : L < ‖fill r a y (r.inc (r.back i))‖ ^ 2 := by
    rw [hi']
    exact hx.1
  obtain ⟨j, hj⟩ := exists_ne (r.back i)
  have hji : r.inc j ≠ i := by
    intro h
    exact hj (r.inc.injective (h.trans hi'.symm))
  have hslow : ‖fill r a y (r.inc j)‖ ^ 2 ≤ L / 4 :=
    hx.2 (r.inc j) (Finset.mem_compl.mpr (r.outside j)) hji
  have hpair := fast_pair (by linarith : 0 < L) hfast hslow (offset 5 a)
  simp only [r.fill_at, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs] at hpair
  have hbound : L / 8 ≤ (√(variance 5 a)) ^ 2 * 21 := by
    rw [← mul_add] at hpair
    exact hpair.trans (mul_le_mul_of_nonneg_left
      (seven_pair_energy hy (r.back i) j hj.symm) (sq_nonneg _))
  have hv : 0 ≤ variance 5 a := by
    by_contra! h
    rw [Real.sqrt_eq_zero_of_nonpos h.le] at hbound
    linarith
  rw [Real.sq_sqrt hv] at hbound
  refine ⟨by linarith, ?_⟩
  rw [← seven_fill_energy r a hy hv]
  refine lt_of_lt_of_le hfast ?_
  exact Finset.single_le_sum
    (f := fun j : Idx 5 => ‖fill r a y (r.inc j)‖ ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ (r.back i))

end Peel

end Landau
