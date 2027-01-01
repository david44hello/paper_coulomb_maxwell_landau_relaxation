-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.TopVariation

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem collinearity_lt_one {n : ℕ} {x : Gas n} (hx : x ∈ shell n) :
    collinearity x < 1 := by
  have hn : 0 < Count n := count_pos n
  have henergy : 0 < energy x := by
    rw [hx.1]
    exact mul_pos (by norm_num) hn
  have hex : ∃ i, x i ≠ 0 := by
    by_contra! h
    simp [energy, h] at henergy
  obtain ⟨i, hi⟩ := hex
  have hi' : 0 < ‖x i‖ := norm_pos_iff.mpr hi
  let e : {v : V // ‖v‖ = 1} :=
    ⟨‖x i‖⁻¹ • x i, by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hi'),
        inv_mul_cancel₀ hi'.ne']⟩
  have he : 0 < inner ℝ (x i) e.val := by
    change 0 < inner ℝ (x i) (‖x i‖⁻¹ • x i)
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
    exact mul_pos (inv_pos.mpr hi') (pow_pos hi' 2)
  let f : {v : V // ‖v‖ = 1} → ℝ :=
    fun u => (∑ j, inner ℝ (x j) u.val ^ 2) / Count n
  have hb : BddAbove (Set.range f) := by
    refine ⟨energy x / Count n, ?_⟩
    rintro _ ⟨u, rfl⟩
    change (∑ j, inner ℝ (x j) u.val ^ 2) / Count n ≤
      (∑ j, ‖x j‖ ^ 2) / Count n
    apply div_le_div_of_nonneg_right _ hn.le
    apply Finset.sum_le_sum
    intro j _
    have h : ‖inner ℝ (x j) u.val‖ ≤ ‖x j‖ * ‖u.val‖ :=
      norm_inner_le_norm _ _
    rw [Real.norm_eq_abs, u.property, mul_one] at h
    calc
      inner ℝ (x j) u.val ^ 2 = |inner ℝ (x j) u.val| ^ 2 := (sq_abs _).symm
      _ ≤ ‖x j‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
  have hf : 0 < f e := by
    change 0 < (∑ j, inner ℝ (x j) e.val ^ 2) / Count n
    apply div_pos _ hn
    exact lt_of_lt_of_le (pow_pos he 2)
      (Finset.single_le_sum (f := fun j => inner ℝ (x j) e.val ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  have hsup : 0 < ⨆ u, f u :=
    lt_of_lt_of_le hf (le_ciSup hb e)
  change 1 - (⨆ u, f u) / 3 < 1
  exact sub_lt_self _ (div_pos hsup (by norm_num))

end Landau
