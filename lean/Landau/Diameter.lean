-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.GasReference

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

variable {n : ℕ}

theorem count_pos (n : ℕ) : 0 < Count n := by
  unfold Count
  positivity

theorem diameter_sq {x : Gas n} (hx : energy x = 3 * Count n) (i j : Idx n) :
    ‖x i - x j‖ ^ 2 ≤ 6 * Count n := by
  by_cases hij : i = j
  · subst j
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]
    exact mul_nonneg (by norm_num) (count_pos n).le
  have hp : ‖x i‖ ^ 2 + ‖x j‖ ^ 2 ≤ 3 * Count n := by
    rw [← hx, energy, ← Finset.sum_pair (f := fun l => ‖x l‖ ^ 2) hij]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  have hd := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (x i) (x j)) 2
  nlinarith [sq_nonneg (‖x i‖ - ‖x j‖)]

theorem weight_compare {x : Gas n} (hx : energy x = 3 * Count n) (i j : Idx n)
    {γ : ℝ} (hγ : γ ≤ 0) :
    pairWeight 0 (x i - x j) ≤
      ENNReal.ofReal ((6 * Count n) ^ (|γ| / 2)) * pairWeight γ (x i - x j) := by
  have hn : 0 < 6 * Count n := mul_pos (by norm_num) (count_pos n)
  have hp : 0 < (6 * Count n) ^ (|γ| / 2) := Real.rpow_pos_of_pos hn _
  have ne : ENNReal.ofReal ((6 * Count n) ^ (|γ| / 2)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hp).ne'
  have hle := ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (diameter_sq hx i j))
    (show 0 ≤ |γ| / 2 by positivity)
  rw [ENNReal.ofReal_rpow_of_pos hn] at hle
  unfold pairWeight
  rw [zero_div, ENNReal.rpow_zero, show γ / 2 = -(|γ| / 2) by rw [abs_of_nonpos hγ]; ring,
    ENNReal.rpow_neg]
  exact (ENNReal.mul_inv_cancel ne ENNReal.ofReal_ne_top).ge.trans
    (mul_le_mul' le_rfl (ENNReal.inv_le_inv.mpr hle))

theorem cost_compare (g : Flux n) {γ : ℝ} (hγ : γ ≤ 0) :
    cost 0 g ≤ ENNReal.ofReal ((6 * Count n) ^ (|γ| / 2)) * cost γ g := by
  unfold cost
  rw [mul_left_comm (ENNReal.ofReal ((6 * Count n) ^ (|γ| / 2)))]
  refine mul_le_mul' le_rfl ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [gas_shell n] with x hx
  rw [← mul_assoc]
  exact mul_le_mul' (weight_compare hx.1 i j hγ) le_rfl

/-- Diameter comparison passes through the graph closure, even at infinite dissipation. -/
theorem production_compare (F : Field n) {γ : ℝ} (hγ : γ ≤ 0) :
    production 0 F ≤ ENNReal.ofReal ((6 * Count n) ^ (|γ| / 2)) * production γ F := by
  have hn : 0 < 6 * Count n := mul_pos (by norm_num) (count_pos n)
  have hp : 0 < (6 * Count n) ^ (|γ| / 2) := Real.rpow_pos_of_pos hn _
  have d := ENNReal.div_le_iff' (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
    (x := production 0 F) (z := production γ F)
  apply d.mp
  unfold production
  refine le_iInf fun g => ?_
  apply (ENNReal.div_le_iff' (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).mpr
  exact le_trans (iInf_le _ g) (cost_compare g.val hγ)

/-- Corollary 3.1 from the Maxwell inequality. No symmetry or finite entropy condition. -/
theorem soft_of_maxwell {C γ : ℝ} (hc : 0 < C) (hl : MaxwellLSI C) (hγ : γ ≤ 0) :
    Unconditional C γ := by
  intro m hm F hF
  have h0 : F ∘ affine (0 : V) 1 = F := by
    funext x
    change F (affine 0 1 x) = F x
    apply congrArg F
    funext i
    simp [affine]
  have hbase := hl m hm 0 1 zero_lt_one F (h0.symm ▸ hF)
  rw [h0] at hbase
  have hn := count_pos m
  apply (ENNReal.div_le_iff' (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    ENNReal.ofReal_ne_top).mpr
  rw [ENNReal.ofReal_mul hc.le, mul_assoc]
  exact hbase.trans (mul_le_mul' le_rfl (production_compare F hγ))

end Landau
