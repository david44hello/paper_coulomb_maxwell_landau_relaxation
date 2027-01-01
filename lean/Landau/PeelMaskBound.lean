-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.PeelRewards
public import Landau.PeelSlowSingle
public import Landau.PeelMaskPair
public import Landau.PeelSumRule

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

private lemma slow_mask_summand (hc : MarkCut L ψ) (hl : 48 ≤ L)
    (A : Finset (Idx n)) (x : Gas n) (i j : Idx n) :
    fastWeight ψ A x *
      ‖(∏ k ∈ Aᶜ.erase i, ψ (‖x k‖^2)) •
        rotation (fun v => ψ (‖v i‖^2)) i j x‖^2 ≤
      edgeTerm ψ A L x i * ‖x j‖^2 := by
  have hp : 0 ≤ partialWeight ψ A i x := by
    unfold partialWeight
    exact mul_nonneg (bulk_weight hc A x).1 (sq_nonneg _)
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← mul_assoc,
    edgeTerm, mul_assoc (partialWeight ψ A i x)]
  exact mul_le_mul_of_nonneg_left (slow_single hc hl i j x) hp

theorem slow_mask_bound (hc : MarkCut L ψ) (hl : 48 ≤ L)
    (A : Finset (Idx n)) (x : Gas n) (i : Idx n) (hi : i ∈ Aᶜ) (j : Idx n) (hj : j ∈ Aᶜ) :
    fastWeight ψ A x * ‖rotation (slowMask ψ A) i j x‖^2 ≤
      2 * (edgeTerm ψ A L x i * ‖x j‖^2 + edgeTerm ψ A L x j * ‖x i‖^2) := by
  by_cases hij : i = j
  · subst j
    have hz : rotation (slowMask ψ A) i i x = 0 := by
      ext a
      change rotation (slowMask ψ A) i i x a = 0
      rw [← rotation_speed]
      simp [pairDirection, pushPair]
    rw [hz, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
    have he := edgeTerm_pos hc A x i
    positivity
  · rw [slow_product_rule hc i j hij hi hj x]
    refine le_trans
      (mul_le_mul_of_nonneg_left (norm_add_sq _ _) (bulk_weight hc A x).1) ?_
    rw [← mul_add, mul_left_comm (fastWeight ψ A x) 2, mul_add (fastWeight ψ A x)]
    exact mul_le_mul_of_nonneg_left
      (add_le_add (slow_mask_summand hc hl A x i j)
        (slow_mask_summand hc hl A x j i)) (by norm_num)

end Peel

end Landau
