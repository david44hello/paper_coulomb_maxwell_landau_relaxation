-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.PeelBulk
public import Landau.PeelProduct
public import Landau.MarkMaskSmooth

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

namespace Peel

open scoped ContDiff
variable {n : ℕ} {B K L γ : ℝ} {f : Gas n → ℝ} {v : Gas n} {A : Finset (Idx n)}

variable {k : ℕ} {r : Frame A k}
variable {ν : Measure (Data A)}
variable {u : Field n} {ψ : ℝ → ℝ} {p : Family n}


def edgeTerm (ψ : ℝ → ℝ) (A : Finset (Idx n)) (L : ℝ) (x : Gas n) (i : Idx n) :=
  partialWeight ψ A i x * (if L < ‖x i‖^2 then ‖x i‖^2 else 0)

lemma edgeTerm_pos (hc : MarkCut L ψ) (A : Finset (Idx n)) (x : Gas n) (i : Idx n) :
    0 ≤ edgeTerm ψ A L x i := by
  refine mul_nonneg (mul_nonneg (bulk_weight hc A x).1 (sq_nonneg _)) ?_
  split <;> positivity

lemma double_edge (hc : MarkCut L ψ) (A : Finset (Idx n)) (x : Gas n) (hx : x ∈ shell n) :
    (∑ i ∈ Aᶜ, ∑ j ∈ Aᶜ,
      (edgeTerm ψ A L x i * ‖x j‖^2 + edgeTerm ψ A L x j * ‖x i‖^2)) ≤
      6 * Count n * ∑ i ∈ Aᶜ, edgeTerm ψ A L x i := by
  have he : (∑ j ∈ Aᶜ, ‖x j‖^2) ≤ 3 * Count n := by
    rw [← hx.1]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun j _ _ => sq_nonneg _)
  have h := mul_le_mul_of_nonneg_left he
    (Finset.sum_nonneg (s := Aᶜ) fun i _ => edgeTerm_pos hc A x i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  linarith only [h]

lemma norm_add_sq (v w : V) :
    ‖v + w‖^2 ≤ 2 * ‖v‖^2 + 2 * ‖w‖^2 := by
  have ht := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le v w) 2
  nlinarith [sq_nonneg (‖v‖ - ‖w‖)]

lemma slow_charge_sum (hc : MarkCut L ψ) (hu : ContDiff ℝ ∞ u)
    (A : Finset (Idx n)) (x : Gas n) (hx : x ∈ shell n)
    (hmask : ∀ i ∈ Aᶜ, ∀ j ∈ Aᶜ,
      fastWeight ψ A x * ‖rotation (slowMask ψ A) i j x‖^2 ≤
      2 * (edgeTerm ψ A L x i * ‖x j‖^2 + edgeTerm ψ A L x j * ‖x i‖^2)) :
    slowCharge u ψ A x ≤
      2 * (maskWeight (fun s => ψ s ^ 2) A x *
        (∑ i ∈ Aᶜ, ∑ j ∈ Aᶜ, ‖rotation u i j x‖^2)) +
      24 * Count n * u x ^ 2 * ∑ i ∈ Aᶜ, edgeTerm ψ A L x i := by
  let R := fun i j => edgeTerm ψ A L x i * ‖x j‖^2 + edgeTerm ψ A L x j * ‖x i‖^2
  have hsum : slowCharge u ψ A x ≤ ∑ i ∈ Aᶜ, ∑ j ∈ Aᶜ,
      (2 * (maskWeight (fun s => ψ s ^ 2) A x * ‖rotation u i j x‖^2) +
      4 * u x ^ 2 * R i j) := by
    unfold slowCharge
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    unfold slowField
    rw [rotation_product (hu.differentiable (by simp))
      ((slow_smooth hc A).differentiable (by simp)),mask_decomposition]
    refine (mul_le_mul_of_nonneg_left (norm_add_sq _ _) (bulk_weight hc A x).1).trans ?_
    simp only [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,R]
    unfold fastWeight at hmask ⊢
    linarith only [mul_le_mul_of_nonneg_left (hmask i hi j hj) (sq_nonneg (u x))]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  refine hsum.trans (add_le_add le_rfl ?_)
  unfold R
  linarith only [mul_le_mul_of_nonneg_left (double_edge hc A x hx) (sq_nonneg (u x))]

end Peel

end Landau
