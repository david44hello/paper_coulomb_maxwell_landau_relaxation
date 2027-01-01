-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Shell

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem affine_shell {n : ℕ} (u : V) {T : ℝ} (hT : 0 < T) {x : Gas n}
    (hx : x ∈ shell n) :
    (∑ i, affine u T x i) = Count n • u ∧
    (∑ i, ‖affine u T x i - u‖ ^ 2) = 3 * Count n * T := by
  change energy x = 3 * Count n ∧ (∑ i, x i) = 0 at hx
  obtain ⟨he, hs⟩ := hx
  unfold energy at he
  constructor
  · change (∑ i, (u + √T • x i)) = Count n • u
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, hs, smul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    exact (Nat.cast_smul_eq_nsmul ℝ (n + 2) u).symm
  · simp only [affine, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg T), mul_pow, Real.sq_sqrt hT.le]
    rw [← Finset.mul_sum, he, mul_comm]

theorem affine_inverse {n : ℕ} (u : V) {T : ℝ} (hT : 0 < T) (x : Gas n) :
    (fun i => (√T)⁻¹ • (affine u T x i - u)) = x := by
  funext i
  simp only [affine, add_sub_cancel_left]
  rw [smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.mpr hT).ne', one_smul]

private theorem affine_grad_at {n : ℕ} (u : V) (T : ℝ)
    (f : Field n) (hf : Differentiable ℝ f) (x : Gas n) (i : Idx n) :
    grad (f ∘ affine u T) x i = √T • grad f (affine u T x) i := by
  have ha : HasFDerivAt (affine u T)
      (√T • ContinuousLinearMap.id ℝ (Gas n)) x := by
    exact ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul (√T)).const_add
      (fun _ : Idx n => u)
  have hd := (hf (affine u T x)).hasFDerivAt.comp x ha
  have hsmul (v : Gas n) :
      (√T • ContinuousLinearMap.id ℝ (Gas n)) v = √T • v := by
    rfl
  ext k
  change fderiv ℝ (f ∘ affine u T) x
      (Pi.single i (EuclideanSpace.single k 1)) =
    √T • fderiv ℝ f (affine u T x)
      (Pi.single i (EuclideanSpace.single k 1))
  rw [hd.fderiv, ContinuousLinearMap.comp_apply, hsmul, map_smul]

private theorem cross_smul_swap (c : ℝ) (a b : V) :
    cross a (c • b) = cross (c • a) b := by
  change WithLp.toLp 2 (a.ofLp ⨯₃ (c • b.ofLp)) =
    WithLp.toLp 2 ((c • a.ofLp) ⨯₃ b.ofLp)
  simp only [map_smul, LinearMap.smul_apply]

theorem affine_rotation {n : ℕ} (u : V) {T : ℝ} (hT : 0 < T)
    (f : Field n) (hf : Differentiable ℝ f) (x : Gas n) (i j : Idx n) :
    rotation (f ∘ affine u T) i j x = rotation f i j (affine u T x) := by
  have hv : affine u T x i - affine u T x j = √T • (x i - x j) := by
    simp only [affine, add_sub_add_left_eq_sub, smul_sub]
  unfold rotation
  rw [affine_grad_at u T f hf x i, affine_grad_at u T f hf x j,
    ← smul_sub, hv]
  exact cross_smul_swap _ _ _

end Landau
