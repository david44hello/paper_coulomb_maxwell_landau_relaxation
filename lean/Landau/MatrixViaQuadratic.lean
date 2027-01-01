-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Geometry

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

/-- Pairing with a standard basis vector reads off a coordinate. -/
private lemma inner_single_one (v : V) (a : Fin 3) :
    inner ℝ v (EuclideanSpace.single a (1 : ℝ)) = v a := by
  rw [EuclideanSpace.inner_single_right]
  simp

/-- Expansion of a finite sum of squares of sums. -/
private lemma sum_sq_expand {ι : Type*} [Fintype ι] (p q : ι → ℝ) :
    ∑ i, (p i + q i) ^ 2 = ∑ i, p i ^ 2 + 2 * ∑ i, p i * q i + ∑ i, q i ^ 2 := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem covariance_eq_of_polarization {n : ℕ} (x y : Gas n)
    (h : ∀ z : V, (∑ i, inner ℝ (x i) z ^ 2) / Count n =
      (∑ i, inner ℝ (y i) z ^ 2) / Count n) :
    covariance x = covariance y := by
  ext a b
  have ha := h (EuclideanSpace.single a (1 : ℝ))
  have hb := h (EuclideanSpace.single b (1 : ℝ))
  have hab := h (EuclideanSpace.single a (1 : ℝ) + EuclideanSpace.single b (1 : ℝ))
  simp only [inner_add_right, inner_single_one] at ha hb hab
  have key : ∀ u : Gas n, ∑ i, (u i a + u i b) ^ 2 =
      ∑ i, u i a ^ 2 + 2 * ∑ i, u i a * u i b + ∑ i, u i b ^ 2 :=
    fun u => sum_sq_expand (fun i => u i a) (fun i => u i b)
  rw [key x, key y] at hab
  change (∑ i, x i a * x i b) / Count n = (∑ i, y i a * y i b) / Count n
  linear_combination (hab - ha - hb) / 2

end Landau
