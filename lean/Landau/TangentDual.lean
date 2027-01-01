-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Geometry

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private lemma td_real (a b : ℝ) : inner ℝ a b = b * a := by
  first
    | (simp; done)
    | (simp [mul_comm]; done)

private lemma td_basis (w : V) :
    w = ∑ k : Fin 3, w k • EuclideanSpace.single k (1 : ℝ) := by
  ext j
  simp only [WithLp.ofLp_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    first
      | (simp [PiLp.single_apply, hk.symm]; done)
      | (simp [EuclideanSpace.single_apply, hk.symm]; done)
      | (simp [Pi.single_apply, hk.symm]; done)
      | (simp [hk, hk.symm]; done)
  · intro h
    exact absurd (Finset.mem_univ j) h

private lemma td_slot {n : ℕ} (L : Gas n →L[ℝ] ℝ) (i : Idx n) (w : V) :
    L (Pi.single i w) =
      ∑ k : Fin 3, w k * L (Pi.single i (EuclideanSpace.single k (1 : ℝ))) := by
  obtain ⟨T, hT⟩ : ∃ T : V →ₗ[ℝ] ℝ, ∀ u : V, T u = L (Pi.single i u) :=
    ⟨(L : Gas n →ₗ[ℝ] ℝ).comp (LinearMap.single ℝ (fun _ : Idx n => V) i),
      fun _ => rfl⟩
  calc L (Pi.single i w) = T w := (hT w).symm
    _ = T (∑ k : Fin 3, w k • EuclideanSpace.single k (1 : ℝ)) :=
        congrArg (fun u => T u) (td_basis w)
    _ = ∑ k : Fin 3, T (w k • EuclideanSpace.single k (1 : ℝ)) := map_sum T _ _
    _ = ∑ k : Fin 3, w k * L (Pi.single i (EuclideanSpace.single k (1 : ℝ))) :=
        Finset.sum_congr rfl fun k _ => by rw [map_smul, hT, smul_eq_mul]

private lemma td_grad {n : ℕ} (f : Field n) (x v : Gas n) :
    fderiv ℝ f x v = ∑ i, inner ℝ (grad f x i) (v i) := by
  have hi : ∀ i, inner ℝ (grad f x i) (v i) = fderiv ℝ f x (Pi.single i (v i)) := by
    intro i
    rw [td_slot (fderiv ℝ f x) i (v i), PiLp.inner_apply]
    exact Finset.sum_congr rfl fun k _ => td_real _ _
  calc fderiv ℝ f x v = fderiv ℝ f x (∑ i, Pi.single i (v i)) :=
        congrArg (fun u => fderiv ℝ f x u) (Finset.univ_sum_single v).symm
    _ = ∑ i, fderiv ℝ f x (Pi.single i (v i)) := map_sum (fderiv ℝ f x) _ _
    _ = ∑ i, inner ℝ (grad f x i) (v i) :=
        Finset.sum_congr rfl fun i _ => (hi i).symm

theorem tangent_derivative {n : ℕ} (f : Field n) {x v : Gas n} (hv : Tangent x v) :
    fderiv ℝ f x v = ∑ i, inner ℝ (sphereGrad f x i) (v i) := by
  obtain ⟨h0, h1⟩ := hv
  have hi : ∀ i, inner ℝ (sphereGrad f x i) (v i) =
      inner ℝ (grad f x i) (v i)
        - inner ℝ ((Count n)⁻¹ • ∑ j, grad f x j) (v i)
        - ((∑ r, inner ℝ (x r) (grad f x r)) / (3 * Count n)) * inner ℝ (x i) (v i) := by
    intro i
    change inner ℝ ((grad f x i - (Count n)⁻¹ • ∑ j, grad f x j)
      - ((∑ r, inner ℝ (x r) (grad f x r)) / (3 * Count n)) • x i) (v i) = _
    rw [inner_sub_left, inner_sub_left, real_inner_smul_left (x i) (v i)]
  have ha : ∑ i, inner ℝ ((Count n)⁻¹ • ∑ j, grad f x j) (v i) = 0 := by
    rw [← inner_sum, h0, inner_zero_right]
  have hb : ∀ c : ℝ, ∑ i, c * inner ℝ (x i) (v i) = 0 := by
    intro c
    rw [← Finset.mul_sum, h1, mul_zero]
  have hs : ∑ i, inner ℝ (sphereGrad f x i) (v i) =
      ∑ i, (inner ℝ (grad f x i) (v i)
        - inner ℝ ((Count n)⁻¹ • ∑ j, grad f x j) (v i)
        - ((∑ r, inner ℝ (x r) (grad f x r)) / (3 * Count n)) * inner ℝ (x i) (v i)) :=
    Finset.sum_congr rfl fun i _ => hi i
  rw [td_grad, hs, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ha, hb, sub_zero, sub_zero]

end Landau
