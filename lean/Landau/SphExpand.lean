-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SphereData

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace SphereCalculus
variable {n : ℕ} {x u v : Gas n} {q g : Field n} {b : ℝ → ℝ}
variable {ι : Type} [Fintype ι] {w : ι → Gas n}

private lemma frame_expansion (C : Spectrum) (z : V) :
    (∑ a, inner ℝ (C.e a) z • C.e a) = z := by
  let p : V := ∑ a, inner ℝ (C.e a) z • C.e a
  have hcoord (i : Fin 3) : inner ℝ (C.e i) (p - z) = 0 := by
    rw [inner_sub_right, sub_eq_zero]
    simp only [p, inner_sum, inner_smul_right]
    rw [Finset.sum_eq_single i]
    · simp [real_inner_self_eq_norm_sq, C.ortho.1 i]
    · intro a _ hai
      rw [C.ortho.2 (Ne.symm hai), mul_zero]
    · simp
  have hsq : ‖p - z‖ ^ 2 = 0 := by
    simpa [hcoord] using orthogonal_energy C (p - z)
  have hz : ‖p - z‖ = 0 := by
    nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

private lemma expand_vector (e : Fin 3 → V) (he : Orthonormal ℝ e) (z : V) :
    (∑ a, inner ℝ (e a) z • e a) = z := by
  let C : Spectrum :=
    { e := e
      ortho := he
      first := 3 / 2
      second := 1
      third := 1 / 2
      ordered := by norm_num
      full := by norm_num
      trace := by norm_num }
  exact frame_expansion C z

private lemma center_total (y : Gas n) :
    (∑ i, center y i) = 0 := by
  have hc : (Fintype.card (Idx n) : ℝ) = Count n := by
    simp only [Idx, Fintype.card_fin, Count]
  simp only [center, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hc,
    mul_inv_cancel₀ (count_pos n).ne', one_smul, sub_self]

private lemma axis_value (i j : Idx n) (a : V) :
    axisStep i a j = (if j = i then a else 0) - (Count n)⁻¹ • a := by
  have hs (k : Idx n) :
      (Pi.single i a : Gas n) k = if k = i then a else 0 := by
    by_cases h : k = i
    · subst k
      simp
    · simp [h, Pi.single_eq_of_ne]
  simp [axisStep, center, hs]

private lemma axis_block (e : Fin 3 → V) (he : Orthonormal ℝ e)
    (i j : Idx n) (z : V) :
    (∑ a, inner ℝ (e a) z • axisStep i (e a) j) =
      (if j = i then z else 0) - (Count n)⁻¹ • z := by
  have hf := expand_vector e he z
  have hm (a : Fin 3) :
      inner ℝ (e a) z • ((Count n)⁻¹ • e a) =
        (Count n)⁻¹ • (inner ℝ (e a) z • e a) :=
    smul_comm _ _ _
  simp only [axis_value, smul_sub, Finset.sum_sub_distrib, hm,
    ← Finset.smul_sum, hf]
  by_cases h : j = i <;> simp [h, hf]

theorem axis_resolution (e : Fin 3 → V) (he : Orthonormal ℝ e)
    (hp : ∀ i : Idx n, ∀ a : V, ∀ z : Gas n, dot (axisStep i a) z = inner ℝ a (center z i))
    (y : Gas n) :
    ∑ p, dot (axes n e p) y • axes n e p = center y := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, axes, hp, axis_block e he,
    Finset.sum_sub_distrib, ← Finset.smul_sum, center_total]
  simp

end SphereCalculus

end Landau
