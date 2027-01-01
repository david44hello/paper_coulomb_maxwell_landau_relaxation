-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.PrincipalAxesSpectrum
public import Landau.PrincipalAxesInner
public import Landau.PrincipalAxesTriple

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace PrincipalAxes

variable {n : ℕ} {x : Gas n} {z e : V} {a : ℝ}

/-- Nonzero Krylov determinant forces positive simple spectrum. -/
theorem axes_of_witness (hx : witness x ≠ 0) : Nonempty (Axes x) := by
  obtain ⟨e,d,ho,hd,hg⟩ := ordered_basis x
  have he (i : Fin 3) (v : V) : inner ℝ (e i) (gram x v) = d i * inner ℝ (e i) v := by
    rw [← (gram_row x _ _).2,hg,real_inner_smul_left]
  have hee (i : Fin 3) : inner ℝ (e i) (e i) = 1 := by
    rw [real_inner_self_eq_norm_sq,ho.1]
    norm_num
  have hnorm (i : Fin 3) : ‖spatialRow x (e i)‖^2 = d i := by
    rw [← real_inner_self_eq_norm_sq, ← (gram_row x _ _).1, he, hee, mul_one]
  have hnz (i : Fin 3) : d i * inner ℝ (e i) probe ≠ 0 := by
    intro hz
    apply ho.ne_zero i
    apply triple_test hx
    · rw [he,hz]
    · rw [he,he,hz,mul_zero]
    · rw [he,he,he,hz,mul_zero,mul_zero]
  have hsep : Function.Injective d := by
    intro i j hij
    by_contra hne
    let z := inner ℝ (e j) probe • e i - inner ℝ (e i) probe • e j
    have heig (v : V) : inner ℝ z (gram x v) = d i * inner ℝ z v := by
      unfold z
      simp only [inner_sub_left,real_inner_smul_left,he,hij]
      ring
    have hp : inner ℝ z probe = 0 := by
      unfold z
      simp only [inner_sub_left, real_inner_smul_left]
      ring
    have hz : z = 0 := by
      apply triple_test hx
      · rw [heig,hp,mul_zero]
      · rw [heig,heig,hp,mul_zero,mul_zero]
      · rw [heig,heig,heig,hp,mul_zero,mul_zero,mul_zero]
    have hzi : inner ℝ z (e i) = 0 := by rw [hz,inner_zero_left]
    unfold z at hzi
    rw [inner_sub_left,real_inner_smul_left,real_inner_smul_left,hee,ho.2 (Ne.symm hne),
      mul_zero,sub_zero,mul_one] at hzi
    exact hnz j (by rw [hzi,mul_zero])
  refine ⟨⟨e,ho,?_,?_,?_⟩⟩
  · intro i j hij
    dsimp only
    rw [hnorm,hnorm]
    exact lt_of_le_of_ne (hd hij.le) (fun h => hij.ne (hsep h.symm))
  · exact lt_of_le_of_ne (sq_nonneg _) (fun h => hnz 2 (by rw [← hnorm,← h,zero_mul]))
  · intro i j hij
    rw [← (gram_row x _ _).1,he,ho.2 hij,mul_zero]

end PrincipalAxes

end Landau
