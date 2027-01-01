-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Signature

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private def crossTerm (a b c d : Fin 3 → ℝ) : ℝ :=
  a ⬝ᵥ a + c ⬝ᵥ c + a ⬝ᵥ b + c ⬝ᵥ d - 2 * (a ⬝ᵥ (c + d))

private lemma crossTerm_expansion (a b c d : Fin 3 → ℝ) :
    (a + b - c - d) ⬝ᵥ (a + b - c - d) =
      crossTerm a b c d + crossTerm b a d c := by
  simp only [crossTerm, add_dotProduct, sub_dotProduct,
    dotProduct_add, dotProduct_sub, dotProduct_comm]
  ring

private lemma cross_sub_pair (x y u z : Fin 3 → ℝ) :
    (x - y) ⨯₃ (u - z) =
      (x ⨯₃ u) + (y ⨯₃ z) - (x ⨯₃ z) - (y ⨯₃ u) := by
  simp only [map_sub, LinearMap.sub_apply]
  abel

private lemma cross_pair_dot (x y z t : Fin 3 → ℝ) :
    (x ⨯₃ t) ⬝ᵥ (y ⨯₃ z) =
      (x ⬝ᵥ y) * (z ⬝ᵥ t) - (x ⬝ᵥ z) * (y ⬝ᵥ t) := by
  simp only [cross_dot_cross, dotProduct_comm] <;> ring

private lemma sum_dot_right {ι : Type} [Fintype ι]
    (x : Fin 3 → ℝ) (y : ι → Fin 3 → ℝ) :
    (∑ i, x ⬝ᵥ y i) = x ⬝ᵥ (∑ i, y i) := by
  simp only [dotProduct, Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

private lemma sum_transposed {ι : Type} [Fintype ι]
    (f : ι → ι → ℝ) :
    (∑ i, ∑ j, (f i j + f j i)) = 2 * (∑ i, ∑ j, f i j) := by
  have heq : (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j := by
    rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib]
  rw [heq, two_mul]

private lemma sum_crossTerm {ι : Type} [Fintype ι]
    (L : ι → Fin 3 → ℝ) (A : ι → ι → Fin 3 → ℝ)
    (hA : ∀ i, (∑ j, (A i j + A j i)) = 0) :
    (∑ i, ∑ j, crossTerm (L i) (L j) (A i j) (A j i)) =
      (Fintype.card ι : ℝ) * (∑ i, L i ⬝ᵥ L i) +
      (∑ i, ∑ j, A i j ⬝ᵥ A i j) +
      (∑ i, L i) ⬝ᵥ (∑ i, L i) +
      (∑ i, ∑ j, A i j ⬝ᵥ A j i) := by
  have hconst :
      (∑ i, ∑ _j : ι, L i ⬝ᵥ L i) =
        (Fintype.card ι : ℝ) * (∑ i, L i ⬝ᵥ L i) := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Finset.mul_sum]
  have hLL :
      (∑ i, ∑ j, L i ⬝ᵥ L j) =
        (∑ i, L i) ⬝ᵥ (∑ i, L i) := by
    simp_rw [sum_dot_right]
    calc
      _ = ∑ i, (∑ j, L j) ⬝ᵥ L i := by
        refine Finset.sum_congr rfl ?_
        intro i _
        exact dotProduct_comm _ _
      _ = _ := sum_dot_right _ _
  have hmixed :
      (∑ i, ∑ j, 2 * (L i ⬝ᵥ (A i j + A j i))) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.mul_sum, sum_dot_right, hA i, dotProduct_zero, mul_zero]
  simp only [crossTerm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hconst, hLL, hmixed, sub_zero]

/-- Bilinear expansion for centered arrays, without any energy normalization. -/
theorem centered_cross_sum {ι : Type} [Fintype ι] (v w : ι → Fin 3 → ℝ)
    (hv : ∑ i, v i = 0) (hw : ∑ i, w i = 0)
    (ht : ∑ i, v i ⬝ᵥ w i = 0) :
    (∑ i, ∑ j, ((v i - v j) ⨯₃ (w i - w j)) ⬝ᵥ ((v i - v j) ⨯₃ (w i - w j))) =
      2 * ((Fintype.card ι : ℝ) * (∑ i, (v i ⨯₃ w i) ⬝ᵥ (v i ⨯₃ w i)) +
      (∑ i, ∑ j, ((v i ⬝ᵥ v i) * (w j ⬝ᵥ w j) - (v i ⬝ᵥ w j)^2)) +
      (∑ i, v i ⨯₃ w i) ⬝ᵥ (∑ i, v i ⨯₃ w i) +
      (∑ i, ∑ j, (v i ⬝ᵥ v j) * (w i ⬝ᵥ w j))) := by
  let L (i : ι) := v i ⨯₃ w i
  let A (i j : ι) := v i ⨯₃ w j
  have hrow (i : ι) : (∑ j, A i j) = 0 := by
    simpa only [A, map_sum, map_zero] using
      congrArg (fun x : Fin 3 → ℝ => v i ⨯₃ x) hw
  have hcol (i : ι) : (∑ j, A j i) = 0 := by
    simpa only [A, map_sum, LinearMap.sum_apply, map_zero,
      LinearMap.zero_apply] using
      congrArg (fun x : Fin 3 → ℝ => x ⨯₃ w i) hv
  have hA (i : ι) : (∑ j, (A i j + A j i)) = 0 := by
    rw [Finset.sum_add_distrib, hrow i, hcol i, add_zero]
  have hpair (i j : ι) :
      ((v i - v j) ⨯₃ (w i - w j)) ⬝ᵥ ((v i - v j) ⨯₃ (w i - w j)) =
        crossTerm (L i) (L j) (A i j) (A j i) +
        crossTerm (L j) (L i) (A j i) (A i j) := by
    rw [cross_sub_pair]
    exact crossTerm_expansion (L i) (L j) (A i j) (A j i)
  have hdiag :
      (∑ i, ∑ j, A i j ⬝ᵥ A i j) =
        ∑ i, ∑ j, ((v i ⬝ᵥ v i) * (w j ⬝ᵥ w j) - (v i ⬝ᵥ w j)^2) := by
    simp only [A, cross_pair_dot, pow_two]
  have htrace :
      (∑ i, ∑ j, (v i ⬝ᵥ w i) * (v j ⬝ᵥ w j)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.mul_sum, ht, mul_zero]
  have hswap :
      (∑ i, ∑ j, A i j ⬝ᵥ A j i) =
        ∑ i, ∑ j, (v i ⬝ᵥ v j) * (w i ⬝ᵥ w j) := by
    simp only [A, cross_pair_dot, Finset.sum_sub_distrib, htrace, sub_zero]
  simp_rw [hpair]
  rw [sum_transposed (fun i j => crossTerm (L i) (L j) (A i j) (A j i)),
    sum_crossTerm L A hA, hdiag, hswap]

end Landau
