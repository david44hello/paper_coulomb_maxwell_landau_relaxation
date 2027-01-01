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

private lemma gas_coordinate_sum (z : Gas n) :
    (∑ i : Idx n, ∑ j : Fin 3, z i j •
      (Pi.single i (EuclideanSpace.single j 1) : Gas n)) = z := by
  have hs (j k : Fin 3) :
      (EuclideanSpace.single j (1 : ℝ) : V) k = if k = j then 1 else 0 := by
    fin_cases j <;> fin_cases k <;> rfl
  funext i
  rw [Finset.sum_apply, Finset.sum_eq_single i]
  · simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_eq_same]
    ext k
    fin_cases k <;> simp [Fin.sum_univ_succ, hs]
  · intro l _ hl
    simp [Finset.sum_apply, Pi.single_apply, hl, Ne.symm hl]
  · simp

theorem gradient_pair (q : Field n) (x z : Gas n) :
    fderiv ℝ q x z = dot (grad q x) z := by
  conv_lhs => rw [← gas_coordinate_sum z]
  unfold dot
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [map_sum, PiLp.inner_apply]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [map_smul, smul_eq_mul, Real.inner_apply] <;>
    first | rfl | exact mul_comm _ _

end SphereCalculus

end Landau
