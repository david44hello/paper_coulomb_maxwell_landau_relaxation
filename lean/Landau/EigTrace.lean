-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.VariationData

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace Variation
variable {n : ℕ} {x : Gas n} {M : Forms3 n} {e : Frame3} {d : Fin 3 → ℝ}
variable {a b c r s h L : Field n}

theorem trace (e : Frame3) (d : Fin 3 → ℝ)
    (h : ∀ v : V, M x v v = ∑ i, d i * inner ℝ (e i) v ^ 2) :
    trace3 M x = d 0 + d 1 + d 2 := by
  have hunit (i : Fin 3) :
      (∑ a : Fin 3, inner ℝ (e i) (EuclideanSpace.single a 1) ^ 2) = 1 := by
    calc
      _ = ‖e i‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        apply Finset.sum_congr rfl
        intro a _
        change (∑ b : Fin 3, inner ℝ (e i b)
          ((Pi.single a (1 : ℝ) : Fin 3 → ℝ) b)) ^ 2 = _
        rw [Finset.sum_eq_single a]
        · simp [Real.inner_apply]
        · intro b _ hba
          simp [Pi.single_apply, hba]
        · simp
      _ = 1 := by rw [e.orthonormal.1 i, one_pow]
  unfold trace3
  simp only [h]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hunit, mul_one]
  simp [Fin.sum_univ_succ, add_assoc]

end Variation

end Landau
