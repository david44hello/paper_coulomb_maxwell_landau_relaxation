-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterPacketDiff
public import Landau.ClusterSlabGrad

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Cluster

variable {n m : ℕ} {R δ a α k ε Z : ℝ} {A : Finset (Idx n)} {u : Field n}

theorem packet_cost_one {f : V → ℝ} (h : Regime R δ a) (hf : Profile R δ a f)
    (A : Finset (Idx n)) (i : Idx n) (x : Gas n) :
    ‖grad (packet A f) x i‖ ^ 2 ≤
      if i ∈ A then residue A f i x * (3*(32/(a*δ))^2) *
        (slab R δ a).indicator (fun _ => (1:ℝ)) (x i) else 0 := by
  classical
  have coord (j : Fin 3) :
      grad (packet A f) x i j =
        if i ∈ A then
          packet (A.erase i) f x * fderiv ℝ f (x i) (axis j)
        else 0 :=
    packet_deriv hf.smooth A i x (axis j)
  rw [EuclideanSpace.real_norm_sq_eq]
  by_cases hi : i ∈ A
  · rw [if_pos hi]
    by_cases hx : x i ∈ slab R δ a
    · rw [Set.indicator_of_mem hx, mul_one]
      have hR : 0 < R := by linarith [h.large]
      have ha : 0 < a := lt_of_lt_of_le (mul_pos hR h.thin) h.scale
      have hb : 0 ≤ 32 / (a * δ) :=
        div_nonneg (by norm_num) (mul_pos ha h.thin).le
      calc
        _ ≤ ∑ _j : Fin 3,
            (packet (A.erase i) f x)^2 * (32/(a*δ))^2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [coord j, if_pos hi, mul_pow]
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          rw [sq_le_sq, abs_of_nonneg hb]
          simpa [axis] using hf.slope (x i) (axis j)
        _ = _ := by
          rw [Fin.sum_univ_three]
          unfold residue
          ring
    · simp [coord, hi, slope_supported hf hx, Set.indicator, hx]
  · simp [coord, hi]

end Cluster

end Landau
