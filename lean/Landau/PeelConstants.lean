-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.PeelTerms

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

theorem combined_positive {C B : ℝ} (hc : 0 < C) (hb : 0 ≤ B) :
    0 < combinedConstant C B := by
  unfold combinedConstant fastConstant blockConstant
  positivity

theorem recombine_costs {C N H S E P D T T' z : ℝ} (hC : 0 < C) (hB : 0 ≤ B)
    (hN : 0 < N) (hz : 1 ≤ z) (hD : 0 ≤ D) (hT : 0 ≤ T) (hT' : T ≤ T')
    (hH : H ≤ 4*C/N * S + 5*E + P)
    (hS : S ≤ 162*z*(N*D) + 24*N*T)
    (hE : E ≤ T) (hP : P ≤ fastConstant B * (D + T')) :
    H ≤ combinedConstant C B * z * D + combinedConstant C B * T' := by
  have hf : 0 ≤ fastConstant B := by unfold fastConstant blockConstant; positivity
  have hslow : 4*C/N * S ≤ 648*C*z*D + 96*C*T := by
    refine (mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ 4*C/N)).trans_eq ?_
    field_simp
    <;> ring
  have hfast := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hz hD) hf
  unfold combinedConstant
  linarith only [hH,hslow,hE,hP,hfast,hD,hT',mul_nonneg (le_trans zero_le_one hz) hD,
    mul_le_mul_of_nonneg_left hT' hC.le,mul_nonneg hC.le hT]

end Peel

end Landau
