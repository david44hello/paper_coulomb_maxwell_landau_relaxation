-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.PeelSlowCap
public import Landau.MarkFlux
public import Landau.GaussPair

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Peel

variable {n : ℕ} {B K L γ : ℝ} {f : Gas n → ℝ} {v : Gas n} {A : Finset (Idx n)}

variable {k : ℕ} {r : Frame A k}
variable {ν : Measure (Data A)}
variable {u : Field n} {ψ : ℝ → ℝ}

private lemma single_norm_sq (v : V) :
    ‖v‖ ^ 2 = (v 0)^2 + (v 1)^2 + (v 2)^2 := by
  rw [← real_inner_self_eq_norm_sq]
  change (∑ a : Fin 3, inner ℝ (v a) (v a)) = _
  simp only [Fin.sum_univ_three, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

private lemma single_cross_sq (v w : V) :
    ‖cross v w‖ ^ 2 ≤ ‖v‖ ^ 2 * ‖w‖ ^ 2 := by
  calc
    ‖cross v w‖ ^ 2 ≤
        ‖cross v w‖ ^ 2 + (v 0 * w 0 + v 1 * w 1 + v 2 * w 2)^2 :=
      le_add_of_nonneg_right (sq_nonneg _)
    _ = ‖v‖ ^ 2 * ‖w‖ ^ 2 := by
      rw [single_norm_sq (cross v w), single_norm_sq v, single_norm_sq w]
      change (v 1 * w 2 - v 2 * w 1)^2 +
        (v 2 * w 0 - v 0 * w 2)^2 +
        (v 0 * w 1 - v 1 * w 0)^2 +
        (v 0 * w 0 + v 1 * w 1 + v 2 * w 2)^2 = _
      ring

private lemma single_rotation (hc : MarkCut L ψ) (i j : Idx n) (x : Gas n) :
    rotation (fun v => ψ (‖v i‖^2)) i j x =
      (2 * deriv ψ (‖x i‖^2)) • cross (x i) (x j) := by
  ext a
  exact (rotation_speed i j a x (fun v => ψ (‖v i‖^2))).symm.trans
    (slow_derivative_single hc i j a x)

theorem slow_single (hc : MarkCut L ψ) (hl : 48 ≤ L) (i j : Idx n) (x : Gas n) :
    ‖rotation (fun v => ψ (‖v i‖^2)) i j x‖^2 ≤
      (if L < ‖x i‖ ^ 2 then ‖x i‖ ^ 2 else 0) * ‖x j‖ ^ 2 := by
  rw [single_rotation hc i j x, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  calc
    _ ≤ (2 * deriv ψ (‖x i‖^2))^2 * (‖x i‖^2 * ‖x j‖^2) :=
      mul_le_mul_of_nonneg_left (single_cross_sq (x i) (x j)) (sq_nonneg _)
    _ = ((2 * deriv ψ (‖x i‖^2))^2 * ‖x i‖^2) * ‖x j‖^2 :=
      (mul_assoc _ _ _).symm
    _ ≤ (if L < ‖x i‖ ^ 2 then ‖x i‖ ^ 2 else 0) * ‖x j‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (mark_slope_sq hc hl (‖x i‖^2)) (sq_nonneg _)

end Peel

end Landau
