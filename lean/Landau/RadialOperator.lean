-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.RadialDirection
public import Landau.RadialCross
public import Landau.RadialProduct
public import Landau.CollisionFields
public import Landau.Realization

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

variable {n : ℕ} {γ ε : ℝ} {φ : ℝ → ℝ}

theorem pair_second (hc : ContDiff ℝ 2 φ)
    (i j : Idx n) (x : Gas n) :
    softCoeff γ ε i j x * (∑ k, along (pairDirection i j k)
      (along (pairDirection i j k) (radial φ)) x) =
      pairQ γ ε φ (x i) (x j) / Count n := by
  have hf (k : Fin 3) :
      along (pairDirection i j k) (radial φ) =
        fun y => 2/Count n * ((deriv φ (‖y i‖^2) - deriv φ (‖y j‖^2)) *
          cross (y i) (y j) k) := funext (radial_first hc i j k)
  have hterm (k : Fin 3) :
      along (pairDirection i j k) (along (pairDirection i j k) (radial φ)) x =
        2/Count n * (2*(deriv (deriv φ) (‖x i‖^2) + deriv (deriv φ) (‖x j‖^2))
          * cross (x i) (x j) k ^ 2 +
          (deriv φ (‖x i‖^2) - deriv φ (‖x j‖^2)) *
            along (pairDirection i j k) (fun y => cross (y i) (y j) k) x) := by
    rw [hf]
    have h := radial_product hc i j k x (2 / Count n)
    dsimp only at h
    rw [h,radial_difference hc]
    ring
  simp only [hterm,← Finset.mul_sum,Finset.sum_add_distrib]
  rw [radial_cross i j x,← EuclideanSpace.real_norm_sq_eq]
  unfold softCoeff pairQ
  ring

theorem square_radial (hc : ContDiff ℝ 2 φ) :
    squareOperator (pairDirection (n := n)) (softCoeff γ ε)
      (Count n/4) (pairFactor n) (radial φ) = drift γ ε φ := by
  funext x
  unfold squareOperator drift pairFactor
  simp only [pair_second hc,← Finset.sum_div]
  have hm := count_pos n
  have hc' : 0 < Count n-1 := sub_pos.mpr
    (by unfold Count; exact_mod_cast (show 1 < n+2 by omega))
  field_simp
  <;> ring

end Landau
