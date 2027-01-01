-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.PeelTerms
public import Landau.NormalDensity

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

theorem rawH_zero (hu : Continuous u) (hz : (∫ y, u y ^ 2 ∂πN n) = 0) :
    rawH (squareData u) = 0 := by
  have hc : Continuous (squareData u) := by
    unfold squareData
    exact hu.pow 2
  have hi : Integrable (squareData u) (πN n) :=
    memLp_one_iff_integrable.mp (shell_bounded hc 1)
  have hn : (0 : Field n) ≤ᵐ[πN n] squareData u :=
    Eventually.of_forall fun y => sq_nonneg (u y)
  have hm : (∫ y, squareData u y ∂πN n) = 0 := hz
  have he : squareData u =ᵐ[πN n] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hn hi).mp hm
  have hH : H (πN n) (squareData u) = 0 := by
    unfold H
    calc
      _ = ∫ _y : Gas n, (0 : ℝ) ∂πN n := by
        apply integral_congr_ae
        filter_upwards [he] with y hy
        change squareData u y = 0 at hy
        change squareData u y * log (squareData u y) = 0
        rw [hy, zero_mul]
      _ = 0 := by simp
  unfold rawH
  rw [hH, hm, zero_mul, sub_zero]

theorem sqCost_nonneg (u : Field n) : 0 ≤ sqCost u := by
  unfold sqCost
  apply integral_nonneg
  intro y
  unfold dirichlet
  exact Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => sq_nonneg _

end Peel

end Landau
