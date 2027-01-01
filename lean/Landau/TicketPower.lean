-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.PeelRewards
public import Landau.Diameter
public import Landau.MarkPower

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

theorem block_rpow (r : Frame A 5) (a : Data A) {y : Gas 5} (hy : y ∈ shell 5)
    (he : 6 ≤ 21 * variance 5 a) (hg : γ ≤ 0) (hγ : -4 ≤ γ)
    (i j : Idx 5) :
    (2*(21*variance 5 a))^(-(|γ|/2)) ≤
      4 * (‖fill r a y (r.inc i) - fill r a y (r.inc j)‖^2+1)^(γ/2) := by
  have hv : 0 ≤ variance 5 a := by linarith
  have hd := diameter_sq hy.1 i j
  norm_num [Count] at hd
  have hdiff :
      fill r a y (r.inc i) - fill r a y (r.inc j) =
        √(variance 5 a) • (y i - y j) := by
    rw [r.fill_at, r.fill_at, smul_sub]
    abel
  refine fast_power hγ hg he (sq_nonneg _) ?_
  rw [hdiff, norm_smul, mul_pow, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hv]
  linarith only [mul_le_mul_of_nonneg_left hd hv]

end Peel

end Landau
