-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SharpDefs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Sharp

variable {n : ℕ} {γ L N R T : ℝ} {F u : Field n} {ψ : ℝ → ℝ}
open Cluster

theorem small_power {β C : ℝ} (hb : β < -γ/2) :
    Tendsto (fun n : ℕ => C * (21 * Count n)^β * (Count n)^(γ/2)) atTop (𝓝 0) := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hcount : Tendsto (fun n : ℕ => Count n) atTop atTop := by
    refine tendsto_atTop_mono ?_ hcast
    intro n
    exact Nat.cast_le.mpr (Nat.le_add_right n 2)
  have hpow : Tendsto (fun x : ℝ => x ^ (β + γ / 2)) atTop (𝓝 0) := by
    rw [← neg_neg (β + γ / 2)]
    apply tendsto_rpow_neg_atTop
    linarith
  have hlim : Tendsto
      (fun n : ℕ => C * (21 : ℝ)^β * (Count n)^(β + γ / 2))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (hpow.comp hcount).const_mul (C * (21 : ℝ)^β)
  refine hlim.congr' (Eventually.of_forall fun n => ?_)
  have hn : 0 < Count n := by
    unfold Count
    positivity
  change C * (21 : ℝ)^β * (Count n)^(β + γ / 2) =
    C * (21 * Count n)^β * (Count n)^(γ/2)
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 21) hn.le, Real.rpow_add hn]
  simp only [mul_assoc]

end Sharp

end Landau
