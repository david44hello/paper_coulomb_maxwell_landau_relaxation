-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BathDefs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Bath

variable {γ β R L s p : ℝ} {f : V → ℝ}

private lemma thermal_ge_mul_log (hp : 0 ≤ p) (hR : 2 ≤ R) :
    p * log p ≤ thermal R p := by
  have hlog := Real.log_le_sub_one_of_pos (show 0 < R by linarith)
  unfold thermal
  apply mul_le_mul_of_nonneg_left _ hp
  linarith only [hlog, sq_nonneg (R - 1)]

private lemma thermal_continuous (s : ℝ) : Continuous (thermal s) := by
  have heq : thermal s = fun p : ℝ =>
      p * log p + p * (-3 * log s + (3/2) * (s^2 - 1)) := by
    funext p
    unfold thermal
    ring
  rw [heq]
  apply Continuous.add
  · exact Real.continuous_mul_log
  · fun_prop

private lemma thermal_cold_zero :
    (1 : ℝ)/4 < thermal (1/2) (1-0) + 0 * log 0 := by
  have hlog := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1/2 by norm_num)
  rw [sub_zero, zero_mul, add_zero, thermal, Real.log_one, one_mul]
  linarith

theorem thermal_lower :
    ∀ᶠ p : ℝ in 𝓝[>] (0:ℝ), ∀ R : ℝ, 2 ≤ R →
      1/4 ≤ thermal (1/2) (1-p) + thermal R p := by
  have hsub : Continuous (fun p : ℝ => 1 - p) := by fun_prop
  have hc : Continuous (fun p : ℝ =>
      thermal (1/2) (1-p) + p * log p) :=
    ((thermal_continuous (1/2)).comp hsub).add Real.continuous_mul_log
  have ho : IsOpen {p : ℝ | 1/4 < thermal (1/2) (1-p) + p * log p} :=
    isOpen_lt continuous_const hc
  have hev : ∀ᶠ p : ℝ in 𝓝[>] (0 : ℝ),
      1/4 < thermal (1/2) (1-p) + p * log p :=
    mem_nhdsWithin_of_mem_nhds (ho.mem_nhds thermal_cold_zero)
  have hpos : ∀ᶠ p : ℝ in 𝓝[>] (0 : ℝ), 0 < p :=
    self_mem_nhdsWithin
  filter_upwards [hev, hpos] with p hp hp0
  intro R hR
  exact hp.le.trans (add_le_add le_rfl (thermal_ge_mul_log hp0.le hR))

end Bath

end Landau
