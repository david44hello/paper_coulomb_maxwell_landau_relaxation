-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SevenInputs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

def toll (S : ℝ) := 10*(log S+1)

theorem toll_nonneg {S : ℝ} (hs : 1 ≤ S) : 0 ≤ toll S := by
  have := Real.log_nonneg hs
  unfold toll
  positivity

theorem displaced_scale {q c S D u H P : ℝ}
    (hq : 0 < q) (hc : 0 ≤ c) (hs : 1 ≤ S) (hD : 0 ≤ D)
    (hu : 0 < u) (hp : 0 ≤ P) (hP : q/u ≤ q+P)
    (h : q*H ≤ 10*log S*q + 10/S * (q/u + u*D)) :
    ENNReal.ofReal (eta q + q*H + c*q) ≤
      displaced (c+toll S) q + ENNReal.ofReal (10/S) * (ENNReal.ofReal u * ENNReal.ofReal D) +
        ENNReal.ofReal (10/S) * ENNReal.ofReal P := by
  have hS : 0 < S := by linarith
  have he := eta_nonnegative hq.le
  have ht := toll_nonneg hs
  unfold displaced
  rw [← ENNReal.ofReal_mul hu.le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h1 : 10/S ≤ 10 := by rw [div_le_iff₀ hS]; linarith
  unfold toll
  linarith only [h,mul_le_mul_of_nonneg_right h1 hq.le,
    mul_le_mul_of_nonneg_left hP (by positivity : 0 ≤ 10/S)]

end Landau
