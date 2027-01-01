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

theorem simplify_terms {p q t : ℝ} (hp : q < p) (hq : t < p) (u v : ℝ) :
    2 * u * u * ((p - t) / ((p-q)*(p-t) - (0:ℝ)^2)) +
      2 * v * v * ((p - q) / ((p-q)*(p-t) - (0:ℝ)^2)) +
      2 * u * v * ((2 * 0) / ((p-q)*(p-t) - (0:ℝ)^2)) =
      2 * (u^2 / (p-q) + v^2 / (p-t)) := by
  have hpq : p - q ≠ 0 := (sub_pos.mpr hp).ne'
  have hpt : p - t ≠ 0 := (sub_pos.mpr hq).ne'
  simp only [pow_two, mul_zero, sub_zero, zero_div, add_zero]
  field_simp [hpq, hpt] <;> ring

end Variation

end Landau
