-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.TowerBound

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem normalized_scale {a A q d m u H D : ℝ}
    (hd : 4 ≤ d) (hm : d ≤ m) (hu : 0 < u) (hq : 0 < q)
    (ha : 0 ≤ a) (hA : q*a ≤ 4*A)
    (hh : H/d ≤ 7*a/u + 2*u*(4/(d*(d-2))/q * D)) :
    q * H / m ≤ 8 /(m*(d-2)) * u * D + 28/u*A := by
  have hd' : 0 < d := by linarith
  have hd2 : 0 < d-2 := by linarith
  have hm' : 0 < m := by linarith
  have hr : d/m ≤ 1 := (div_le_one hm').mpr hm
  have hb : d/m * (q*a) ≤ 4*A :=
    (mul_le_of_le_one_left (by positivity) hr).trans hA
  calc
    _ = d/m*q*(H/d) := by field_simp
    _ ≤ d/m*q*(7*a/u + 2*u*(4/(d*(d-2))/q * D)) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = 8/(m*(d-2))*u*D + (7/u) * (d/m * (q*a)) := by field_simp; ring
    _ ≤ 8/(m*(d-2))*u*D + (7/u) * (4*A) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hb (by positivity))
    _ = _ := by ring

theorem entropy_rows {r : ℝ} {D₂ D₃ E : ℝ≥0∞} (hr : 4 ≤ r)
    (h₂ : D₂ ≤ ENNReal.ofReal (2*(r+2)) * E)
    (h₃ : D₃ ≤ ENNReal.ofReal (r+2) * E) :
    ENNReal.ofReal (2/(r-1-1)/(r+2))*D₂ +
      ENNReal.ofReal (2/(r-2-1)/(r+2))*D₃ ≤ ENNReal.ofReal (24/(r+2)) * E := by
  have hr1 : 0 < r-1-1 := by linarith
  have hr2 : 0 < r-2-1 := by linarith
  have hr0 : 0 < r+2 := by linarith
  have h2 := row_simple (a := 2/(r-1-1)/(r+2)) (k := 12/(r+2)) (by positivity)
    (by field_simp; linarith) h₂
  have h3 := row_simple (a := 2/(r-2-1)/(r+2)) (k := 12/(r+2)) (by positivity)
    (by field_simp; linarith) h₃
  refine (add_le_add h2 h3).trans ?_
  rw [← add_mul,← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply le_of_eq
  congr 2
  ring

end Landau
