-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Signature

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

/-- Change the scale of one row's squared derivative. This argument also
works if the energy is infinite. -/
theorem row_scale {m a b k : ℝ} {D E : ℝ≥0∞}
    (hm : 0 < m) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : a*b ≤ k*m)
    (h : ENNReal.ofReal m * D ≤ ENNReal.ofReal b * E) :
    ENNReal.ofReal a * D ≤ ENNReal.ofReal k * E := by
  calc
    _ = ENNReal.ofReal (a/m) * (ENNReal.ofReal m * D) := by
      rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity),div_mul_cancel₀ _ hm.ne']
    _ ≤ ENNReal.ofReal (a/m) * (ENNReal.ofReal b * E) := mul_le_mul_right h _
    _ ≤ _ := by
      rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
      apply mul_le_mul_left
      apply ENNReal.ofReal_le_ofReal
      rw [div_mul_eq_mul_div,div_le_iff₀ hm]
      exact hc

theorem row_simple {a b k : ℝ} {D E : ℝ≥0∞}
    (ha : 0 ≤ a) (hc : a*b ≤ k) (h : D ≤ ENNReal.ofReal b * E) :
    ENNReal.ofReal a * D ≤ ENNReal.ofReal k * E := by
  refine (mul_le_mul_right h _).trans ?_
  rw [← mul_assoc,← ENNReal.ofReal_mul ha]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hc) _

theorem gap_rows {r u : ℝ} {D₁ D₂ D₃ E : ℝ≥0∞}
    (hr : 4 ≤ r) (hu : 1/100 ≤ u)
    (h₁ : ENNReal.ofReal u * D₁ ≤ ENNReal.ofReal (3*(r+2)) * E)
    (h₂ : D₂ ≤ ENNReal.ofReal (2*(r+2)) * E)
    (h₃ : D₃ ≤ ENNReal.ofReal (r+2) * E) :
    ENNReal.ofReal (1/r)*D₁ + ENNReal.ofReal (1/(r-1))*D₂ +
      ENNReal.ofReal (1/(r-2))*D₃ ≤ ENNReal.ofReal 457 * E := by
  have hp : 0 < r := by linarith
  have hr1 : 0 < r-1 := by linarith
  have hr2 : 0 < r-2 := by linarith
  have hu' : 0 < u := by linarith
  have h1 := row_scale (a := 1/r) (k := 450) hu' (by positivity) (by positivity)
    (by rw [div_mul_eq_mul_div,div_le_iff₀ hp]; nlinarith) h₁
  have h2 := row_simple (a := 1/(r-1)) (k := 4) (by positivity)
    (by rw [div_mul_eq_mul_div,div_le_iff₀ hr1]; linarith) h₂
  have h3 := row_simple (a := 1/(r-2)) (k := 3) (by positivity)
    (by rw [div_mul_eq_mul_div,div_le_iff₀ hr2]; linarith) h₃
  refine (add_le_add (add_le_add h1 h2) h3).trans ?_
  rw [← add_mul,← add_mul]
  norm_num

end Landau
