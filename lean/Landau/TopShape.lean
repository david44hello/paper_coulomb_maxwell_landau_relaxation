-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.TopVariation

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem top_lap_scalar {m u L B C ε c d : ℝ}
    (hm : 0 < m) (hu : u ∈ Icc (0:ℝ) (1/10)) (hL : L = 3*m*(1-u)) :
    -(c/(u+ε))/(2*(1-u)) *
      (2*((m-1) + (L+B)/(L-B) + (L+C)/(L-C)) -
       (2*L + (3*(m-1)-1)*(2*L))/(3*m)) +
      (2*d*(u/(u+ε)) + (2*u/(1-u)-2*u/(u+ε)) * (c/(u+ε))) =
    (3*(m-1) - ((m-1) + (L/m+B/m)/(L/m-B/m) + (L/m+C/m)/(L/m-C/m))/(1-u) +
       2*u/(1-u) - 2*u/(u+ε)) * (c/(u+ε)) + 2*d*(u/(u+ε)) := by
  have hpos : 0 < 1 - u := by
    linarith [hu.2]
  have hratio (t : ℝ) :
      (L/m+t/m)/(L/m-t/m) = (L+t)/(L-t) := by
    rw [← add_div, ← sub_div, div_div_div_cancel_right₀ hm.ne']
  have hcorr :
      (2*L + (3*(m-1)-1)*(2*L))/(3*m) = 6*(m-1)*(1-u) := by
    rw [hL]
    field_simp [hm.ne'] <;> ring
  have hfinish (s a b p : ℝ) :
      -a/(2*(1-u)) * (2*s - 6*(m-1)*(1-u)) +
        (b + (2*u/(1-u)-p)*a) =
      (3*(m-1) - s/(1-u) + 2*u/(1-u) - p)*a + b := by
    field_simp [hpos.ne'] <;> ring
  rw [hratio B, hratio C, hcorr]
  exact hfinish _ _ _ _

end Landau
