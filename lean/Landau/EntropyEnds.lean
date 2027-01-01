-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.MarkovInputs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem entropy_ends {n : ℕ} {f g : Field n} (hf : Density (πN n) f)
    (hg : Density (πN n) g) (hi : FiniteH (πN n) f) (hj : FiniteH (πN n) g)
    {z : ℝ≥0∞} (h : z ≤ ENNReal.ofReal (Landau.h (πN n) f - Landau.h (πN n) g))
    (hle : Landau.h (πN n) g ≤ Landau.h (πN n) f) :
    entropy g + z ≤ entropy f := by
  letI : IsProbabilityMeasure (πN n) := gas_probability n
  have hg0 : 0 ≤ Landau.h (πN n) g :=
    div_nonneg (H_nonneg hg) (count_pos n).le
  simp only [entropy, if_pos hi, if_pos hj]
  calc
    _ ≤ ENNReal.ofReal (Landau.h (πN n) g) +
        ENNReal.ofReal (Landau.h (πN n) f - Landau.h (πN n) g) :=
      add_le_add le_rfl h
    _ = ENNReal.ofReal (Landau.h (πN n) f) := by
      rw [← ENNReal.ofReal_add hg0 (sub_nonneg.mpr hle), add_comm, sub_add_cancel]

end Landau
