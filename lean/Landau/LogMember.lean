-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.MarkovInputs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem log_member {n : ℕ} {f : Field n} (hf : MemLp f 2 (πN n)) (ha : awayZero f) :
    MemLp (fun x => log (f x)) 2 (πN n) := by
  letI : IsProbabilityMeasure (πN n) := gas_probability n
  obtain ⟨a, ha, hfa⟩ := ha
  have hc : MemLp (fun _ : Gas n => |log a|) 2 (πN n) :=
    memLp_const _
  refine (hc.add hf).mono ?_ ?_
  · exact (Real.measurable_log.comp_aemeasurable
      hf.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  · filter_upwards [hfa] with x hx
    have hp : 0 < f x := ha.trans_le hx
    change ‖log (f x)‖ ≤ ‖|log a| + f x‖
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    refine le_trans ?_ (le_abs_self (|log a| + f x))
    apply abs_le.mpr
    constructor
    · linarith [neg_abs_le (log a), Real.log_le_log ha hx]
    · linarith [abs_nonneg (log a), Real.log_le_sub_one_of_pos hp]

end Landau
