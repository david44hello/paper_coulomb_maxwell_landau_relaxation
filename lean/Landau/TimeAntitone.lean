-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.MarkovInputs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem time_antitone {n : ℕ} {Q : Field n → ℝ≥0∞} {S : Flow n} (hs : Generated Q S)
    {F : Field n} (hf : Density (πN n) F) (hh : FiniteH (πN n) F) :
    Antitone (fun t : ℝ => h (πN n) (S (max t 0) F)) := by
  intro s t hst
  have hs0 : 0 ≤ max s 0 := le_max_right _ _
  have hdt : 0 ≤ max t 0 - max s 0 :=
    sub_nonneg.mpr (max_le_max hst le_rfl)
  have hd := propagated_density hs hf hs0
  have hfin := (propagated_finite hs hf hh hs0).1
  have hle := (propagated_finite hs hd hfin hdt).2
  have heq := hs.comp (max t 0 - max s 0) (max s 0) hdt hs0 F
    (density_integrable hf)
  rw [sub_add_cancel] at heq
  calc
    h (πN n) (S (max t 0) F) =
        h (πN n) (S (max t 0 - max s 0) (S (max s 0) F)) := by
      unfold h H
      apply congrArg (fun a : ℝ => a / Count n)
      apply integral_congr_ae
      filter_upwards [heq] with x hx
      exact congrArg (fun y : ℝ => y * log y) hx
    _ ≤ h (πN n) (S (max s 0) F) := hle

end Landau
