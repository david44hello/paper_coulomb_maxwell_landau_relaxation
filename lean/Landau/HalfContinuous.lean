-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Signature

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace HalfProfile

theorem joined_cont {v : ℝ → ℝ} (hv : ContinuousOn v (Ici 0)) :
    Continuous (fun t => if 0 ≤ t then v t else v 0) := by
  let f : ℝ → ℝ := fun t => if 0 ≤ t then v t else v 0
  have hp : ContinuousOn f (Ici 0) := by
    apply hv.congr
    intro t ht
    exact if_pos (show 0 ≤ t from ht)
  have hn : ContinuousOn f (Iic 0) := by
    apply (continuousOn_const :
      ContinuousOn (fun _ : ℝ => v 0) (Iic 0)).congr
    intro t ht
    change (if 0 ≤ t then v t else v 0) = v 0
    by_cases h : 0 ≤ t
    · rw [if_pos h, le_antisymm (show t ≤ 0 from ht) h]
    · exact if_neg h
  have hu : ContinuousOn f (Ici 0 ∪ Iic 0) := by
    apply ContinuousOn.union_of_isClosed <;>
      first | exact hp | exact hn | exact isClosed_Ici | exact isClosed_Iic
  have hcover : Ici (0 : ℝ) ∪ Iic 0 = univ := by
    ext t
    simp only [mem_union, mem_Ici, mem_Iic, mem_univ, iff_true]
    exact le_total 0 t
  rw [hcover] at hu
  exact continuousOn_univ.mp hu

end HalfProfile

end Landau
