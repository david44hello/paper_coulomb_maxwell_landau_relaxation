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

theorem glue {f g u v : ℝ → ℝ}
    (hf : ∀ x ∈ Ici (0:ℝ), HasDerivWithinAt f (u x) (Ici 0) x)
    (hg : ∀ x, HasDerivAt g (v x) x) (h₀ : f 0 = g 0) (h₁ : u 0 = v 0) :
    ∀ x, HasDerivAt (fun t => if 0 ≤ t then f t else g t)
      (if 0 ≤ x then u x else v x) x := by
  intro x
  rcases lt_trichotomy 0 x with h | h | h
  · rw [ite_eq_left h.le]
    refine ((hf x h.le).hasDerivAt (Ici_mem_nhds h)).congr_of_eventuallyEq ?_
    filter_upwards [le_mem_nhds h] with y hy
    exact ite_eq_left hy
  · subst x
    let F := fun t : ℝ => if 0 ≤ t then f t else g t
    have hi : HasDerivWithinAt F (u 0) (Ici 0) 0 := by
      refine (hf 0 le_rfl).congr (fun y hy => ?_) ?_
      · exact ite_eq_left (show 0 ≤ y from hy)
      · exact ite_eq_left le_rfl
    have hj : HasDerivWithinAt F (u 0) (Iic 0) 0 := by
      rw [h₁]
      refine (hg 0).hasDerivWithinAt.congr (fun y hy => ?_) ?_
      · rcases (show y ≤ 0 from hy).eq_or_lt with hy | hy
        · subst y; simp [F,h₀]
        · exact ite_eq_right (not_le.mpr hy)
      · simp [F,h₀]
    have hu := hj.union hi
    rw [Iic_union_Ici,hasDerivWithinAt_univ] at hu
    rw [ite_eq_left (le_refl (0:ℝ))]
    exact hu
  · rw [ite_eq_right (not_le.mpr h)]
    refine (hg x).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds h] with y hy
    exact ite_eq_right (not_le.mpr hy)

end HalfProfile

end Landau
