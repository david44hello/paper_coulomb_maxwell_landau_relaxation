-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.DualityDefs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Duality

variable {f a b : V → ℝ} {K L ε r : ℝ} {μ ν : Measure V}

private lemma trim_sub_le (K x y : ℝ) :
    trim K x - trim K y ≤ |x - y| := by
  have hl : -K ≤ trim K y := le_max_left _ _
  have hm : min K y ≤ trim K y := le_max_right _ _
  have hd : trim K y ≤ |x - y| + trim K y :=
    le_add_of_nonneg_left (abs_nonneg _)
  apply sub_le_iff_le_add.mpr
  refine max_le (hl.trans hd) ?_
  rcases le_total K y with h | h
  · rw [min_eq_left h] at hm
    exact (min_le_left K x).trans (hm.trans hd)
  · rw [min_eq_right h] at hm
    have hxy : x ≤ |x - y| + y :=
      sub_le_iff_le_add.mp (le_abs_self (x - y))
    exact (min_le_right K x).trans (hxy.trans (add_le_add le_rfl hm))

theorem trim_data (hk : 0 < K) (x : ℝ) :
    |trim K x| ≤ K ∧ (|x| ≤ K → trim K x = x) ∧
    ∀ y : ℝ, |trim K x - trim K y| ≤ |x-y| := by
  refine ⟨?_, ?_, ?_⟩
  · unfold trim
    exact abs_le.mpr ⟨le_max_left _ _,
      max_le ((neg_nonpos.mpr hk.le).trans hk.le) (min_le_left _ _)⟩
  · intro hx
    obtain ⟨h₁, h₂⟩ := abs_le.mp hx
    rw [trim, min_eq_right h₂, max_eq_right h₁]
  · intro y
    refine abs_le.mpr ⟨?_, trim_sub_le K x y⟩
    have h := trim_sub_le K y x
    rw [abs_sub_comm y x] at h
    simpa only [neg_sub] using neg_le_neg h

end Duality

end Landau
