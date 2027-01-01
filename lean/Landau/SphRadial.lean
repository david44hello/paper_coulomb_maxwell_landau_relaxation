-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SphereData

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace SphereCalculus
variable {n : ℕ} {x u v : Gas n} {q g : Field n} {b : ℝ → ℝ}
variable {ι : Type} [Fintype ι] {w : ι → Gas n}

theorem radial_sum (hw : Law w) (hx : x ∈ shell n) :
    ∑ i, dot (w i) x • w i = x ∧ ∑ i, dot (w i) x * dot (w i) x = 3 * Count n := by
  have hc : center x = x := by
    funext i
    simp only [center, hx.2, smul_zero, sub_zero]
  have hs : (∑ i, dot (w i) x • w i) = x := (hw.2.1 x).trans hc
  refine ⟨hs, ?_⟩
  have hcomm (y : Gas n) : dual x y = dot y x := by
    change dot x y = dot y x
    unfold dot
    apply Finset.sum_congr rfl
    intro i _
    exact real_inner_comm _ _
  have he : dual x x = energy x := by
    change dot x x = energy x
    simp only [dot, energy, real_inner_self_eq_norm_sq]
  have h := congrArg (dual x) hs
  rw [map_sum, he] at h
  simp only [map_smul, smul_eq_mul] at h
  simp only [hcomm] at h
  exact h.trans hx.1

end SphereCalculus

end Landau
