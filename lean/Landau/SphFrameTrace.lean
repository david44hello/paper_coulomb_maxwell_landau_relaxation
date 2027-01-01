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

private lemma frame_eval (hw : Law w) {z : Gas n} (hz : ZeroMean z)
    (L : Gas n →L[ℝ] ℝ) :
    (∑ i, dot (w i) z • L (w i)) = L z := by
  have h : (∑ i, dot (w i) z • w i) = z := by
    rw [hw.2.1 z]
    funext k
    unfold ZeroMean at hz
    simp only [center, hz, smul_zero, sub_zero]
  simpa only [map_sum, map_smul] using congrArg (fun t : Gas n => L t) h

private lemma frame_dot_comm (u v : Gas n) : dot u v = dot v u := by
  unfold dot
  refine Finset.sum_congr rfl ?_
  intro i _
  apply real_inner_comm

theorem law_trace {κ : Type} [Fintype κ] {y : κ → Gas n}
    (hw : Law w) (hy : Law y) (B : Bil n) : diagSum w B = diagSum y B := by
  unfold diagSum
  calc
    (∑ i, B (w i) (w i)) =
        ∑ i, ∑ j, dot (y j) (w i) • B (w i) (y j) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      exact (frame_eval hy (hw.1 i) (B (w i))).symm
    _ = ∑ j, ∑ i, dot (y j) (w i) • B (w i) (y j) :=
      Finset.sum_comm
    _ = ∑ j, B (y j) (y j) := by
      refine Finset.sum_congr rfl ?_
      intro j _
      refine Eq.trans ?_ (frame_eval hw (hy.1 j) (B.flip (y j)))
      refine Finset.sum_congr rfl ?_
      intro i _
      exact congrArg (fun t : ℝ => t • B (w i) (y j))
        (frame_dot_comm (y j) (w i))

end SphereCalculus

end Landau
