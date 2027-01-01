-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterRefDiff
public import Landau.ClusterBounds
public import Landau.ClusterUpdated

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Cluster

variable {n m : ℕ} {R δ a α k ε Z : ℝ} {A : Finset (Idx n)} {u : Field n}
open Peel
variable {f : V → ℝ} {r : Frame A m} {ν : Measure (Data A)}

theorem possible_distortion (h : Regime R δ a) (hA : Group R A)
    (r : Frame A m) (hf : Profile R δ a f)
    (i : ↥A) (y : Data A) (v : V) (hv : v ∈ slab R δ a)
    (w : V) (hw : w ∈ innerBox R δ a) (hne : without f i y ≠ 0) :
    reference m (Function.update y i v) ≤ exp 100 * reference m (Function.update y i w) := by
  have hw' : w ∈ slab R δ a := by
    by_contra hn
    exact one_ne_zero ((hf.core w hw).symm.trans (hf.outside w hn))
  have hrest := (joint_data hf i).2.2.2.2 y hne
  have hconf : ∀ z : V, z ∈ slab R δ a →
      confined R δ a (Function.update y i z) := by
    intro z hz j
    by_cases hji : j = i
    · subst j
      simpa only [Function.update_self] using hz
    · rw [Function.update_of_ne hji]
      exact hrest j hji
  have hx := hconf v hv
  have hy := hconf w hw'
  have hc := (group_counts h.large hA r).2.2.1
  have hs : (A.card : ℝ) ≤ Count m := by
    linarith only [hc, Frame.count r]
  refine ref_distortion r _ _ (confined_reference h hA r hx).2.1
    (confined_reference h hA r hy).2.1 ?_
  refine used_difference r h hs _ _ i ?_ ?_ ?_ ?_
  · intro j
    exact (slab_size h (hx j)).2
  · intro j
    exact (slab_size h (hy j)).2
  · intro j hji
    simp only [Function.update_of_ne hji]
  · simpa only [Function.update_self] using (slab_pair h hv hw').1

end Cluster

end Landau
