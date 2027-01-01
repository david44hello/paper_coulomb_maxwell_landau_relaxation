-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterProjection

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

theorem data_joint (A : Finset (Idx n)) (f : V → ℝ) (x : Gas n) :
    packet A f x ^ 2 = joint f (readout A x) := by
  unfold packet joint
  rw [sq, ← Finset.prod_mul_distrib]
  symm
  refine Finset.prod_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
  · intro j _
    exact j.property
  · intro j _ l _ h
    exact Subtype.ext h
  · intro j hj
    exact ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩
  · intro j _
    exact sq (f (x j.val))

theorem data_residue (A : Finset (Idx n)) (f : V → ℝ) (i : ↥A) (x : Gas n) :
    residue A f i.val x = without f i (readout A x) := by
  unfold residue packet without
  rw [sq, ← Finset.prod_mul_distrib]
  symm
  refine Finset.prod_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
  · intro j hj
    refine Finset.mem_erase.mpr ⟨?_, j.property⟩
    intro h
    exact (Finset.mem_erase.mp hj).1 (Subtype.ext h)
  · intro j _ l _ h
    exact Subtype.ext h
  · intro j hj
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hj
    refine ⟨⟨j, hmem⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, rfl⟩
    intro h
    exact hne (congrArg Subtype.val h)
  · intro j _
    exact sq (f (x j.val))

theorem update_joint (f : V → ℝ) (i : ↥A) (y : Data A) (v : V) :
    joint f (Function.update y i v) = f v ^ 2 * without f i y ∧
    without f i (Function.update y i v) = without f i y := by
  have h : without f i (Function.update y i v) = without f i y := by
    unfold without
    refine Finset.prod_congr rfl ?_
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  refine ⟨?_, h⟩
  rw [← h, mul_comm]
  unfold joint without
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self]

end Cluster

end Landau
