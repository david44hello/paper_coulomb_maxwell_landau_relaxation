-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.RowGram
public import Landau.GramReflection
public import Landau.GramTriple
public import Landau.Mixing

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem transitive_labels (n : ℕ) : TransitiveLabels n := by
  intro x hx y hy h
  obtain ⟨U,hs,he⟩ := gram_three (rowMatrix x) (rowMatrix y)
    (row_centered hx) (row_centered hy) (row_gram_same h) match_row
  let A : ParticleOp n := U.toLinearIsometry.toContinuousLinearMap
  refine ⟨A,⟨U.norm_map,hs⟩,?_⟩
  funext i
  ext k
  exact congrArg (fun z : Row n => z i) (he k)

end Landau
