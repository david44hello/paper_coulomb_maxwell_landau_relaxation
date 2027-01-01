-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.MarkovInputs
public import Landau.ConstantResolvent
public import Landau.FlowUniquenessL1
public import Landau.FormSymmetry

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem markov_unique (theory : MarkovTheory) {n : ℕ} (tk : TrotterKato n) :
    FormUniqueness n := by
  intro Q S U hs hu t ht F hf
  exact uniqueness_l1 hs hu t ht
    (unique_l2 tk hs hu (theory.resolvent hs) t ht) hf

end Landau
