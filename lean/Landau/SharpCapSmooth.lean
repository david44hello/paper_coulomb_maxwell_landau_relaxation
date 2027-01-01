-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SharpCutData

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Sharp

variable {n : ℕ} {γ L N R T : ℝ} {F u : Field n} {ψ : ℝ → ℝ}
open Cluster

theorem cap_smooth (hc : MarkCut 1 ψ) (n : ℕ) :
    ContDiff ℝ ∞ (cap ψ n) ∧ ∀ x ∉ hit n, cap ψ n x = 0 := by
  obtain ⟨_, hb, _, _, hout, _⟩ := cut_bounds hc (Count n)
  constructor
  · let ev : Gas n →L[ℝ] V := ContinuousLinearMap.proj (0 : Idx n)
    exact hb.comp ev.contDiff
  · intro x hx
    have hzero : x 0 ∉ band (Count n) := fun h => hx ⟨0, h⟩
    exact (hout (x 0) hzero).1

end Sharp

end Landau
