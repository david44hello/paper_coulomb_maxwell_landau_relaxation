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

theorem compact_uniform (hc : Continuous a) (hs : HasCompactSupport a) : UniformContinuous a := by
  have hcompact : IsCompact (tsupport a) := hs
  obtain ⟨R, hR⟩ := hcompact.isBounded.subset_closedBall (0 : V)
  have hsupp : Function.support a ⊆ tsupport a := subset_closure
  have hbound (x : V) (hx : a x ≠ 0) : dist x (0 : V) ≤ R := by
    exact Metric.mem_closedBall.mp (hR (hsupp (show x ∈ Function.support a from hx)))
  have hu : UniformContinuousOn a (Metric.closedBall (0 : V) (R + 1)) :=
    (isCompact_closedBall (0 : V) (R + 1)).uniformContinuousOn_of_continuous
      hc.continuousOn
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  refine ⟨min δ 1, lt_min hδ zero_lt_one, ?_⟩
  intro x y hxy
  obtain ⟨hdist, hone⟩ := lt_min_iff.mp hxy
  by_cases heq : a x = a y
  · rw [heq, dist_self]
    exact hε
  have hnear : dist x (0 : V) ≤ R ∨ dist y (0 : V) ≤ R := by
    by_cases hx : a x = 0
    · exact Or.inr (hbound y (fun hy => heq (hx.trans hy.symm)))
    · exact Or.inl (hbound x hx)
  have hmem :
      x ∈ Metric.closedBall (0 : V) (R + 1) ∧
      y ∈ Metric.closedBall (0 : V) (R + 1) := by
    rw [Metric.mem_closedBall, Metric.mem_closedBall]
    have h₁ := dist_triangle x y (0 : V)
    have h₂ := dist_triangle y x (0 : V)
    rw [dist_comm y x] at h₂
    rcases hnear with hx | hy <;> constructor <;> linarith
  obtain ⟨hx, hy⟩ := hmem
  apply hclose <;> assumption

end Duality

end Landau
