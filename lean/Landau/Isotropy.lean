-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Turn

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

namespace Isotropic

abbrev Op (n : ℕ) := Flat n →L[ℝ] Flat n

variable {n : ℕ}

def Orth (U : Op n) : Prop :=
  (∀ z, ‖U z‖ = ‖z‖) ∧ (∀ z, (∑ i, U z i) = ∑ i, z i)

def move (U : Op n) (x : Gas n) : Gas n := WithLp.ofLp (U (WithLp.toLp 2 x))

structure Average (n : ℕ) where
  μ : Measure (Op n)
  prob : IsProbabilityMeasure μ
  support : ∀ᵐ U ∂μ, Orth U
  right : ∀ A : Op n, Orth A →
    MeasurePreserving (fun U => U.comp A) μ μ

theorem move_measurable (n : ℕ) : Measurable (fun p : Op n × Gas n => move p.1 p.2) := by
  unfold move
  exact Continuous.measurable (by fun_prop)

end Isotropic

end Landau
