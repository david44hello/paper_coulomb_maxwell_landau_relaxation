-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BlockDiss

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

/-- Local approximation of the function and its weak gradient in the joint L² norm. -/
def SmoothApprox : Prop :=
  ∀ (n : ℕ) (u : Field n) (G : Gas n → Gas n), WeakGas u G →
    ∀ R ε : ℝ, 0 < R → 0 < ε → ∃ v : Field n, ContDiff ℝ ∞ v ∧
      (∫⁻ x in Metric.ball (0 : Gas n) R,
        ‖((v x, grad v x) - (u x, G x) : ℝ × Gas n)‖ₑ ^ 2 ∂flatVol n) ≤
        ENNReal.ofReal ε

namespace TraceL2

variable {n : ℕ}

abbrev Jet (n : ℕ) := ℝ × Gas n

def traceVector (c t : ℝ) (Y : Fin 3 → Gas n → Gas n)
    (x : Gas n) (p : Jet n) : V :=
  WithLp.toLp 2 (fun k => c * ∑ m, inner ℝ (p.2 m) (t • Y k x m))

def jetAt (v : Field n) (x : Gas n) : Jet n := (v x, grad v x)

end TraceL2

end Landau
