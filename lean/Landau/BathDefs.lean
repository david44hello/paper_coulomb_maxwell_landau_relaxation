-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Shell

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Bath

variable {γ β R L s p : ℝ} {f : V → ℝ}

/-- Centered Gaussian at standard deviation s. -/
def gas (s : ℝ) (v : V) := (s^3)⁻¹ * maxwellian (s⁻¹ • v)
def fraction (R : ℝ) := 3 / (4*R^2-1)
def cool (R : ℝ) (v : V) := (1-fraction R) * gas (1/2) v
def warm (R : ℝ) (v : V) := fraction R * gas R v
def sample (R : ℝ) (v : V) := cool R v + warm R v
def coefficient (R : ℝ) (v : V) :=
  (-2 * cool R v - (2*R^2)⁻¹ * warm R v) / sample R v
def slope (R : ℝ) (v : V) := (coefficient R v * √(sample R v)) • v
def weight (γ : ℝ) (v w : V) := ‖v-w‖^(γ+2) * ‖w‖^2
def kernel (γ R : ℝ) (v w : V) := gas R v * gas (1/2) w * weight γ v w
def thermal (s p : ℝ) := p * (log p - 3*log s + (3/2)*(s^2-1))

end Bath

end Landau
