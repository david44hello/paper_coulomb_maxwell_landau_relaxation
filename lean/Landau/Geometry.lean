-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Shell

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped RealInnerProductSpace
variable {n : ℕ}

def Tangent (x w : Gas n) : Prop :=
  (∑ i, w i) = 0 ∧ ∑ i, inner ℝ (x i) (w i) = 0

/-- Empirical covariance in the standard frame. -/
def covariance (x : Gas n) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b => (∑ i, x i a * x i b) / Count n

def collinearity (x : Gas n) : ℝ :=
  1 - (⨆ e : {v : V // ‖v‖ = 1}, (∑ i, inner ℝ (x i) e.val ^ 2) / Count n) / 3

/-- The quadratic form of 3I minus the empirical covariance. -/
def reducedAt (x w : Gas n) : ℝ :=
  ∑ j, (3 * ‖w j‖ ^ 2 - (∑ i, inner ℝ (x i) (w j) ^ 2) / Count n)

def tensorSq (x w : Gas n) : ℝ :=
  ∑ a : Fin 3, ∑ b : Fin 3, (∑ i, x i a * w i b) ^ 2

/-- One half of the ordered sum is the sum over unordered pairs. -/
def pairSq (x w : Gas n) : ℝ :=
  (∑ i, ∑ j, ‖cross (x i - x j) (w i - w j)‖ ^ 2) / 2

def reduced (f : Field n) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (reducedAt x (sphereGrad f x)) ∂πN n

def smoothEnergy (f : Field n) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / (Count n - 1)) *
    ∫⁻ x, ENNReal.ofReal (pairSq x (grad f x)) ∂πN n

def smoothD (f : Field n) : ℝ≥0∞ :=
  ENNReal.ofReal (4 / Count n) * smoothEnergy f

end Landau
