-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.MarkLabels
public import Landau.Regularization

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
variable {n : ℕ}

/-- Entropy retained after the admissibility test, prior to normalization. -/
def markH (ψ : ℝ → ℝ) (F : Field n) : ℝ :=
  ∑ J, H (πN n) (sector F (fun s => ψ s ^ 2) J)

def markT (L : ℝ) (F : Field n) : ℝ :=
  ∫ x, markTail L x * F x ∂πN n

def pairCharge (γ : ℝ) (g : Flux n) (x : Gas n) (i j : Idx n) : ℝ :=
  (‖x i - x j‖^2 + 1)^(γ/2) * ‖g i j x‖^2

def fullCharge (γ : ℝ) (g : Flux n) (x : Gas n) :=
  ∑ i, ∑ j, pairCharge γ g x i j

def markD (γ : ℝ) (g : Flux n) :=
  (∫ x, fullCharge γ g x ∂πN n) / Count n

def squareData (u : Field n) := fun x => u x ^ 2

/-- Smooth squares need not be permutation invariant. This permits graph approximation
without changing the rate at the collision diagonal. -/
def SmoothMaster (γ C : ℝ) : Prop :=
  ∀ n : ℕ, 10 ≤ n → ∀ L : ℝ, 48 ≤ L → ∀ ψ, MarkCut L ψ →
  ∀ u : Field n, ContDiff ℝ ∞ u → (∀ x, 0 < u x) → Density (πN n) (squareData u) →
    markH ψ (squareData u) ≤
      C * L^(|γ|/2) * markD γ (rotation u) + C * markT (L/7) (squareData u)

end Landau
