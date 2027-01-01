-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SquareFields

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Soft

variable {n : ℕ}

def weight (v : V) := 1 + ‖v‖ ^ 2

def size (v w : V) := weight v + weight w

def near (σ Λ : ℝ) (v w : V) :=
  ‖v-w‖ ^ 2 < size v w / 16 ∧ ‖v-w‖ ^ 2 < Λ^2 * size v w ^ (-σ)

instance (σ Λ : ℝ) (v w : V) : Decidable (near σ Λ v w) := by
  unfold near
  infer_instance

def ratePower (k α : ℝ) := k - 1 - α/2
def midPower (k α σ : ℝ) := k - 2 + α*σ/2

def testPower (k : ℝ) (φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 φ ∧ (∀ r : ℝ, 0 ≤ r → deriv φ r = k*(1+r)^(k-1) ∧
    deriv (deriv φ) r = k*(k-1)*(1+r)^(k-2)) ∧
    ∀ r : ℝ, 0 ≤ r → φ r = (1+r)^k

def separatedQ (γ ε : ℝ) (φ : ℝ → ℝ) (v w : V) :=
  if ‖v-w‖^2 < size v w / 16 then 0 else pairQ γ ε φ v w

def farQ (γ ε σ Λ : ℝ) (φ : ℝ → ℝ) (v w : V) :=
  if near σ Λ v w then 0 else pairQ γ ε φ v w

def pairTest (φ : ℝ → ℝ) (v w : V) :=
  (2 * (deriv φ (‖v‖ ^ 2) - deriv φ (‖w‖ ^ 2))) • cross v w

def nearQ (γ ε σ Λ : ℝ) (φ : ℝ → ℝ) (v w : V) :=
  if near σ Λ v w then (‖v-w‖^2 + ε)^(γ/2) * ‖pairTest φ v w‖^2 else 0

def totalQ (Q : V → V → ℝ) (x : Gas n) :=
  (∑ i, ∑ j, Q (x i) (x j)) / (2 * Count n * (Count n - 1))

def levelMoment (k : ℝ) (x : Gas n) :=
  (∑ i, weight (x i) ^ k) / Count n

def closeSet (σ Λ : ℝ) (i j : Idx n) : Set (Gas n) :=
  {x | near σ Λ (x i) (x j)}

def driftBound (γ k A B b : ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ φ, testPower k φ → ∀ ε ∈ Ioc (0:ℝ) 1,
    ∀ F : Field n, Density (πN n) F → ∀ d : ℝ, atCost γ F d →
      (∫ x, F x * drift γ ε φ x ∂πN n) ≤ A + B * (∫ x, F x * radial φ x ∂πN n) + b*d

end Soft

end Landau
