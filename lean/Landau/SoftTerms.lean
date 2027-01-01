-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SoftCut
public import Landau.CoeffSmooth

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Soft

variable {n : ℕ} {k α σ Λ ε γ : ℝ} {φ : ℝ → ℝ}

variable {u : Field n}
def paid (γ ε σ Λ b : ℝ) (φ : ℝ → ℝ) (v w : V) :=
  farQ γ ε σ Λ φ v w + b⁻¹ * nearQ γ ε σ Λ φ v w

def tested (γ ε : ℝ) (φ : ℝ → ℝ) (u : Field n) (i j : Idx n) (a : Fin 3) (x : Gas n) :=
  u x ^ 2 * softCoeff γ ε i j x * along (pairDirection i j a) (radial φ) x

def boundary (γ ε σ Λ : ℝ) (φ : ℝ → ℝ) (u : Field n) (i j : Idx n) :=
  (closeSet σ Λ i j).indicator (fun x =>
    ∑ a, Count n * along (pairDirection i j a) (tested γ ε φ u i j a) x)

def fullAngular (γ ε : ℝ) (u : Field n) (x : Gas n) :=
  ∑ i, ∑ j, softCoeff γ ε i j x * ‖rotation u i j x‖^2

def aggregate (b : ℝ) (G : Idx n → Idx n → Field n) (x : Gas n) :=
  b * ∑ i, ∑ j, G i j x

def pairLaw (γ k σ Λ A B b : ℝ) :=
  ∀ (φ : ℝ → ℝ), testPower k φ → ∀ ε ∈ Ioc (0:ℝ) 1,
    ∀ n, 2 ≤ n → ∀ x ∈ shell n,
      totalQ (paid γ ε σ Λ b φ) x ≤ A + B * levelMoment k x

def graphEstimate (γ k A B b : ℝ) :=
  ∀ n : ℕ, 2 ≤ n → ∀ φ, testPower k φ → ∀ ε ∈ Ioc (0:ℝ) 1,
    ∀ u : Field n, ContDiff ℝ ∞ u →
      (∫ x, u x ^ 2 * drift γ ε φ x ∂πN n) ≤
        A * (∫ x, u x ^ 2 ∂πN n) + B * (∫ x, u x ^ 2 * radial φ x ∂πN n) +
        b * (regularCost γ ε (rotation u)).toReal

end Soft

end Landau
