-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.PeelTerms

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

namespace Peel

variable {n : ℕ} {B K L γ : ℝ} {f : Gas n → ℝ} {v : Gas n} {A : Finset (Idx n)}

variable {k : ℕ} {r : Frame A k}
variable {ν : Measure (Data A)}

def fixedCoin (ψ : ℝ → ℝ) (S : Finset (Idx n)) (i : Idx n) (x : Gas n) (j : Idx n) :=
  if j = i then (0:ℝ) else if j ∈ S then 1 else ψ (‖x j‖^2) ^ 2

def ticket (ψ : ℝ → ℝ) (S : Finset (Idx n)) (i : Idx n) (x : Gas n)
    (A : Finset (Idx n)) :=
  ∏ j, if j ∈ A then 1 - fixedCoin ψ S i x j else fixedCoin ψ S i x j

def special (L : ℝ) (S : Finset (Idx n)) (i : Idx n) :=
  {x : Gas n | L < ‖x i‖^2 ∧ ∀ j ∈ S, j ≠ i → ‖x j‖^2 ≤ L/4}

def voucher (ψ : ℝ → ℝ) (p : Family n) (S : Finset (Idx n)) (i : Idx n) (x : Gas n) :=
  ∑ A, ticket ψ S i x A * score (p A) i x

def reward (L : ℝ) (ψ : ℝ → ℝ) (p : Family n) (S : Finset (Idx n)) (i : Idx n) :=
  (special L S i).indicator (voucher ψ p S i)

def bill (L : ℝ) (ψ : ℝ → ℝ) (p : Family n) (u : Field n)
    (S : Finset (Idx n)) (i : Idx n) (x : Gas n) :=
  u x ^ 2 * reward L ψ p S i x

def hotTail (L : ℝ) (S : Finset (Idx n)) (x : Gas n) :=
  ∑ i ∈ S, if L/7 < ‖x i‖ ^ 2 then ‖x i‖^2 else 0

def hotCharge (γ : ℝ) (u : Field n) (S : Finset (Idx n)) (x : Gas n) :=
  ∑ i ∈ S, ∑ j ∈ S, pairCharge γ (rotation u) x i j

def hotDebt (γ L : ℝ) (u : Field n) (S : Finset (Idx n)) (x : Gas n) :=
  hotCharge γ u S x + hotTail L S x * u x ^ 2

def sevens (n : ℕ) := (Finset.univ : Finset (Idx n)).powersetCard 7

/-- A uniform integration bound from the density of a three-dimensional
projection of the round sphere of dimension seventeen. -/
def SevenProjection (B : ℝ) : Prop :=
  ∀ (v : V) (T : ℝ), 6 ≤ 21*T → ∀ i : Idx 5, ∀ f : V → ℝ, Measurable f →
    (∀ x, 0 ≤ f x) → Integrable f volume →
    (∫ y : Gas 5, f (v + √T • y i) ∂πN 5) ≤ B * ∫ w : V, f w

end Peel

end Landau
