-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.PeelFrame

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

namespace Peel

variable {n : ℕ} {B K L γ : ℝ} {f : Gas n → ℝ} {v : Gas n} {A : Finset (Idx n)}

variable {k : ℕ} {r : Frame A k}
variable {ν : Measure (Data A)}

def fastWeight (ψ : ℝ → ℝ) (A : Finset (Idx n)) (x : Gas n) : ℝ :=
  ∏ i ∈ A, (1 - ψ (‖x i‖^2)^2)

def slowField (u : Field n) (ψ : ℝ → ℝ) (A : Finset (Idx n)) :=
  fun x => u x * slowMask ψ A x

def slowCharge (u : Field n) (ψ : ℝ → ℝ) (A : Finset (Idx n)) (x : Gas n) :=
  fastWeight ψ A x * ∑ i ∈ Aᶜ, ∑ j ∈ Aᶜ, ‖rotation (slowField u ψ A) i j x‖^2

def slowD (u : Field n) (ψ : ℝ → ℝ) (A : Finset (Idx n)) :=
  ∫ x, slowCharge u ψ A x ∂πN n

def bulk (u : Field n) (ψ : ℝ → ℝ) (A : Finset (Idx n)) :=
  sector (squareData u) (fun s => ψ s ^ 2) A

def scoreCost (u : Field n) (ψ : ℝ → ℝ) (A : Finset (Idx n)) (p : Idx n → Field n) :=
  ∫ x, bulk u ψ A x * total A p x ∂πN n

def obsCost (u : Field n) (ψ : ℝ → ℝ) (A : Finset (Idx n)) :=
  ∫ x, markEnergy A x * bulk u ψ A x ∂πN n

def rawH (F : Field n) :=
  H (πN n) F - (∫ y, F y ∂πN n) * log (∫ y, F y ∂πN n)

def dirichlet (u : Field n) (x : Gas n) :=
  ∑ i, ∑ j, ‖rotation u i j x‖^2

def sqCost (u : Field n) :=
  ∫ y, dirichlet u y ∂πN n

def partialWeight (ψ : ℝ → ℝ) (A : Finset (Idx n)) (i : Idx n) (x : Gas n) : ℝ :=
  fastWeight ψ A x * (∏ j ∈ Aᶜ.erase i, ψ (‖x j‖^2)) ^ 2

end Peel

end Landau
