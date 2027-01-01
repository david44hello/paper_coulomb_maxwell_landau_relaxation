-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BaseRows

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open ProbabilityTheory

/-- Principal axes of the unscaled sample scatter matrix. -/
structure Axes {n : ℕ} (x : Gas n) where
  e : Fin 3 → V
  ortho : Orthonormal ℝ e
  desc : StrictAnti (fun a => ‖spatialRow x (e a)‖ ^ 2)
  full : 0 < ‖spatialRow x (e 2)‖ ^ 2
  diag : ∀ a b, a ≠ b → inner ℝ (spatialRow x (e a)) (spatialRow x (e b)) = 0

/-- Standard Wishart fact in principal-axis coordinates. Centering an iid Gaussian
sample gives a Wishart scatter matrix of m-1 degrees of freedom. Its ordered
eigenvalues are positive and distinct almost surely when m-1 ≥ 3. -/
def WishartSimple : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ᵐ x ∂Measure.pi (fun _ : Idx n => stdGaussian V),
    Nonempty (Axes (center x))

variable {n : ℕ}

def regularRows (n : ℕ) : Set (Gas n) :=
  {x | ∃ (C : Spectrum) (u v w : Row n), u ∈ rowSphere [] ∧ v ∈ rowSphere [u] ∧
    w ∈ rowSphere [u,v] ∧ x = assemble C u v w}

def normalizedAxis (x : Gas n) (e : V) : Row n :=
  ‖spatialRow x e‖⁻¹ • spatialRow x e

def axisVal (x : Gas n) (e : V) := ‖spatialRow x e‖ ^ 2 / Count n

end Landau
