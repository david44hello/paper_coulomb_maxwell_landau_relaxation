-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BlockTest
public import Landau.SquareFields

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
variable {n : ℕ}

def flatVol (n : ℕ) : Measure (Gas n) := Measure.pi fun _ => (volume : Measure V)

def rootProduct (f : V → ℝ) (x : Gas n) := ∏ i, √(f (x i))

def gradProduct (f : V → ℝ) (g : V → V) (x : Gas n) : Gas n :=
  fun i => (∏ j ∈ Finset.univ.erase i, √(f (x j))) • g (x i)

def WeakGas (u : Field n) (G : Gas n → Gas n) : Prop :=
  (∀ R : ℝ, MemLp u 2 ((flatVol n).restrict (Metric.ball (0 : Gas n) R))) ∧
  (∀ i, ∀ R : ℝ, MemLp (fun x => G x i) 2 ((flatVol n).restrict (Metric.ball (0 : Gas n) R))) ∧
  ∀ (φ : Field n), ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ i j,
    (∫ x, u x * fderiv ℝ φ x (Pi.single i (EuclideanSpace.single j 1)) ∂flatVol n) =
      -(∫ x, φ x * G x i j ∂flatVol n)

/-- Tensor product rule in W^{1,2}_loc for functions on independent factors. -/
def TensorRule : Prop :=
  ∀ f g, WeakRoot f g → ∀ n, WeakGas (n := n) (rootProduct f) (gradProduct f g)

/-- Slicing a local Sobolev function in smooth polar coordinates.
Directional derivatives along smooth tangent fields are taken in the
L² graph on the compact sphere. The constant c is arbitrary. -/
def SobolevSlices : Prop :=
  ∀ n (ν : Measure Parameters), PolarProduct n ν →
    ∀ u G, WeakGas (n := n) u G → ∀ Y : Directions n,
      (∀ i j k, ContDiff ℝ ∞ (Y i j k)) →
      (∀ i j k, ∀ x ∈ shell n, Tangent x (Y i j k x)) →
      ∀ᵐ z ∂ν, ∀ c : ℝ, closedD Y (fun x => c * u (affineTest z x))
        (fun i j x => WithLp.toLp 2 (fun k =>
          c * (∑ m, inner ℝ (G (affineTest z x) m) (√z.2 • Y i j k x m))))

def transportFlux (f : V → ℝ) (g : V → V) : Flux n :=
  fun i j x => cross (x i - x j) (gradProduct f g x i - gradProduct f g x j)

def costDensity (γ : ℝ) (f : V → ℝ) (g : V → V) (x : Gas n) :=
  ENNReal.ofReal (2/(Count n * (Count n-1))) *
    ∑ i, ∑ j, pairWeight γ (x i-x j) * ENNReal.ofReal (‖transportFlux f g i j x‖^2)

def lifted (f : V → ℝ) (g : V → V) (z : Parameters) : Flux n :=
  fun i j x => (√(total n f z))⁻¹ • transportFlux f g i j (affineTest z x)

def jointD (n : ℕ) (γ : ℝ) (f : V → ℝ) (g : V → V) (z : Parameters) :=
  ∫⁻ x : Gas n, costDensity γ f g (affineTest z x) ∂πN n

def jointT (n : ℕ) (L : ℝ) (f : V → ℝ) (z : Parameters) :=
  ∫⁻ x : Gas n, ENNReal.ofReal (energyTail L (affineTest z x 0) * profile f z x) ∂πN n

end Landau
