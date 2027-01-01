-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.HardyField
public import Landau.RowWork

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
variable {n : ℕ}

def topSquare (x : Gas n) : ℝ :=
  ⨆ e : {v : V // ‖v‖ = 1}, ∑ i, inner ℝ (x i) e.val ^ 2

def axproj (e : V) (x : Gas n) : Gas n := fun i => inner ℝ e (x i) • e

def mixed (x z : Gas n) (a b : V) :=
  ∑ i, (inner ℝ a (x i) * inner ℝ b (z i) + inner ℝ b (x i) * inner ℝ a (z i))

def secondAlong (q : Field n) (x z : Gas n) : ℝ :=
  fderiv ℝ (fun y => fderiv ℝ q y z) x z

/-- An orthonormal eigensystem of the scatter matrix. The smaller eigenvalues
may coincide or vanish. -/
structure Principal {n : ℕ} (x : Gas n) where
  e : Fin 3 → V
  ortho : Orthonormal ℝ e
  L : ℝ
  B : ℝ
  C : ℝ
  top : L = topSquare x
  sorted : 0 ≤ C ∧ C ≤ B ∧ B < L
  trace : L + B + C = energy x
  val₀ : component (e 0) x = L
  val₁ : component (e 1) x = B
  val₂ : component (e 2) x = C
  orth : ∀ a b, a ≠ b → (∑ i, inner ℝ (e a) (x i) * inner ℝ (e b) (x i)) = 0
  diag : ∀ w : V, (∑ i, inner ℝ (x i) w ^ 2) =
    L * inner ℝ (e 0) w ^ 2 + B * inner ℝ (e 1) w ^ 2 + C * inner ℝ (e 2) w ^ 2

/-- Simple-eigenvalue perturbation for the squared operator norm of a real
rectangular matrix. The sufficient gap condition uses the Frobenius norm. -/
def SimpleVariation : Prop :=
  ∀ (n : ℕ), Continuous (topSquare (n := n)) ∧ ∀ x : Gas n, energy x < 2 * topSquare x →
    ContDiffAt ℝ 2 topSquare x ∧ ∃ A : Principal x,
      grad topSquare x = (2:ℝ) • axproj (A.e 0) x ∧
      ∀ z : Gas n, secondAlong topSquare x z = 2 * (component (A.e 0) z +
        mixed x z (A.e 0) (A.e 1) ^ 2 / (A.L - A.B) +
        mixed x z (A.e 0) (A.e 2) ^ 2 / (A.L - A.C))

def axisStep (i : Idx n) (a : V) : Gas n := center (Pi.single i a)

def centeredTrace (q : Field n) (x : Gas n) (e : Fin 3 → V) : ℝ :=
  ∑ a, ∑ i, secondAlong q x (axisStep i (e a))

def roundLap (q : Field n) (x : Gas n) (e : Fin 3 → V) :=
  centeredTrace q x e - (secondAlong q x x + (3*(Count n - 1)-1) *
    (∑ i, inner ℝ (x i) (grad q x i))) / (3 * Count n)

/-- Green's formula for b(q) times the spherical gradient of q. In the
ambient trace we first remove translations, then the radial direction.
The continuous representatives may be extended from the compact sphere.
Locality permits q to be merely continuous where b vanishes locally. -/
def RoundGreen : Prop :=
  ∀ (n : ℕ) (q : Field n) (b : ℝ → ℝ), Continuous q →
    (∀ x ∈ shell n, (∀ᶠ t in 𝓝 (q x), b t = 0) ∨
      (ContDiffAt ℝ 2 q x ∧ ContDiffAt ℝ 1 b (q x))) →
    ∃ (X : Gas n → Gas n) (D : Field n), Continuous X ∧ Continuous D ∧
    (∀ g : Field n, ContDiff ℝ ∞ g → (∫ v, divergenceTerm X D g v ∂πN n) = 0) ∧
    ∀ x ∈ shell n, X x = b (q x) • sphereGrad q x ∧
      ∀ e : Fin 3 → V, Orthonormal ℝ e →
        D x = b (q x) * roundLap q x e + deriv b (q x) * energy (sphereGrad q x)

def lineWeight (m ε : ℝ) (χ : ℝ → ℝ) (s : ℝ) :=
  let u := 1 - s / (3*m);
  -(χ u / (u+ε)) / (2 * (1-u))

end Landau
