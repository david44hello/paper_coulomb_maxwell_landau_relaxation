-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.TopVariation

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

variable {n : ℕ}

abbrev Forms3 (n : ℕ) := Gas n → V → V → ℝ

def SymmetricFamily (M : Forms3 n) : Prop :=
  (∀ a b, ContDiff ℝ 2 (fun x => M x a b)) ∧
  (∀ x a b, M x a b = M x b a) ∧ (∀ x a, 0 ≤ M x a a) ∧
  (∀ x a b c, M x (a+b) c = M x a c + M x b c) ∧
  (∀ x (t : ℝ) a b, M x (t • a) b = t * M x a b)

def largest (M : Forms3 n) (x : Gas n) :=
  ⨆ e : {v : V // ‖v‖ = 1}, M x e.val e.val

def trace3 (M : Forms3 n) (x : Gas n) :=
  ∑ a : Fin 3, M x (EuclideanSpace.single a 1) (EuclideanSpace.single a 1)

/-- First and second Hadamard variation formulas for a simple largest
eigenvalue of a real symmetric positive semidefinite family. The trace
test suffices for the simple eigenvalue condition. -/
def Hadamard : Prop :=
  ∀ (n : ℕ) (M : Forms3 n), SymmetricFamily M →
    Continuous (largest M) ∧ ∀ x, trace3 M x < 2 * largest M x →
    ContDiffAt ℝ 2 (largest M) x ∧
    ∃ (e : Fin 3 → V) (L B C : ℝ), Orthonormal ℝ e ∧ L = largest M x ∧
      (0 ≤ C ∧ C ≤ B ∧ B < L) ∧ L+B+C = trace3 M x ∧
      M x (e 0) (e 0) = L ∧ M x (e 1) (e 1) = B ∧ M x (e 2) (e 2) = C ∧
      (∀ a b, a ≠ b → M x (e a) (e b) = 0) ∧
      (∀ w, M x w w = L*inner ℝ (e 0) w ^ 2 +
        B*inner ℝ (e 1) w ^ 2 + C*inner ℝ (e 2) w ^ 2) ∧
      (∀ z, fderiv ℝ (largest M) x z = fderiv ℝ (fun y => M y (e 0) (e 0)) x z) ∧
      ∀ z, secondAlong (largest M) x z =
        secondAlong (fun y => M y (e 0) (e 0)) x z +
        2 * ((fderiv ℝ (fun y => M y (e 0) (e 1)) x z)^2 / (L-B) +
          (fderiv ℝ (fun y => M y (e 0) (e 2)) x z)^2 / (L-C))

def scatter (x : Gas n) (a b : V) :=
  ∑ i, inner ℝ a (x i) * inner ℝ b (x i)

end Landau
