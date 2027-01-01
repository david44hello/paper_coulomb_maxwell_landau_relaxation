-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SphereData

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace Harmonics
open SphereCalculus
variable {n : ℕ}

abbrev LinearForm (n : ℕ) := Gas n →L[ℝ] ℝ

def slopeAt (p : Field n) (z : Gas n) : Field n := fun y => fderiv ℝ p y z

/-- Homogeneous polynomials given by products of linear forms and linear combinations. -/
inductive Hom (n : ℕ) : ℕ → Field n → Prop
  | constant (a : ℝ) : Hom n 0 (fun _ => a)
  | zero (k : ℕ) : Hom n k 0
  | add {k : ℕ} {f g : Field n} : Hom n k f → Hom n k g → Hom n k (f+g)
  | scale {k : ℕ} {f : Field n} (a : ℝ) : Hom n k f → Hom n k (a • f)
  | step {k : ℕ} {f : Field n} (L : LinearForm n) : Hom n k f → Hom n (k+1) (fun x => L x * f x)

inductive Poly (n : ℕ) : Field n → Prop
  | term {k : ℕ} {f : Field n} : Hom n k f → Poly n f
  | add {f g : Field n} : Poly n f → Poly n g → Poly n (f+g)

def pair (p f : Field n) : ℝ := ∫ x, p x * f x ∂πN n
def dir (p f : Field n) : ℝ := ∫ x, dot (sphereGrad p x) (sphereGrad f x) ∂πN n

def rate (n k : ℕ) : ℝ :=
  (k:ℝ) * ((k:ℝ) + 3 * Count n - 5) / (3 * Count n)

def Eigen (k : ℕ) (p : Field n) : Prop :=
  ContDiff ℝ ∞ p ∧ ∀ f : Field n, ContDiff ℝ ∞ f → dir p f = rate n k * pair p f

def Band (n : ℕ) : ℕ → Field n → Prop
  | 0, f => ∃ a : ℝ, f = fun _ => a
  | k+1, f => ∃ p u, Band n k p ∧ Eigen (k+1) u ∧ f = p + u

def Solves (a : ℝ) (p u : Field n) : Prop :=
  ∀ f : Field n, ContDiff ℝ ∞ f → dir u f = a * pair u f - pair p f

def Integrated (n : ℕ) : Prop :=
  ∀ p f : Field n, ContDiff ℝ ∞ p → ContDiff ℝ ∞ f →
    dir p f = -pair (fun x => roundLap p x (EuclideanSpace.basisFun (Fin 3) ℝ)) f

def Positive (n : ℕ) : Prop :=
  ∀ f : Field n, ContDiff ℝ ∞ f → (∫ x, f x ∂πN n) = 0 →
    rate n 1 * pair f f ≤ dir f f

end Harmonics

end Landau
