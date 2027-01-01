-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.TopVariation
public import Landau.Isotropy
public import Landau.Differentiation

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace SphereCalculus
variable {n : ℕ} {x u v : Gas n} {q g : Field n} {b : ℝ → ℝ}
variable {ι : Type} [Fintype ι] {w : ι → Gas n}

def dot (u x : Gas n) := ∑ i, inner ℝ (u i) (x i)

def dual (u : Gas n) : Gas n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := dot u
    map_add' := fun a c => by simp [dot,inner_add_right,Finset.sum_add_distrib]
    map_smul' := fun t a => by simp [dot,inner_smul_right,Finset.mul_sum] }

def wedge (u v : Gas n) : Gas n →L[ℝ] Gas n :=
  (dual u).smulRight v - (dual v).smulRight u

def reflect (u x : Gas n) := x - (2 * dot u x / dot u u) • u

def steer (u v : Gas n) (t : ℝ) := u + (t * (dot u u / 2)) • v

def curve (u v : Gas n) (t : ℝ) (x : Gas n) := reflect (steer u v t) (reflect u x)

def ZeroMean (u : Gas n) : Prop := ∑ i, u i = 0

def Law (w : ι → Gas n) : Prop :=
  (∀ i, ZeroMean (w i)) ∧
  (∀ y, ∑ i, dot (w i) y • w i = center y) ∧
  ∑ i, dot (w i) (w i) = 3 * (Count n - 1)

abbrev Ax (n : ℕ) := Fin 3 × Idx n

def axes (n : ℕ) (e : Fin 3 → V) (p : Ax n) := axisStep p.2 (e p.1)

abbrev Bil (n : ℕ) := Gas n →L[ℝ] Gas n →L[ℝ] ℝ

def diagSum (w : ι → Gas n) (B : Bil n) := ∑ i, B (w i) (w i)

def squareSum (w : ι → Gas n) (x : Gas n) (B : Bil n) :=
  ∑ i, ∑ j, B (wedge (w i) (w j) x) (wedge (w i) (w j) x)

def slope (u v : Gas n) (q : Field n) (x : Gas n) :=
  fderiv ℝ q x (wedge u v x)

def weighted (u v : Gas n) (q : Field n) (b : ℝ → ℝ) (x : Gas n) :=
  b (q x) * slope u v q x

def Regular (q : Field n) (b : ℝ → ℝ) (x : Gas n) :=
  (∀ᶠ t in 𝓝 (q x), b t = 0) ∨ (ContDiffAt ℝ 2 q x ∧ ContDiffAt ℝ 1 b (q x))

def angular (w : ι → Gas n) (q : Field n) (b : ℝ → ℝ) (x : Gas n) :=
  (∑ i, ∑ j, slope (w i) (w j) (weighted (w i) (w j) q b) x) / (2 * (3 * Count n))

def current (q : Field n) (b : ℝ → ℝ) (x : Gas n) := b (q x) • sphereGrad q x

def SkewLaw (n : ℕ) : Prop :=
  ∀ u v : Gas n, ZeroMean u → ZeroMean v → ∀ f : Field n, ContDiff ℝ 1 f →
    (∫ x, slope u v f x ∂πN n) = 0

end SphereCalculus

end Landau
