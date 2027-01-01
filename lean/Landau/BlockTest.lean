-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SampleStats
public import Landau.SliceSymmetry
public import Landau.MasterReal

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

variable {n : ℕ}

/-- The event singled out by a bounded entropy test in standardized coordinates. -/
def empirical (a : V → ℝ) (x : Gas n) := (∑ i, a (x i)) / Count n

def testSet (n : ℕ) (a : V → ℝ) (r : ℝ) :=
  {x : Gas n | r ≤ empirical a x}

def goodTest (n : ℕ) (a : V → ℝ) (r L : ℝ) := testSet n a r \ bad n L

def testMass (F : Field n) (A : Set (Gas n)) := ∫ x in A, F x ∂πN n

/-- A finite upper bound on the unnormalized uniform area of an exceptional event. -/
def scarce (A : Set (Gas n)) (r : ℝ) :=
  exp (Count n * r) * (πN n).real A ≤ 2

def tempWindow (δ : ℝ) := {z : Parameters | ‖z.1‖ ≤ δ ∧ |z.2-1| ≤ δ}

def eventAt (n : ℕ) (δ : ℝ) (A : Set (Gas n)) : Set (Gas n) :=
  {v | sampleStats v ∈ tempWindow δ ∧ gasRadial v ∈ A}

def energyTail (L : ℝ) (v : V) := if L < ‖v‖^2 then ‖v‖^2 else 0

def affineTest (z : Parameters) (x : Gas n) := affine z.1 z.2 x

def raw (f : V → ℝ) (x : Gas n) := ∏ i, f (x i)
def profile (f : V → ℝ) (z : Parameters) (x : Gas n) := raw f (affineTest z x)
def total (n : ℕ) (f : V → ℝ) (z : Parameters) := ∫ x, profile f z x ∂πN n
def unitSlice (n : ℕ) (f : V → ℝ) (z : Parameters) : Field n :=
  fun x => profile f z x / total n f z

/-- Ordinary polar integration after separating the center of mass. -/
def PolarProduct (n : ℕ) (ν : Measure Parameters) : Prop :=
  SigmaFinite ν ∧ (∀ᵐ z ∂ν, 0 < z.2) ∧
  MeasurePreserving (fun p : Parameters × Gas n => affineTest p.1 p.2)
    (ν.prod (πN n)) (Measure.pi (fun _ : Idx n => (volume : Measure V)))

def PolarCoordinates : Prop := ∀ n : ℕ, ∃ ν : Measure Parameters, PolarProduct n ν

/-- Typical empirical means under an i.i.d. product, for finitely many
integrable observables, together with consistency of the sample statistics. -/
def SampleLLN : Prop :=
  ∀ f, Normalized f → ∀ a b : V → ℝ, Integrable a (lawV f) → Integrable b (lawV f) →
    ∀ δ : ℝ, 0 < δ → ∀ r t : ℝ, r < (∫ v, a v ∂lawV f) → (∫ v, b v ∂lawV f) < t →
      Tendsto (fun n : ℕ => (sampleLaw n f).real
        {v | sampleStats v ∈ tempWindow δ ∧ r ≤ empirical a v ∧ empirical b v ≤ t})
        atTop (𝓝 1)

/-- The variational formula for relative entropy with bounded Lipschitz tests,
after subtracting the log normalizer. -/
def VariationalKL : Prop :=
  ∀ f, Normalized f → ∀ r : ℝ, r < relativeH f →
    ∃ (a : V → ℝ) (K : ℝ), 0 < K ∧ (∀ v, |a v| ≤ K) ∧
      (∀ u v, |a u - a v| ≤ K*‖u-v‖) ∧
      (∫ v, exp (a v) ∂lawV maxwellian) ≤ 1 ∧ r < ∫ v, a v ∂lawV f

/-- Gaussian polar coordinates. The centered direction is independent
of the mean and residual length. -/
def NormalCoordinates : Prop :=
  ∀ n : ℕ, MeasurePreserving
    (fun v : Gas n => (sampleStats v,gasRadial v)) (sampleLaw n maxwellian)
      ((statsLaw n maxwellian).prod (πN n))

end Landau
