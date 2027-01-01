-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.GeometricGoals

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
open ProbabilityTheory

/-- Ordered spectral data for a regular covariance. -/
structure Spectrum where
  e : Fin 3 → V
  ortho : Orthonormal ℝ e
  first : ℝ
  second : ℝ
  third : ℝ
  ordered : third < second ∧ second < first
  full : 0 < third
  trace : first + second + third = 3

def Spectrum.u (C : Spectrum) : ℝ := 1-C.first/3

variable {n : ℕ}

def assemble (C : Spectrum) (u v w : Row n) : Gas n :=
  fun i => (√(Count n * C.first) * u i) • C.e 0 +
    (√(Count n * C.second) * v i) • C.e 1 + (√(Count n * C.third) * w i) • C.e 2

def three (G : Row n → Row n → Row n → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ u, ∫⁻ v, ∫⁻ w, G u v w ∂rowLaw [u,v] ∂rowLaw [u] ∂rowLaw []

def fiberEnergy (C : Spectrum) (f : Field n) : ℝ≥0∞ :=
  three (n := n) fun u v w =>
    let x := assemble C u v w
    ENNReal.ofReal (reducedAt x (sphereGrad f x))

def rowMean (C : Spectrum) (f : Field n) (u v : Row n) :=
  ∫ w, f (assemble C u v w) ∂rowLaw [u,v]

def rowMeanOne (C : Spectrum) (f : Field n) (u : Row n) :=
  ∫ v, rowMean C f u v ∂rowLaw [u]

/-- For Fisher information, conditional normalizations cancel against the
marginal densities. The input is then the density and the transform is sqrt. -/
def FrameBounds (C : Spectrum) (f : Field n) (T : ℝ → ℝ) : Prop :=
  let E := fiberEnergy C (T ∘ f)
  (three (n := n) (fun u v w => rowSlope [u,v] w (fun z => T (f (assemble C u v z)))) ≤
    ENNReal.ofReal (Count n) * E) ∧
  ((∫⁻ u, ∫⁻ v, rowSlope [u] v (fun z => T (rowMean C f u z)) ∂rowLaw [u] ∂rowLaw []) ≤
    ENNReal.ofReal (2*Count n) * E) ∧
  (ENNReal.ofReal C.u * (∫⁻ u, rowSlope [] u (fun z => T (rowMeanOne C f z)) ∂rowLaw []) ≤
    ENNReal.ofReal (3*Count n) * E)

def ThreeSpheres : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ C : Spectrum,
    (∀ f : Field n, ContDiff ℝ ∞ f → FrameBounds C f id) ∧
    (∀ G : Field n, positiveSmooth G → FrameBounds C G Real.sqrt)

end Landau
