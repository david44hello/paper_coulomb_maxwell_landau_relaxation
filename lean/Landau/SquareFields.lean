-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Regularization
public import Landau.TurnDerivative
public import Landau.GeometricGoals

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
variable {n : ℕ}

abbrev Directions (n : ℕ) := Idx n → Idx n → Fin 3 → Gas n → Gas n
abbrev Coeffs (n : ℕ) := Idx n → Idx n → Field n

def along (Y : Gas n → Gas n) (f : Field n) : Field n :=
  fun x => fderiv ℝ f x (Y x)

def tripleD (Y : Directions n) (f : Field n) : Flux n :=
  fun i j x => WithLp.toLp 2 (fun k => along (Y i j k) f x)

/-- Smooth divergence-free vector fields and strictly positive coefficients
which are first integrals of their respective fields. -/
structure SquareData (Y : Directions n) (w : Coeffs n) : Prop where
  smooth : ∀ i j k, ContDiff ℝ ∞ (Y i j k)
  tangent : ∀ i j k, ∀ x ∈ shell n, Tangent x (Y i j k x)
  skew : ∀ u v : Field n, ContDiff ℝ ∞ u → ContDiff ℝ ∞ v →
    ∀ i j k, (∫ x, along (Y i j k) u x * v x ∂πN n) =
      -(∫ x, u x * along (Y i j k) v x ∂πN n)
  weight : ∀ i j, ContDiff ℝ ∞ (w i j) ∧ ∀ x, 0 < w i j x
  conserved : ∀ i j k x, along (Y i j k) (w i j) x = 0

def closedD (Y : Directions n) (f : Field n) (g : Flux n) : Prop :=
  MemLp f 2 (πN n) ∧ (∀ i j, MemLp (g i j) 2 (πN n)) ∧
  ∃ u : ℕ → Field n, (∀ k, ContDiff ℝ ∞ (u k)) ∧
    Tendsto (fun k => eLpNorm (u k - f) 2 (πN n)) atTop (𝓝 0) ∧
    ∀ i j, Tendsto (fun k => eLpNorm (tripleD Y (u k) i j - g i j) 2 (πN n))
      atTop (𝓝 0)

def squareCost (w : Coeffs n) (G : Flux n) :=
  ∑ i, ∑ j, ∫⁻ x, ENNReal.ofReal (w i j x) * ENNReal.ofReal (‖G i j x‖^2) ∂πN n

def squareForm (Y : Directions n) (w : Coeffs n) (a b : ℝ) (f : Field n) :=
  ENNReal.ofReal a *
    ⨅ g : {G : Flux n // closedD Y f G}, ENNReal.ofReal b * squareCost w g.val

def squareCore (Y : Directions n) (w : Coeffs n) (a b δ : ℝ) (f : Field n) :=
  ENNReal.ofReal a * (ENNReal.ofReal b * squareCost w (tripleD Y f)) +
    ENNReal.ofReal δ * round f

def squareOperator (Y : Directions n) (w : Coeffs n) (a b : ℝ) (f : Field n) : Field n :=
  fun x => (a*b) * ∑ i, ∑ j, w i j x * ∑ k, along (Y i j k) (along (Y i j k) f) x

/-- The supremum of increasing closed Markov forms is a closed Markov
form if the limit has dense domain, here witnessed by all smooth functions.
The constant functions have zero energy for every member. -/
def MonotoneGeneration : Prop :=
  ∀ (n : ℕ) (A : ℝ → Field n → ℝ≥0∞) (Q : Field n → ℝ≥0∞),
    (∀ ε ∈ Ioc (0:ℝ) 1, ∃ S : Flow n, Generated (A ε) S) →
    (∀ f, ContDiff ℝ ∞ f → Q f ≠ ⊤) →
    (∀ f, MemLp f 2 (πN n) → AntitoneOn (fun ε => A ε f) (Ioc 0 1) ∧
      Q f = ⨆ ε : Ioc (0:ℝ) 1, A ε.val f) →
    ∃ S : Flow n, Generated Q S

/-- Closed graph consequence of strong convergence of contraction semigroups. -/
def GeneratorPass : Prop :=
  ∀ (n : ℕ) (A : ℝ → Field n → ℝ≥0∞) (Q : Field n → ℝ≥0∞)
    (U : ℝ → Flow n) (S : Flow n),
    (∀ ε ∈ Ioc (0:ℝ) 1, Generated (A ε) (U ε)) → Generated Q S → strongCompact U S →
    ∀ f g : Field n, ∀ G : ℝ → Field n,
      (∀ ε ∈ Ioc (0:ℝ) 1, hasGenerator (U ε) f (G ε)) → MemLp g 2 (πN n) →
      Tendsto (fun ε => eLpNorm (G ε - g) 2 (πN n)) (𝓝[>] (0:ℝ)) (𝓝 0) →
      hasGenerator S f g

def softCoeff (γ ε : ℝ) : Coeffs n :=
  fun i j x => (‖x i - x j‖^2 + ε)^(γ/2)

end Landau
