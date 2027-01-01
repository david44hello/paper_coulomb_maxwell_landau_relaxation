-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.Ring.Semireal.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.CategoryTheory.Countable
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLawExists
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.Probability.StrongLaw
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Tactic
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Topology.UniformSpace.Uniformizable

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

open ProbabilityTheory
open scoped ContDiff
namespace Landau
variable {n : ℕ} {γ : ℝ}


abbrev Idx (n : ℕ) := Fin (n + 2)
abbrev V := EuclideanSpace ℝ (Fin 3)
abbrev Gas (n : ℕ) := Idx n → V
abbrev Count (n : ℕ) : ℝ := ((n + 2 : ℕ) : ℝ)
def energy {n : ℕ} {X : Type*} [Norm X] (v : Idx n → X) : ℝ :=
  ∑ i, ‖v i‖ ^ 2
def center {n : ℕ} (x : Gas n) : Gas n :=
  fun i => x i - (Count n)⁻¹ • ∑ j, x j
def gasRadial {n : ℕ} (x : Gas n) : Gas n :=
  fun i => (√(3 * Count n) / √(energy (center x))) • center x i
def πN (n : ℕ) : Measure (Gas n) :=
  (Measure.pi (fun _ : Idx n => stdGaussian V)).map gasRadial
structure Density {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (F : Ω → ℝ) : Prop where
  meas : Measurable F
  nonneg : ∀ᵐ x ∂μ, 0 ≤ F x
  mass : ∫ x, F x ∂μ = 1
def Symmetric {n : ℕ} {X : Type*} [MeasurableSpace X] (μ : Measure (Idx n → X))
    (F : (Idx n → X) → ℝ) : Prop :=
  ∀ e : Equiv.Perm (Idx n), ∀ᵐ v ∂μ, F (v ∘ e) = F v
def Capped {n : ℕ} {X : Type*} [MeasurableSpace X] (μ : Measure (Idx n → X))
    (F : (Idx n → X) → ℝ) (K : ℝ) : Prop :=
  ∀ᵐ x ∂μ, F x ≤ exp (K * Count n)
def FiniteH {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (F : Ω → ℝ) : Prop :=
  Integrable (fun v => F v * log (F v)) μ
def H {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (F : Ω → ℝ) : ℝ :=
  ∫ v, F v * log (F v) ∂μ
def h {n : ℕ} {X : Type*} [MeasurableSpace X] (μ : Measure (Idx n → X))
    (F : (Idx n → X) → ℝ) : ℝ := H μ F / Count n
def moment {n : ℕ} {X : Type*} [Norm X] [MeasurableSpace X] (μ : Measure (Idx n → X))
    (F : (Idx n → X) → ℝ) (k : ℝ) : ℝ :=
  ∫ v, ‖v 0‖ ^ (2 * k) * F v ∂μ
abbrev Field (n : ℕ) := Gas n → ℝ
abbrev Flux (n : ℕ) := Idx n → Idx n → Gas n → V
def shell (n : ℕ) : Set (Gas n) :=
  {x | energy x = 3 * Count n ∧ ∑ i, x i = 0}
def affine (u : V) (T : ℝ) (x : Gas n) : Gas n :=
  fun i => u + √T • x i
def grad (f : Field n) (x : Gas n) : Gas n :=
  fun i => WithLp.toLp 2 fun k =>
    fderiv ℝ f x (Pi.single i (EuclideanSpace.single k 1))
def cross (v w : V) : V :=
  WithLp.toLp 2 (v.ofLp ⨯₃ w.ofLp)
def rotation (f : Field n) : Flux n :=
  fun i j x => cross (x i - x j) (grad f x i - grad f x j)
def InGraph (f : Field n) (g : Flux n) : Prop :=
  MemLp f 2 (πN n) ∧ (∀ i j, MemLp (g i j) 2 (πN n)) ∧
  ∃ u : ℕ → Field n, (∀ k, ContDiff ℝ ∞ (u k)) ∧
    Tendsto (fun k => eLpNorm (u k - f) 2 (πN n)) atTop (𝓝 0) ∧
    ∀ i j, Tendsto (fun k => eLpNorm (rotation (u k) i j - g i j) 2 (πN n))
      atTop (𝓝 0)
def pairWeight (γ : ℝ) (z : V) : ℝ≥0∞ :=
  (ENNReal.ofReal (‖z‖ ^ 2)) ^ (γ / 2)
def cost (γ : ℝ) (g : Flux n) : ℝ≥0∞ :=
  ENNReal.ofReal (2 / (Count n * (Count n - 1))) *
    ∑ i, ∑ j, ∫⁻ x, pairWeight γ (x i - x j) *
      ENNReal.ofReal (‖g i j x‖ ^ 2) ∂πN n
def production (γ : ℝ) (F : Field n) : ℝ≥0∞ :=
  ⨅ g : {G : Flux n // InGraph (fun x => √(F x)) G}, cost γ g.val
open Classical in
def entropy (F : Field n) : ℝ≥0∞ :=
  if FiniteH (πN n) F then ENNReal.ofReal (h (πN n) F) else ⊤
def MaxwellLSI (C : ℝ) : Prop :=
  ∀ (m : ℕ), 4 ≤ m → ∀ (u : V) (T : ℝ), 0 < T → ∀ F : Field m,
    Density (πN m) (F ∘ affine u T) →
    entropy (F ∘ affine u T) ≤ ENNReal.ofReal C * production 0 (F ∘ affine u T)
def Unconditional (C γ : ℝ) : Prop :=
  ∀ (m : ℕ), 4 ≤ m → ∀ F : Field m, Density (πN m) F →
    entropy F / ENNReal.ofReal (C * (6 * Count m) ^ (|γ| / 2)) ≤ production γ F
def eta (y : ℝ) : ℝ := y * log y - y + 1
def powerWeight (k : ℝ) (x : Gas n) : ℝ :=
  1 + (∑ i, ‖x i‖ ^ (2*k)) / Count n
def expWeight (β a : ℝ) (x : Gas n) : ℝ :=
  (∑ i, exp (a * ‖x i‖ ^ β)) / Count n
def weighted (F W : Field n) : ℝ :=
  (∫ x, eta (F x) * W x ∂πN n) / Count n
def expMoment (F : Field n) (β a : ℝ) : ℝ :=
  ∫ x, exp (a * ‖x 0‖ ^ β) * F x ∂πN n
def shifted (F : Field n) (k : ℝ) : ℝ :=
  ∫ x, (1 + ‖x 0‖ ^ 2) ^ k * F x ∂πN n
def tail (F : Field n) (L : ℝ) : ℝ :=
  ∫ x in {v : Gas n | L < ‖v 0‖^2}, ‖x 0‖^2 * F x ∂πN n
def bad (n : ℕ) (L : ℝ) : Set (Gas n) :=
  {x | 3 / 2 * Count n < ∑ i, if L < ‖x i‖^2 then ‖x i‖^2 else 0}
def badEntropy (F : Field n) (L : ℝ) : ℝ :=
  (∫ x in bad n L, F x * max (log (F x)) 0 ∂πN n) / Count n
def Master (γ C : ℝ) : Prop :=
  ∀ (m : ℕ), 4 ≤ m → ∀ L : ℝ, 48 ≤ L → ∀ F : Field m, Density (πN m) F →
    Symmetric (πN m) F → FiniteH (πN m) F →
    entropy F ≤ ENNReal.ofReal (badEntropy F L) +
      ENNReal.ofReal (C * L ^ (|γ| / 2)) * production γ F +
      ENNReal.ofReal (C * tail F (L / 7))
def tangentPart (x w : Gas n) : Gas n :=
  fun i => center w i - ((∑ r, inner ℝ (x r) (w r)) / (3 * Count n)) • x i
def sphereGrad (f : Field n) (x : Gas n) := tangentPart x (grad f x)
def form (γ : ℝ) (f : Field n) : ℝ≥0∞ :=
  ENNReal.ofReal (Count n / 4) * ⨅ g : {G : Flux n // InGraph f G}, cost γ g.val
def variance {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ) : ℝ :=
  ∫ x, (f x - ∫ y, f y ∂μ)^2 ∂μ
def positiveSmooth (F : Field n) : Prop :=
  ContDiff ℝ ∞ F ∧ (∀ x, 0 < F x) ∧ Density (πN n) F
def round (f : Field n) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (energy (sphereGrad f x)) ∂πN n
abbrev Row (n : ℕ) := EuclideanSpace ℝ (Idx n)
def centerRow (x : Row n) : Row n :=
  WithLp.toLp 2 (fun i => x i - (∑ j, x j) / Count n)
def remaining (L : List (Row n)) (x : Row n) : Row n :=
  centerRow x - (L.map fun a => inner ℝ a (centerRow x) • a).sum
def direction (L : List (Row n)) (x : Row n) : Row n :=
  ‖remaining L x‖⁻¹ • remaining L x
def rowLaw (L : List (Row n)) : Measure (Row n) :=
  (stdGaussian (Row n)).map (direction L)
def rowSlope (L : List (Row n)) (x : Row n) (g : Row n → ℝ) : ℝ≥0∞ :=
  ⨆ a : {a : Row n // ‖a‖ ≤ 1 ∧ (∑ i, a i) = 0 ∧
      inner ℝ a x = 0 ∧ ∀ y ∈ L, inner ℝ a y = 0},
    ENNReal.ofReal ((deriv (fun t : ℝ => g (direction L (x + t • a.val))) 0)^2)
def rowSphere (L : List (Row n)) : Set (Row n) :=
  {x | ‖x‖ = 1 ∧ (∑ i, x i) = 0 ∧ ∀ y ∈ L, inner ℝ y x = 0}
inductive FrameList : List (Row n) → Prop
  | nil : FrameList []
  | single {u : Row n} : u ∈ rowSphere [] → FrameList [u]
  | pair {u v : Row n} : u ∈ rowSphere [] → v ∈ rowSphere [u] → FrameList [u,v]
def RowSmooth (L : List (Row n)) (g : Row n → ℝ) : Prop :=
  Measurable g ∧ ContDiffOn ℝ ∞ g (rowSphere L)
def RowPoincare : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ L : List (Row n), FrameList L →
  ∀ g, RowSmooth L g → ∀ b : ℝ,
    (∫⁻ x, ENNReal.ofReal ((g x - b)^2) ∂rowLaw L) ≤
      ENNReal.ofReal (((∫ x, g x ∂rowLaw L) - b)^2) +
      ENNReal.ofReal (1/((n:ℝ)-L.length)) * ∫⁻ x, rowSlope L x g ∂rowLaw L
def oneRow (G : Row n → ℝ≥0∞) := ∫⁻ u, G u ∂rowLaw []
section
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
def distanceSquare (F : Ω → ℝ) (x : Ω) : ℝ := (√(F x)-1)^2
end
def RoundBakryEmery : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ F : Field n, positiveSmooth F →
    entropy F ≤ ENNReal.ofReal (6/(3*Count n-5)) * round (fun x => √(F x))
def RowBakryEmery : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ L : List (Row n), FrameList L →
    ∀ g, RowSmooth L g → (∀ x, 0 < g x) →
    (∫⁻ x, ENNReal.ofReal (eta (g x)) ∂rowLaw L) ≤
      ENNReal.ofReal (eta (∫ x, g x ∂rowLaw L)) + ENNReal.ofReal (2/((n:ℝ)-L.length-1)) *
      ∫⁻ x, rowSlope L x (fun y => √(g y)) ∂rowLaw L
def RowSobolev : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ g : Row n → ℝ, RowSmooth [] g → (∀ x, 0 < g x) →
    ∀ q D : ℝ, 0 < q → 0 ≤ D →
    oneRow (fun x => rowSlope [] x (fun y => √(g y))) ≤ ENNReal.ofReal D →
    let d := (n:ℝ)
    let p := d/(d-2)
    let r := fun x => g x / q
    (∫ x, distanceSquare r x ^ p ∂rowLaw []) ≤
      ((∫ x, distanceSquare r x ∂rowLaw []) + 4/(d*(d-2))/q * D) ^ p
def RowPowerSobolev : Prop :=
  ∀ L : List (Row 5), FrameList L → ∀ g, RowSmooth L g → (∀ x, 0 < g x) →
    ∀ q R : ℝ, (∫ x, g x ∂rowLaw L) = q → 0 < q → 0 ≤ R →
      (∫⁻ x, rowSlope L x (fun y => √(g y)) ∂rowLaw L) ≤ ENNReal.ofReal R →
      let d := (5:ℝ) - L.length
      let p := d/(d-2)
      (∫ x, (g x/q)^p ∂rowLaw L) ≤ (1 + 4/(d*(d-2))/q * R)^p
def Cabs : ℝ := 3 + 306 + 56 * ((36 + 192 * 576) / 4)
def totalPower (F : Field n) (k : ℝ) : ℝ :=
  weighted F (powerWeight k) + moment (πN n) F k
def totalExp (F : Field n) (β a : ℝ) : ℝ :=
  weighted F (expWeight β a) + expMoment F β a
def tailFactor (β a : ℝ) : ℝ := max 1 ((4 / (a * β * exp 1)) ^ (2 / β))
def Good (F : Field n) : Prop :=
  Density (πN n) F ∧ Symmetric (πN n) F ∧ FiniteH (πN n) F
def atCost (γ : ℝ) (F : Field n) (d : ℝ) : Prop :=
  0 ≤ d ∧ production γ F ≤ ENNReal.ofReal d
def StaticN (γ : ℝ) : Prop :=
  ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧
  (∀ (m : ℕ), 4 ≤ m → ∀ F : Field m, Good F → ∀ d : ℝ, atCost γ F d →
    ∀ K : ℝ, 0 ≤ K → Capped (πN m) F K → ∀ L : ℝ, 48 ≤ L →
    h (πN m) F ≤ C * L ^ (|γ|/2) * d + C * (1+K) * tail F (L/7)) ∧
  (∀ k : ℝ, 1 < k → ∃ ck : ℝ, 0 < ck ∧
    ∀ (m : ℕ), 4 ≤ m → ∀ F : Field m, Good F → ∀ d : ℝ, atCost γ F d →
      (∀ K : ℝ, 0 ≤ K → Capped (πN m) F K →
        ck * h (πN m) F ^ (1 + |γ|/(2*(k-1))) /
          ((1+K) * moment (πN m) F k) ^ (|γ|/(2*(k-1))) ≤ d) ∧
      (∀ L : ℝ, 48 ≤ L →
        h (πN m) F ≤ C * L ^ (|γ|/2) * d +
          C * 7 ^ (k-1) * L ^ (-(k-1)) * totalPower F k) ∧
      ck * h (πN m) F ^ (1 + |γ|/(2*(k-1))) /
        totalPower F k ^ (|γ|/(2*(k-1))) ≤ d) ∧
  (∀ β a : ℝ, 0 < β → β ≤ 2 → 0 < a → ∃ B : ℝ, 1 ≤ B ∧
    ∀ (m : ℕ), 4 ≤ m → ∀ F : Field m, Good F → ∀ d : ℝ, atCost γ F d →
      (∀ K : ℝ, 0 ≤ K → Capped (πN m) F K → 0 < h (πN m) F →
        c * h (πN m) F / (1 + 2/a *
          log (B * ((1+K) * expMoment F β a) / h (πN m) F)) ^ (|γ|/β) ≤ d) ∧
      (∀ L : ℝ, 48 ≤ L →
        h (πN m) F ≤ C * L ^ (|γ|/2) * d +
          C * tailFactor β a * exp (-(a/2)*(L/7)^(β/2)) * totalExp F β a) ∧
      (0 < h (πN m) F →
        c * h (πN m) F / (1 + 2/a *
          log (B * totalExp F β a / h (πN m) F)) ^ (|γ|/β) ≤ d))
structure Balance (H : ℝ → ℝ) (D : ℝ → ℝ≥0∞) : Prop where
  nonneg : ∀ t, 0 ≤ t → 0 ≤ H t
  interval : ∀ s t : ℝ, 0 ≤ s → s < t →
    ENNReal.ofReal (H t) + (∫⁻ r in Ioc s t, D r) ≤ ENNReal.ofReal (H s)
abbrev Flow (n : ℕ) := ℝ → Field n → Field n
abbrev Path (n : ℕ) := ℝ → Field n
structure Generated (Q : Field n → ℝ≥0∞) (S : Flow n) : Prop where
  start : ∀ f, S 0 f = f
  measurable : ∀ t, 0 ≤ t → ∀ f, Measurable f → Integrable f (πN n) → Measurable (S t f)
  respects : ∀ t, 0 ≤ t → ∀ f g, f =ᵐ[πN n] g → S t f =ᵐ[πN n] S t g
  add : ∀ t, 0 ≤ t → ∀ f g, Integrable f (πN n) → Integrable g (πN n) →
    S t (f + g) =ᵐ[πN n] S t f + S t g
  scale : ∀ t, 0 ≤ t → ∀ (c : ℝ) f, Integrable f (πN n) →
    S t (c • f) =ᵐ[πN n] c • S t f
  comp : ∀ s t, 0 ≤ s → 0 ≤ t → ∀ f, Integrable f (πN n) →
    S (s+t) f =ᵐ[πN n] S s (S t f)
  positive : ∀ t, 0 ≤ t → ∀ f, Integrable f (πN n) → (0 : Field n) ≤ᵐ[πN n] f →
    (0 : Field n) ≤ᵐ[πN n] S t f
  one : ∀ t, 0 ≤ t → S t (fun _ => 1) =ᵐ[πN n] fun _ => 1
  contraction : ∀ (p : ℝ≥0∞), 1 ≤ p → ∀ t, 0 ≤ t → ∀ f, MemLp f p (πN n) →
    MemLp (S t f) p (πN n) ∧ eLpNorm (S t f) p (πN n) ≤ eLpNorm f p (πN n)
  selfAdjoint : ∀ t, 0 ≤ t → ∀ f g, MemLp f 2 (πN n) → MemLp g 2 (πN n) →
    (∫ x, S t f x * g x ∂πN n) = ∫ x, f x * S t g x ∂πN n
  strong : ∀ f, MemLp f 2 (πN n) →
    Tendsto (fun t => eLpNorm (S t f - f) 2 (πN n)) (𝓝[>] (0:ℝ)) (𝓝 0)
  quadratic : ∀ f, MemLp f 2 (πN n) →
    Q f = ⨆ t : {u : ℝ // 0 < u}, ENNReal.ofReal
      ((∫ x, (f x - S t.val f x) * f x ∂πN n) / t.val)
def Canonical (γ : ℝ) (S : Flow n) := Generated (form γ) S
def evolves (γ : ℝ) (F : Path n) : Prop :=
  ∃ S : Flow n, Canonical γ S ∧ ∀ t, 0 ≤ t → F t = S t (F 0)
structure EvolutionLaw (γ : ℝ) : Prop where
  density : ∀ {m}, 1 ≤ m → ∀ F : Path m, evolves γ F → Density (πN m) (F 0) →
    FiniteH (πN m) (F 0) → ∀ t, 0 ≤ t → Density (πN m) (F t) ∧ FiniteH (πN m) (F t)
  symm : ∀ {m}, 1 ≤ m → ∀ F : Path m, evolves γ F → Good (F 0) →
    ∀ t, 0 ≤ t → Good (F t)
  cap : ∀ {m}, 1 ≤ m → ∀ F : Path m, evolves γ F → Density (πN m) (F 0) →
    ∀ K, Capped (πN m) (F 0) K → ∀ t, 0 ≤ t → Capped (πN m) (F t) K
  entropyLaw : ∀ {m}, 1 ≤ m → ∀ F : Path m, evolves γ F → Density (πN m) (F 0) →
    FiniteH (πN m) (F 0) → Balance (fun s => h (πN m) (F s)) (fun s => production γ (F s))
def kLinear (α : ℝ) := 1 + α/2 + 2/α
def kStar (α : ℝ) := 1 + 4/α
def aStar : ℝ := 1/2000
def ModerateMoment (γ k : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ), 2 ≤ m → ∀ F : Path m, evolves γ F → Good (F 0) →
    ∀ t, 0 ≤ t →
      shifted (F t) k ≤ shifted (F 0) k + C*t ∧
      weighted (F t) (powerWeight k) ≤
        2^k * weighted (F 0) (powerWeight k) + C*t*h (πN m) (F 0) ∧
      moment (πN m) (F t) k ≤ 2^(k-1)*(1+moment (πN m) (F 0) k) + C*t ∧
      (2 ≤ k → moment (πN m) (F t) k ≤ moment (πN m) (F 0) k + C*t ∧
        weighted (F t) (powerWeight k) ≤ weighted (F 0) (powerWeight k) + C*t*h (πN m) (F 0))
def VerySoftMoment (γ k : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ), 2 ≤ m → ∀ F : Path m, evolves γ F → Good (F 0) →
    ∀ t, 0 ≤ t → shifted (F t) k ≤ 2*shifted (F 0) k + C*(1+h (πN m) (F 0))*t
def CriticalMoment (α k : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ), 2 ≤ m → ∀ F : Path m, evolves (-2-α) F → Good (F 0) →
    ∀ t, 0 ≤ t → shifted (F t) k ≤ 2*shifted (F 0) k +
      C*(t + h (πN m) (F 0)^(α*(k-1)/4)*t^((k-1)/2))
def GaussianMoment (γ : ℝ) : Prop :=
  ∀ (m : ℕ), 2 ≤ m → ∀ F : Path m, evolves γ F → Good (F 0) →
    ∀ t, 0 ≤ t →
      expMoment (F t) 2 aStar ≤ expMoment (F 0) 2 aStar + 20/aStar ∧
      weighted (F t) (expWeight 2 aStar) ≤ weighted (F 0) (expWeight 2 aStar) +
        20/aStar*h (πN m) (F 0)
def regularCost (γ ε : ℝ) (g : Flux n) : ℝ≥0∞ :=
  ENNReal.ofReal (2 / (Count n * (Count n - 1))) *
    ∑ i, ∑ j, ∫⁻ x, (ENNReal.ofReal (‖x i - x j‖^2 + ε)) ^ (γ / 2) *
      ENNReal.ofReal (‖g i j x‖ ^ 2) ∂πN n
def regularForm (γ ε : ℝ) (f : Field n) : ℝ≥0∞ :=
  ENNReal.ofReal (Count n / 4) *
    ⨅ g : {G : Flux n // InGraph f G}, regularCost γ ε g.val
def ellipticCore (γ ε δ : ℝ) (f : Field n) : ℝ≥0∞ :=
  ENNReal.ofReal (Count n / 4) * regularCost γ ε (rotation f) +
    ENNReal.ofReal δ * ∫⁻ x, ENNReal.ofReal (energy (sphereGrad f x)) ∂πN n
def relaxedForm (Q : Field n → ℝ≥0∞) (f : Field n) : ℝ≥0∞ :=
  ⨅ u : {u : ℕ → Field n // (∀ k, ContDiff ℝ ∞ (u k)) ∧
      Tendsto (fun k => eLpNorm (u k - f) 2 (πN n)) atTop (𝓝 0)},
    liminf (fun k => Q (u.val k)) atTop
def strongCompact (S : ℝ → Flow n) (P : Flow n) : Prop :=
  ∀ f : Field n, MemLp f 2 (πN n) → ∀ T : ℝ, 0 < T →
    Tendsto (fun ε => ⨆ t : Icc (0:ℝ) T,
      eLpNorm (S ε t.val f - P t.val f) 2 (πN n)) (𝓝[>] (0:ℝ)) (𝓝 0)
def radial (φ : ℝ → ℝ) (x : Gas n) : ℝ := (∑ i, φ (‖x i‖^2)) / Count n
def pairQ (γ ε : ℝ) (φ : ℝ → ℝ) (v w : V) : ℝ :=
  4 * (‖v-w‖^2 + ε)^(γ/2) *
    ((deriv (deriv φ) (‖v‖^2) + deriv (deriv φ) (‖w‖^2)) * ‖cross v w‖^2 -
    (deriv φ (‖v‖^2) - deriv φ (‖w‖^2)) * (‖v‖^2 - ‖w‖^2))
def drift (γ ε : ℝ) (φ : ℝ → ℝ) (x : Gas n) : ℝ :=
  (∑ i, ∑ j, pairQ γ ε φ (x i) (x j)) / (2 * Count n * (Count n - 1))
def hasGenerator (S : Flow n) (f g : Field n) : Prop :=
  MemLp f 2 (πN n) ∧ MemLp g 2 (πN n) ∧
    Tendsto (fun t : ℝ => eLpNorm (t⁻¹ • (S t f - f) - g) 2 (πN n)) (𝓝[>] 0) (𝓝 0)
def regularLimits (γ : ℝ) (S : Flow n) : Prop :=
  ∃ P : ℝ → Flow n, (∀ ε ∈ Ioc (0:ℝ) 1,
    Generated (regularForm γ ε) (P ε) ∧
    ∃ R : ℝ → Flow n, (∀ δ ∈ Ioc (0:ℝ) 1,
      Generated (relaxedForm (ellipticCore γ ε δ)) (R δ)) ∧
      strongCompact R (P ε)) ∧ strongCompact P S
def monotoneLimit (n : ℕ) (γ : ℝ) : Prop :=
  (∀ f : Field n, ContDiff ℝ ∞ f → form γ f ≠ ⊤) ∧
  (∀ f : Field n, MemLp f 2 (πN n) →
    AntitoneOn (fun ε => regularForm γ ε f) (Ioc 0 1) ∧
    form γ f = ⨆ ε : Ioc (0:ℝ) 1, regularForm γ ε.val f)
def radialLimit (γ : ℝ) (S : Flow n) : Prop :=
  ∀ φ : ℝ → ℝ, ContDiff ℝ 2 φ →
    hasGenerator S (radial φ) (drift γ 0 φ) ∧
    Tendsto (fun ε => eLpNorm (drift (n := n) γ ε φ - drift γ 0 φ) 2 (πN n))
      (𝓝[>] (0:ℝ)) (𝓝 0)
def SemigroupResult (γ : ℝ) : Prop :=
  EvolutionLaw γ ∧ ∀ n : ℕ, 1 ≤ n → monotoneLimit n γ ∧
    (∃ S : Flow n, Canonical γ S ∧ regularLimits γ S) ∧
    (∀ S : Flow n, Canonical γ S → radialLimit γ S)
def GaussianDrift (γ : ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ ε ∈ Ioc (0:ℝ) 1, ∀ x ∈ shell n,
    let bound := 1 - aStar / (10*Count n) *
      ∑ i, if 1 / (2*aStar) ≤ ‖x i‖^2 then ‖x i‖^(2+γ) * exp (aStar*‖x i‖^2) else 0
    drift γ ε (fun s => exp (aStar*s)) x ≤ bound ∧
      bound ≤ 2 - aStar / 10 * expWeight 2 aStar x
def objective (Q : Field n → ℝ≥0∞) (t : ℝ) (f u : Field n) :=
  eLpNorm (u-f) 2 (πN n) ^ 2 + ENNReal.ofReal t * Q u
def Resolves (Q : Field n → ℝ≥0∞) (t : ℝ) (f u : Field n) : Prop :=
  MemLp u 2 (πN n) ∧ objective Q t f u ≠ ⊤ ∧
  ∀ v, MemLp v 2 (πN n) →
    objective Q t f u + eLpNorm (v-u) 2 (πN n)^2 ≤ objective Q t f v
def hasResolvents (Q : Field n → ℝ≥0∞) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ f, MemLp f 2 (πN n) → ∃ u, Resolves Q t f u
def increment (S : Flow n) (t : ℝ) (f g : Field n) :=
  ∫ x, (f x - S t f x) * g x ∂πN n
def ReversiblePair (S : Flow n) (t : ℝ) : Prop :=
  ∃ J : Measure (Gas n × Gas n),
    MeasurePreserving Prod.fst J (πN n) ∧ MeasurePreserving Prod.snd J (πN n) ∧
    ∀ f g : Field n, MemLp f 2 (πN n) → MemLp g 2 (πN n) →
      Integrable (fun z => (f z.1 - f z.2) * (g z.1 - g z.2)) J ∧
      (∫ z, (f z.1 - f z.2) * (g z.1 - g z.2) ∂J) = 2 * increment S t f g
structure MarkovTheory : Prop where
  pair : ∀ {m} {Q : Field m → ℝ≥0∞} {S : Flow m}, Generated Q S →
    ∀ t, 0 < t → ReversiblePair S t
  differentiable : ∀ {m} {Q : Field m → ℝ≥0∞} {S : Flow m}, Generated Q S →
    ∀ f g, MemLp f 2 (πN m) → MemLp g 2 (πN m) → ∀ t : ℝ, 0 < t →
      DifferentiableAt ℝ (fun s => ∫ x, S s f x * g x ∂πN m) t
  form_limit : ∀ {m} {Q : Field m → ℝ≥0∞} {S : Flow m}, Generated Q S →
    ∀ f, MemLp f 2 (πN m) →
      Tendsto (fun t => ENNReal.ofReal (increment S t f f / t)) (𝓝[>] (0:ℝ)) (𝓝 (Q f))
  resolvent : ∀ {m} {Q : Field m → ℝ≥0∞} {S : Flow m}, Generated Q S → hasResolvents Q
def MaxwellRate (C : ℝ) : Prop :=
  ∀ (m : ℕ), 4 ≤ m → ∀ F : Path m, evolves 0 F →
    Density (πN m) (F 0) → FiniteH (πN m) (F 0) →
    ∀ t, 0 ≤ t → h (πN m) (F t) ≤ exp (-(C⁻¹ * t)) * h (πN m) (F 0)
def ModeratePower (γ k : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ), 4 ≤ m → ∀ F : Path m, evolves γ F → Good (F 0) →
    ∀ t, 0 ≤ t →
      (∀ K : ℝ, 0 ≤ K → Capped (πN m) (F 0) K →
        h (πN m) (F t) ≤ C * (1+K) * (moment (πN m) (F 0) k + 1) *
          (1+t)^(-((2*k-2-|γ|)/|γ|))) ∧
      h (πN m) (F t) ≤ C * (totalPower (F 0) k + 1) * (1+t)^(-((2*k-2-|γ|)/|γ|))
def ModerateExp (γ : ℝ) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (m : ℕ), 4 ≤ m → ∀ F : Path m, evolves γ F →
    Good (F 0) → ∀ t, 0 ≤ t →
      (∀ K : ℝ, 0 ≤ K → Capped (πN m) (F 0) K →
        h (πN m) (F t) ≤ C * (1+K) * expMoment (F 0) 2 aStar *
          exp (-(c*t^(2/(2+|γ|))))) ∧
      h (πN m) (F t) ≤ C * totalExp (F 0) 2 aStar * exp (-(c*t^(2/(2+|γ|))))
def SoftPower (γ k r : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ), 4 ≤ m → ∀ F : Path m, evolves γ F →
    Density (πN m) (F 0) → Symmetric (πN m) (F 0) → ∀ K : ℝ, 0 ≤ K →
    Capped (πN m) (F 0) K → ∀ t, 0 ≤ t →
      h (πN m) (F t) ≤ C * (1+K) * (moment (πN m) (F 0) k + h (πN m) (F 0) + 1) *
        (1+t)^(-r)
namespace Peel
variable {A : Finset (Idx n)} {k : ℕ}
structure Frame (A : Finset (Idx n)) (k : ℕ) where
  inc : Idx k ↪ Idx n
  back : Idx n → Idx k
  outside : ∀ i, inc i ∉ A
  left : ∀ i, back (inc i) = i
  right : ∀ j, j ∉ A → inc (back j) = j
  size : k + 2 + A.card = n + 2
abbrev Data (A : Finset (Idx n)) := ↥A → V
def observed (a : Data A) := ∑ i, ‖a i‖ ^ 2
def offset (k : ℕ) (a : Data A) := -((Count k)⁻¹ • ∑ i, a i)
def used (k : ℕ) (a : Data A) := observed a + ‖∑ i, a i‖ ^ 2 / Count k
def variance (k : ℕ) (a : Data A) := (3 * Count n - used k a) / (3 * Count k)
def fill (r : Frame A k) (a : Data A) (y : Gas k) : Gas n :=
  fun i => if h : i ∈ A then a ⟨i,h⟩ else offset k a + √(variance k a) • y (r.back i)
def avg (r : Frame A k) (g : Gas n → ℝ) (a : Data A) :=
  ∫ y, g (fill r a y) ∂πN k
def dim (n : ℕ) := 3 * (Count n - 1)
def base (N M m : ℝ) :=
  log (Real.Gamma (3 * (N - 1) / 2)) - log (Real.Gamma ((3 * (N - 1) - m) / 2)) -
    m / 2 * log (π * (3 * N)) + 3 / 2 * log (N / M)
def logRef (k : ℕ) (a : Data A) :=
  base (Count n) (Count k) (3 * A.card) +
    (dim n - 3 * A.card - 2) / 2 * log (1 - used k a / (3 * Count n))
def reference (k : ℕ) (a : Data A) :=
  if used k a < 3 * Count n then exp (logRef k a) else 0
structure Polar (r : Frame A k) (ν : Measure (Data A)) : Prop where
  probability : IsProbabilityMeasure ν
  law : ν = volume.withDensity (fun a => ENNReal.ofReal (reference k a))
  formula : ∀ g : Gas n → ℝ, Measurable g → Integrable g (πN n) →
    Integrable (avg r g) ν ∧ (∫ v, g v ∂πN n) = ∫ a, avg r g a ∂ν
def ProjectionLaw : Prop :=
  ∀ {n k : ℕ} {A : Finset (Idx n)}, 2 ≤ k → ∀ r : Frame A k, ∃ ν, Polar r ν
end Peel
def maxwellian (v : V) : ℝ := (2*π)^(-(3/2:ℝ)) * exp (-(‖v‖^2 / 2))
def relativeH (f : V → ℝ) : ℝ :=
  ∫ v, f v * log (f v / maxwellian v)
structure Normalized (f : V → ℝ) : Prop where
  density : Density volume f
  firstIntegrable : Integrable (fun v => f v • v)
  momentum : (∫ v, f v • v) = 0
  energy : (∫ v, ‖v‖^2 * f v) = 3
  finite : Integrable (fun v => f v * log (f v / maxwellian v))
def nlTail (f : V → ℝ) (L : ℝ) : ℝ :=
  ∫ v in {z : V | L < ‖z‖^2}, ‖v‖^2 * f v
def nlMoment (f : V → ℝ) (l : ℝ) : ℝ := ∫ v, ‖v‖^l * f v
def nlExp (f : V → ℝ) (β a : ℝ) : ℝ := ∫ v, exp (a * ‖v‖^β) * f v
def finiteMoment (f : V → ℝ) (l : ℝ) : Prop := Integrable (fun v => ‖v‖^l * f v)
def finiteExp (f : V → ℝ) (β a : ℝ) : Prop :=
  Integrable (fun v => exp (a * ‖v‖^β) * f v)
def WeakRoot (f : V → ℝ) (g : V → V) : Prop :=
  (∀ R : ℝ, MemLp (fun v => √(f v)) 2 (volume.restrict (Metric.ball (0 : V) R))) ∧
  (∀ R : ℝ, MemLp g 2 (volume.restrict (Metric.ball (0 : V) R))) ∧
  ∀ (φ : V → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ j : Fin 3,
    (∫ v, √(f v) * fderiv ℝ φ v (EuclideanSpace.single j 1)) =
      -(∫ v, φ v * g v j)
def nlCost (γ : ℝ) (f : V → ℝ) (g : V → V) : ℝ≥0∞ :=
  2 * ∫⁻ z : V × V, pairWeight γ (z.1 - z.2) *
    ENNReal.ofReal (‖cross (z.1 - z.2) (√(f z.2) • g z.1 - √(f z.1) • g z.2)‖^2)
    ∂(volume.prod volume)
def nlD (γ : ℝ) (f : V → ℝ) : ℝ≥0∞ :=
  ⨅ g : {w : V → V // WeakRoot f w}, nlCost γ f g.val
def nlLinear (γ C : ℝ) : Prop :=
  ∀ f : V → ℝ, Normalized f → ∀ d : ℝ, 0 ≤ d → nlD γ f ≤ ENNReal.ofReal d →
    ∀ L : ℝ, 48 ≤ L → nlTail f (L/6) < 1/4 →
      relativeH f ≤ C * L^(|γ|/2) * d + C * nlTail f (L/42)
def StaticNL (γ : ℝ) : Prop :=
  ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ nlLinear γ C ∧
  (∀ k : ℝ, 1 < k → ∃ ck : ℝ, 0 < ck ∧ ∀ f : V → ℝ, Normalized f →
    finiteMoment f (2*k) →
    ENNReal.ofReal (ck * relativeH f * (min 1 (relativeH f))^(|γ|/(2*(k-1))) /
      nlMoment f (2*k)^(|γ|/(2*(k-1)))) ≤ nlD γ f) ∧
  (∀ β a : ℝ, 0 < β → β ≤ 2 → 0 < a → ∃ B : ℝ, 1 ≤ B ∧
    ∀ f : V → ℝ, Normalized f → finiteExp f β a → 0 < relativeH f →
    ENNReal.ofReal (c * relativeH f /
      (1+2/a*log (B * nlExp f β a / min 1 (relativeH f)))^(|γ|/β)) ≤ nlD γ f)
def NLcurve (γ : ℝ) (f : ℝ → V → ℝ) : Prop :=
  (∀ t, 0 ≤ t → Normalized (f t)) ∧
  ∀ s t : ℝ, 0 ≤ s → s < t →
    ENNReal.ofReal (relativeH (f t)) + (∫⁻ r in Ioc s t, nlD γ (f r))
      ≤ ENNReal.ofReal (relativeH (f s))
def AlgebraicNL (γ l r : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ f, NLcurve γ f → ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
    (∀ s, 0 ≤ s → finiteMoment (f s) l ∧ nlMoment (f s) l ≤ A+B*s) →
    ∀ t, 0 ≤ t → relativeH (f t) ≤ C * (1+relativeH (f 0)) * (A+B+1) * (1+t)^(-r)
def UniformNL (γ l : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ f, NLcurve γ f → ∀ A : ℝ, 0 ≤ A →
    (∀ s, 0 ≤ s → finiteMoment (f s) l ∧ nlMoment (f s) l ≤ A) →
    ∀ t, 0 ≤ t → relativeH (f t) ≤ C * (1+relativeH (f 0)) * (A+1) *
      (1+t)^(-((l-2)/|γ|))
def StretchedNL (γ a β r : ℝ) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ f, NLcurve γ f → ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
    (∀ s, 0 ≤ s → finiteExp (f s) β a ∧ nlExp (f s) β a ≤ A+B*s) →
    ∀ t, 0 ≤ t → relativeH (f t) ≤ C * (1+relativeH (f 0)) * (A+B+1) *
      exp (-(c * (1+t)^r))
def ClusterFamily (α k C : ℝ) : Prop :=
  ∃ c R₀ : ℝ, 0 < c ∧ 0 < R₀ ∧
    ∀ R : ℝ, R₀ ≤ R → ∀ n : ℕ, 64 * R^2 ≤ Count n →
      ∃ F : Field n, ContDiff ℝ ∞ F ∧ (∀ x ∈ shell n, 0 < F x) ∧
        Good F ∧ (∀ x, F x ≤ exp (Count n)) ∧ h (πN n) F ≤ 1 ∧
        moment (πN n) F k ≤ C ∧ production (-2-α) F ≤ ENNReal.ofReal C ∧
        (∃ S : Flow n, Canonical (-2-α) S) ∧
        ∀ S : Flow n, Canonical (-2-α) S →
          let J := ∫ x, F x * drift (-2-α) 0 (fun s => s^k) x ∂πN n
          hasGenerator S (radial (fun s => s^k)) (drift (-2-α) 0 (fun s => s^k)) ∧
          HasDerivWithinAt (fun t => moment (πN n) (S t F) k) J (Ici 0) 0 ∧
          c * R^(2*α*(k-kStar α)/(2+α)) ≤ J
namespace Sharp
def FiniteSharp (γ : ℝ) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∃ F : Field n, ContDiff ℝ ∞ F ∧ (∀ x, 0 < F x) ∧ Good F ∧
      c ≤ h (πN n) F ∧ production γ F ≤ ENNReal.ofReal (C*(Count n)^(γ/2))
def MasterPower (γ β C : ℝ) : Prop :=
  ∀ m : ℕ, 4 ≤ m → ∀ L : ℝ, 48 ≤ L → ∀ F : Field m, Good F →
    entropy F ≤ ENNReal.ofReal (badEntropy F L) +
      ENNReal.ofReal (C * L ^ β) * production γ F +
      ENNReal.ofReal (C * tail F (L / 7))
end Sharp
namespace Bath
def NLPower (γ β C : ℝ) : Prop :=
  ∀ f : V → ℝ, Normalized f → ∀ d : ℝ, 0 ≤ d → nlD γ f ≤ ENNReal.ofReal d →
    ∀ L : ℝ, 48 ≤ L → nlTail f (L/6) < 1/4 →
      relativeH f ≤ C * L^β * d + C * nlTail f (L/42)
end Bath
namespace Peel
variable {A : Finset (Idx n)} {k : ℕ}
def projectionBound := exp (base 7 6 3) * 8
def blockConstant (B : ℝ) := 4000 + 7*B
def fastConstant (B : ℝ) := 21000000 * blockConstant B
def combinedConstant (C B : ℝ) := 648*C + 5 + fastConstant B
end Peel
def masterConstant (M C γ : ℝ) := M * (11/8:ℝ)^(|γ|/2) + C + 1
def masterBound (γ : ℝ) : ℝ :=
  masterConstant Cabs (Peel.combinedConstant Cabs Peel.projectionBound) γ
def Seven (C R : ℝ) : Prop :=
  ∀ F : Field 5, Density (πN 5) F → ∀ d : ℝ, 0 ≤ d → production 0 F ≤ ENNReal.ofReal d →
    7 * entropy F ≤ ENNReal.ofReal (C * log (1+d) + R)
def hotLaw (n : ℕ) (u : V) (T : ℝ) := (πN n).map (affine u T)
def graphFor (μ : Measure (Gas n)) (f : Field n) (g : Flux n) : Prop :=
  MemLp f 2 μ ∧ (∀ i j, MemLp (g i j) 2 μ) ∧
  ∃ u : ℕ → Field n, (∀ k, ContDiff ℝ ∞ (u k)) ∧
    Tendsto (fun k => eLpNorm (u k - f) 2 μ) atTop (𝓝 0) ∧
    ∀ i j, Tendsto (fun k => eLpNorm (rotation (u k) i j - g i j) 2 μ) atTop (𝓝 0)
def zeroCost (μ : Measure (Gas n)) (g : Flux n) : ℝ≥0∞ :=
  ENNReal.ofReal (2/(Count n*(Count n-1))) *
    ∑ i, ∑ j, ∫⁻ x, ENNReal.ofReal (‖g i j x‖ ^ 2) ∂μ
def zeroProduction (μ : Measure (Gas n)) (F : Field n) : ℝ≥0∞ :=
  ⨅ g : {G : Flux n // graphFor μ (fun x => √(F x)) G}, zeroCost μ g.val
def hotEntropy (μ : Measure (Gas n)) (F : Field n) : ℝ≥0∞ := by
  classical
  exact if FiniteH μ F then ENNReal.ofReal (h μ F) else ⊤
def lscForm (Q : Field n → ℝ≥0∞) : Prop :=
  ∀ f : ℕ → Field n, ∀ g : Field n,
    (∀ k, MemLp (f k) 2 (πN n)) → MemLp g 2 (πN n) →
    Tendsto (fun k => eLpNorm (f k - g) 2 (πN n)) atTop (𝓝 0) →
      Q g ≤ liminf (fun k => Q (f k)) atTop
namespace ClosureForm
def SmoothMarkov (Q : Field n → ℝ≥0∞) : Prop :=
  ∀ f, MemLp f 2 (πN n) → ∀ T : ℝ → ℝ, ContDiff ℝ ∞ T →
    T 0 = 0 → LipschitzWith 1 T → MemLp (T ∘ f) 2 (πN n) → Q (T ∘ f) ≤ Q f
def FormRepresentation : Prop :=
  ∀ (n : ℕ) (Q : Field n → ℝ≥0∞), lscForm Q →
    Q (fun _ => 1) = 0 →
    (∀ f, MemLp f 2 (πN n) → ∀ a : ℝ, Q (a • f) = ENNReal.ofReal (a^2) * Q f) →
    (∀ f g, MemLp f 2 (πN n) → MemLp g 2 (πN n) →
      Q (f+g) + Q (f-g) = 2 * Q f + 2 * Q g) →
    SmoothMarkov Q → (∀ f, ContDiff ℝ ∞ f → Q f ≠ ⊤) →
    ∃ S : Flow n, Generated Q S
end ClosureForm
structure DirichletEnergy {n : ℕ} (Q : Field n → ℝ≥0∞) : Prop where
  lower : lscForm Q
  constants : Q (fun _ => 1) = 0
  scale : ∀ f, MemLp f 2 (πN n) → ∀ a : ℝ, Q (a • f) = ENNReal.ofReal (a^2) * Q f
  parallelogram : ∀ f g, MemLp f 2 (πN n) → MemLp g 2 (πN n) →
    Q (f+g) + Q (f-g) = 2 * Q f + 2 * Q g
  markov : ∀ f, MemLp f 2 (πN n) → ∀ T : ℝ → ℝ, T 0 = 0 → LipschitzWith 1 T →
    MemLp (T ∘ f) 2 (πN n) → Q (T ∘ f) ≤ Q f
namespace UnitSphere
def prob := (πN 5).map (fun x => (√(21:ℝ))⁻¹ • x)
def projected (x w : Gas 5) : Gas 5 :=
  fun i => center w i - (∑ r, inner ℝ (x r) (w r)) • x i
def cost (g : Field 5) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (energy (projected x (grad g x))) ∂prob
def Sobolev : Prop :=
  ∀ g : Field 5, ContDiff ℝ ∞ g → ∀ D : ℝ, 0 ≤ D → cost g ≤ ENNReal.ofReal D →
    (∫ x, ((g x)^2)^((17:ℝ)/15) ∂prob) ≤
      ((∫ x, (g x)^2 ∂prob) + 4/(17*15)*D)^((17:ℝ)/15)
end UnitSphere
def extendedH (f : V → ℝ) : ℝ≥0∞ := by
  classical
  exact if Integrable (fun v => f v * log (f v / maxwellian v))
    then ENNReal.ofReal (relativeH f) else ⊤
def InitialDissipation (γ : ℝ) (f : ℝ → V → ℝ) : Prop :=
  (∀ t, 0 ≤ t → Density volume (f t) ∧ Integrable (fun v => f t v • v) ∧
    (∫ v, f t v • v) = 0 ∧ (∫ v, ‖v‖^2 * f t v) = 3) ∧
  extendedH (f 0) ≠ ⊤ ∧
  ∀ s t : ℝ, 0 ≤ s → s < t →
    extendedH (f t) + (∫⁻ r in Ioc s t, nlD γ (f r)) ≤ extendedH (f s)

/- Velocities are in three dimensions. The standard shell has zero total momentum and
sum of squared speeds 3N. The particle number is N = n + 2. The energy variable in
the cutoffs is squared speed. The entropy h is per particle. A velocity moment with
index k integrates speed to the power 2k, a shifted moment integrates (1 + squared
speed)^k, and the exponential moment uses exp(a times speed to the power β).
Finite-system propagation and decay concern the canonical evolution for t ≥ 0.
In the nonlinear problem the second moment is three and the entropy is relative
to the standard Gaussian. Parameter restrictions in the statements are hypotheses. -/

/-- Theorem 2.1 and Corollary 3.1. For N ≥ 6 the Maxwell bound holds on every translated
shell of positive temperature for every probability density. The last clause covers γ ≤ 0
on the standard shell for N ≥ 6. Background hypotheses are
RoundBakryEmery, RowBakryEmery, RowPoincare,
RowSobolev. -/
theorem maxwell_shells
    (be : RoundBakryEmery)
    (ber : RowBakryEmery) (pcr : RowPoincare) (sob : RowSobolev) :
    0 < Cabs ∧ MaxwellLSI Cabs ∧
      (∀ n : ℕ, 4 ≤ n → ∀ (u : V) (T : ℝ), 0 < T → ∀ F : Field n,
        Density (hotLaw n u T) F →
        hotEntropy (hotLaw n u T) F ≤ ENNReal.ofReal Cabs * zeroProduction (hotLaw n u T) F) ∧
      ∀ γ : ℝ, γ ≤ 0 → Unconditional Cabs γ := by
  sorry

/-- Proposition 3.2 for −4 ≤ γ ≤ 0. Master assumes N ≥ 6, a symmetric probability density
of finite entropy and L ≥ 48. Background hypotheses are RoundBakryEmery, RowBakryEmery,
RowPoincare, RowSobolev, UnitSphere.Sobolev, RowPowerSobolev,
Peel.ProjectionLaw. -/
theorem master_static
    (be : RoundBakryEmery)
    (ber : RowBakryEmery) (pcr : RowPoincare) (sob : RowSobolev)
    (s7 : UnitSphere.Sobolev) (rows : RowPowerSobolev)
    (proj : Peel.ProjectionLaw)
    {γ : ℝ} (hγ : -4 ≤ γ) (hg : γ ≤ 0) : Master γ (masterBound γ) := by
  sorry

/-- Theorem 3.3 for −4 ≤ γ ≤ 0. StaticN uses N ≥ 6, symmetric probability densities
of finite entropy and a finite production bound d ≥ 0, with capped and weighted alternatives. Cutoffs have L ≥ 48, polynomial estimates use k > 1,
and exponential estimates have 0 < β ≤ 2 and a > 0. The cap is exp(KN) almost everywhere, K ≥ 0.
The optimized logarithmic estimates use positive entropy. Background hypotheses are
RoundBakryEmery, RowBakryEmery, RowPoincare, RowSobolev, UnitSphere.Sobolev,
RowPowerSobolev,
Peel.ProjectionLaw. -/
theorem uniform_static
    (be : RoundBakryEmery)
    (ber : RowBakryEmery) (pcr : RowPoincare) (sob : RowSobolev)
    (s7 : UnitSphere.Sobolev) (rows : RowPowerSobolev)
    (proj : Peel.ProjectionLaw)
    {γ : ℝ} (hγ : -4 ≤ γ) (hg : γ ≤ 0) : StaticN γ := by
  sorry

/-- Theorem 5.4. The stretched exponential rate uses β = 2 and a = 1/2000 for −2 ≤ γ ≤ 0. The power rate assumes
−2 ≤ γ < 0 and k > 1 + abs(γ)/2. Both use N ≥ 6 and symmetric initial probability
densities with finite entropy. Each rate has a weighted version and a version assuming
the initial density is bounded by exp(KN) almost everywhere for K ≥ 0. Background
hypotheses are RoundBakryEmery, RowBakryEmery, RowPoincare, RowSobolev,
UnitSphere.Sobolev, RowPowerSobolev, Peel.ProjectionLaw, ClosureForm.FormRepresentation,
MarkovTheory. -/
theorem moderate_landau_rates
    (be : RoundBakryEmery)
    (ber : RowBakryEmery) (pcr : RowPoincare) (sob : RowSobolev)
    (s7 : UnitSphere.Sobolev) (rows : RowPowerSobolev)
    (proj : Peel.ProjectionLaw)
    (fr : ClosureForm.FormRepresentation) (theory : MarkovTheory)
    {γ : ℝ} (hγ : -2 ≤ γ) (hg : γ ≤ 0) :
    ModerateExp γ ∧ (γ < 0 → ∀ k, 1+|γ|/2 < k → ModeratePower γ k) := by
  sorry

/-- Theorem 5.3. Exponential relaxation at γ = 0 on the standard shell for N ≥ 6 and initial
probability densities of finite entropy. Background hypotheses are RoundBakryEmery,
RowBakryEmery, RowPoincare, RowSobolev, ClosureForm.FormRepresentation,
MarkovTheory. -/
theorem maxwell_relaxation
    (be : RoundBakryEmery)
    (ber : RowBakryEmery) (pcr : RowPoincare) (sob : RowSobolev)
    (fr : ClosureForm.FormRepresentation) (theory : MarkovTheory) :
    MaxwellRate Cabs ∧ ∀ n : ℕ, 4 ≤ n → ∃ S : Flow n, Canonical 0 S ∧
      ∀ f, Density (πN n) f → FiniteH (πN n) f →
      ∀ t, 0 ≤ t → h (πN n) (S t f) ≤ exp (-(Cabs⁻¹*t)) * h (πN n) f := by
  sorry

/-- Theorem 5.5 for γ = −2−α with 0 < α ≤ 1 and 1 + abs(γ)/2 < k ≤ kLinear α. SoftPower uses
N ≥ 6 and symmetric initial probability densities bounded by exp(KN) almost everywhere
for K ≥ 0. Background hypotheses are
RoundBakryEmery, RowBakryEmery, RowPoincare, RowSobolev, UnitSphere.Sobolev,
RowPowerSobolev, Peel.ProjectionLaw, ClosureForm.FormRepresentation,
MarkovTheory. -/
theorem very_soft_relaxation
    (be : RoundBakryEmery)
    (ber : RowBakryEmery) (pcr : RowPoincare) (sob : RowSobolev)
    (s7 : UnitSphere.Sobolev) (rows : RowPowerSobolev)
    (proj : Peel.ProjectionLaw)
    (fr : ClosureForm.FormRepresentation) (theory : MarkovTheory)
    {α : ℝ} (ha : 0 < α) (ha' : α ≤ 1) :
    (∀ k, 1 + |(-2-α)|/2 < k → k ≤ kLinear α →
      SoftPower (-2-α) k ((2*k-2-|(-2-α)|)/|(-2-α)|)) ∧
    SoftPower (-2-α) (kLinear α) ((4-2*α)/(α*(2+α))) := by
  sorry

/-- Theorem 5.5 at γ = −3, with 5 < 2k ≤ 7, including the exponent 2/3. SoftPower uses
N ≥ 6 and symmetric initial probability densities bounded by exp(KN) almost everywhere
for K ≥ 0. Background hypotheses are RoundBakryEmery,
RowBakryEmery, RowPoincare, RowSobolev, UnitSphere.Sobolev, RowPowerSobolev,
Peel.ProjectionLaw, ClosureForm.FormRepresentation,
MarkovTheory. -/
theorem coulomb_relaxation
    (be : RoundBakryEmery)
    (ber : RowBakryEmery) (pcr : RowPoincare) (sob : RowSobolev)
    (s7 : UnitSphere.Sobolev) (rows : RowPowerSobolev)
    (proj : Peel.ProjectionLaw)
    (fr : ClosureForm.FormRepresentation) (theory : MarkovTheory) :
    (∀ k : ℝ, 5 < 2*k → 2*k ≤ 7 → SoftPower (-3) k ((2*k-5)/3)) ∧
    SoftPower (-3) (7/2) (2/3) := by
  sorry

/-- Proposition 4.2(b) and Proposition 4.4. For N ≥ 4 and γ = −2−α, 0 < α ≤ 1, shifted
moments have linear growth for 2 ≤ k ≤ kLinear α and the higher bound for kLinear α < k ≤
kStar α. Both use symmetric initial probability densities of finite entropy. Background hypotheses are
ClosureForm.FormRepresentation,
MarkovTheory. -/
theorem soft_moment_bounds (fr : ClosureForm.FormRepresentation) (theory : MarkovTheory)
    {α : ℝ} (ha : 0 < α) (ha' : α ≤ 1) :
    (∀ k : ℝ, 2 ≤ k → k ≤ kLinear α → VerySoftMoment (-2-α) k) ∧
    (∀ k : ℝ, kLinear α < k → k ≤ kStar α → CriticalMoment α k) := by
  sorry

/-- Proposition 4.5. For each k > 5 and 0 < α ≤ 1 with k > kStar α, the initial right
derivative of the moment of order 2k grows without bound as R tends to infinity, for R ≥ R₀ > 0 and N ≥ 64R². The upper bound on the
initial moment and production is independent of α. Background hypotheses are
Peel.ProjectionLaw, ClosureForm.FormRepresentation,
MarkovTheory. -/
theorem pancake_uniform (proj : Peel.ProjectionLaw) (fr : ClosureForm.FormRepresentation)
    (theory : MarkovTheory)
    {k : ℝ} (hk : 5 < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ α : ℝ, 0 < α → α ≤ 1 → kStar α < k →
      ClusterFamily α k C ∧ Tendsto (fun R : ℝ => R^(2*α*(k-kStar α)/(2+α))) atTop atTop := by
  sorry
namespace Sharp

/-- Remark 3.5(a,b). For γ ≤ 0, smooth positive symmetric densities exclude powers
below abs(γ)/2 for either N or L in the stated uniform inequalities. Background hypotheses are
Peel.ProjectionLaw. -/
theorem finite_optimal (proj : Peel.ProjectionLaw) (hg : γ ≤ 0) :
    FiniteSharp γ ∧ ∀ β C : ℝ, β < |γ|/2 → 0 < C →
      ¬ MasterPower γ β C ∧
      ¬ (∀ m : ℕ, 4 ≤ m → ∀ F : Field m, Good F →
        entropy F ≤ ENNReal.ofReal (C*(Count m)^β) * production γ F) := by
  sorry
end Sharp
namespace Bath

/-- Remark 3.5(b). For −3 ≤ γ ≤ 0 no positive uniform coefficient permits a cutoff
power below abs(γ)/2 in NLPower. -/
theorem nonlinear_optimal (hγ : -3 ≤ γ) (hg : γ ≤ 0) :
    ∀ β C : ℝ, β < |γ|/2 → 0 < C → ¬ NLPower γ β C := by
  sorry
end Bath

/-- Propositions 4.2(b) and 4.4. The unshifted seventh and tenth moment estimates at γ = −3
hold for symmetric initial probability densities of finite entropy, for N ≥ 4. Background hypotheses are
ClosureForm.FormRepresentation,
MarkovTheory. -/
theorem coulomb_endpoints (fr : ClosureForm.FormRepresentation) (theory : MarkovTheory) :
    (∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ), 2 ≤ m → ∀ F : Path m, evolves (-3) F → Good (F 0) →
      ∀ t, 0 ≤ t → moment (πN m) (F t) (7/2) ≤
        (2:ℝ)^(7/2:ℝ) * (moment (πN m) (F 0) (7/2) + 1) +
        C * (1+h (πN m) (F 0)) * t) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ), 2 ≤ m → ∀ F : Path m, evolves (-3) F → Good (F 0) →
      ∀ t, 0 ≤ t → moment (πN m) (F t) 5 ≤ 32 * (moment (πN m) (F 0) 5 + 1) +
        C * (t + h (πN m) (F 0) * t^2)) := by
  sorry

/-- Proposition 4.2(a) and Proposition 4.3. For −2 ≤ γ ≤ 0 and N ≥ 4, propagation uses
symmetric initial probability densities of finite entropy. Polynomial bounds require
k > 1, with improved coefficients for k ≥ 2. The Gaussian parameter is 1/2000.
The drift on the standard shell and the generator for the regularized semigroup use
0 < ε ≤ 1. Background hypotheses are ClosureForm.FormRepresentation,
MarkovTheory. -/
theorem moderate_propagation (fr : ClosureForm.FormRepresentation) (theory : MarkovTheory)
    {γ : ℝ} (hγ : -2 ≤ γ) (hg : γ ≤ 0) :
    (∀ k, 1 < k → ModerateMoment γ k) ∧ GaussianDrift γ ∧ GaussianMoment γ ∧
      ∀ n : ℕ, 2 ≤ n → ∀ ε ∈ Ioc (0:ℝ) 1, ∀ P : Flow n,
        Generated (regularForm γ ε) P →
        hasGenerator P (radial (fun s => exp (aStar*s)))
          (drift γ ε (fun s => exp (aStar*s))) := by
  sorry

/-- Lemma 4.1. For N ≥ 3 and −3 ≤ γ ≤ 0, a closed form with dense domain in L²,
existence, both strong L² limits locally uniformly in time (regularization parameters
in (0,1]) and conservation of the signed integral for integrable data. The radial
generator formulas apply to C² profiles for the generated flows before (ε > 0) and
after the limit. C² profiles on [0,∞) have a C² extension preserving both one-sided
derivatives at zero. Entropy dissipation and time measurability of production
are asserted for probability densities of finite initial entropy. Background hypotheses are ClosureForm.FormRepresentation,
MarkovTheory. -/
theorem landau_flow (fr : ClosureForm.FormRepresentation) (theory : MarkovTheory)
    {γ : ℝ} (hγ : -3 ≤ γ) (hg : γ ≤ 0) :
    SemigroupResult γ ∧ ∀ n : ℕ, 1 ≤ n →
      DirichletEnergy (form (n := n) γ) ∧
      (∀ u : Field n, MemLp u 2 (πN n) → ∀ ε : ℝ≥0∞, 0 < ε →
        ∃ v : Field n, MemLp v 2 (πN n) ∧ form γ v ≠ ⊤ ∧ eLpNorm (v-u) 2 (πN n) < ε) ∧
      (∀ ε : ℝ, 0 < ε → ∀ P : Flow n, Generated (regularForm γ ε) P →
        ∀ φ : ℝ → ℝ, ContDiff ℝ 2 φ → hasGenerator P (radial φ) (drift γ ε φ)) ∧
      (∀ S : Flow n, Canonical γ S → regularLimits γ S ∧
        ∀ f : Field n, Integrable f (πN n) → ∀ t, 0 ≤ t →
          (Symmetric (πN n) f → Symmetric (πN n) (S t f)) ∧
          ((∫ x, S t f x ∂πN n) = ∫ x, f x ∂πN n)) ∧
      (∀ S : Flow n, Canonical γ S → ∀ F : Field n, Density (πN n) F → FiniteH (πN n) F →
        Measurable (fun t : ℝ => production γ (S (max t 0) F))) ∧
      (∀ φ : ℝ → ℝ, ContDiffOn ℝ 2 φ (Ici 0) →
        ∃ ψ : ℝ → ℝ, ContDiff ℝ 2 ψ ∧ EqOn ψ φ (Ici 0) ∧
          EqOn (deriv ψ) (derivWithin φ (Ici 0)) (Ici 0) ∧
          EqOn (deriv (deriv ψ)) (derivWithin (derivWithin φ (Ici 0)) (Ici 0)) (Ici 0)) ∧
      (∀ φ : ℝ → ℝ, ContDiff ℝ 2 φ → ∀ᵐ x ∂πN n, Tendsto (fun ε => drift γ ε φ x)
        (𝓝[>] (0:ℝ)) (𝓝 (drift γ 0 φ x))) := by
  sorry

/-- Lemma 2.7. For seven-particle probability densities use a finite upper bound d ≥ 0
on Maxwell production. For the rescaled estimates at internal energy e > 0 and arbitrary
mean, d bounds (2e)^(−abs(γ)/2) times Maxwell production. Background
hypotheses are UnitSphere.Sobolev,
RowPowerSobolev. -/
theorem seven_particle
    (s7 : UnitSphere.Sobolev) (rows : RowPowerSobolev) :
    Seven 39 1860 ∧
      (∀ (u : V) (F : Field 5) (e d γ : ℝ), 0 < e → 0 ≤ d →
        Density (hotLaw 5 u (e/21)) F →
        ENNReal.ofReal ((2*e)^(-(|γ|/2))) * zeroProduction (hotLaw 5 u (e/21)) F ≤ ENNReal.ofReal d →
        7 * hotEntropy (hotLaw 5 u (e/21)) F ≤ ENNReal.ofReal
          (39*d + |γ| * 39/2 * log (2*e+1) + 1860 + 39 * log 2)) ∧
      ∀ (F : Field 5), Density (πN 5) F → ∀ e d γ : ℝ, 0 < e → 0 ≤ d →
        ENNReal.ofReal ((2*e)^(-(|γ|/2))) * production 0 F ≤ ENNReal.ofReal d →
        7 * entropy F ≤ ENNReal.ofReal
          (39*d + |γ| * 39/2 * log (2*e+1) + 1860 + 39 * log 2) := by
  sorry

/-- Theorem 3.4 and Corollary 5.7. For −4 ≤ γ ≤ 0 the static inequality uses probability
densities with zero momentum, second moment three and finite entropy relative to the
standard Gaussian. The cutoff
estimate uses a finite production bound d ≥ 0, L ≥ 48 and nlTail f (L/6) < 1/4.
Polynomial optimization requires k > 1 and a finite moment of order 2k. Logarithmic
optimization requires 0 < β ≤ 2, a > 0, a finite corresponding exponential moment
and positive relative entropy. For −4 ≤ γ ≤ 0 and probability densities of zero momentum and second
moment three at every nonnegative time, all-interval dissipation propagates finite initial
relative entropy and makes it nonincreasing. The decay bounds for −4 ≤ γ < 0 also require the indicated moment
bounds throughout time. The linear moment bound uses order l > 2 + |γ|, the uniform bound l > 2.
The exponential weight has 0 < β ≤ 2 and a > 0. At γ = −3 the power comparison uses l > 5. Background
hypotheses are RoundBakryEmery, RowBakryEmery, RowPoincare, RowSobolev,
UnitSphere.Sobolev, RowPowerSobolev,
Peel.ProjectionLaw. -/
theorem continuum_results
    (be : RoundBakryEmery)
    (ber : RowBakryEmery) (pcr : RowPoincare) (sob : RowSobolev)
    (s7 : UnitSphere.Sobolev) (rows : RowPowerSobolev) (proj : Peel.ProjectionLaw)
    {γ : ℝ} (hγ : -4 ≤ γ) (hg : γ ≤ 0) :
    (∀ f, InitialDissipation γ f → NLcurve γ f ∧ AntitoneOn (fun t => extendedH (f t)) (Ici 0)) ∧
    StaticNL γ ∧
    (γ < 0 →
      (∀ l, 2+|γ| < l → AlgebraicNL γ l ((l-2-|γ|)/|γ|)) ∧
      (∀ l, 2 < l → UniformNL γ l) ∧
      (∀ β a, 0 < β → β ≤ 2 → 0 < a → StretchedNL γ a β (β/(β+|γ|)))) ∧
    (∀ l : ℝ, 5 < l → AlgebraicNL (-3) l ((l-5)/3) ∧
      (l-5)/3 - (2*l^2-25*l+57)/(9*(l-2)) = (l^2+4*l-27)/(9*(l-2)) ∧
      (2*l^2-25*l+57)/(9*(l-2)) < (l-5)/3) ∧
    (∀ β a, 0 < β → β ≤ 2 → 0 < a → StretchedNL (-3) a β (β/(3+β))) := by
  sorry
end Landau
