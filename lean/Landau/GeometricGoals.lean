-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Geometry

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

variable {n : ℕ}

/-- A smooth representative of the conditional expectation given the covariance. -/
def Marginal (f q : Field n) : Prop :=
  ContDiff ℝ ∞ q ∧ (∀ x ∈ shell n, ∀ y ∈ shell n, covariance x = covariance y → q x = q y) ∧
    ∀ B : Set (Matrix (Fin 3) (Fin 3) ℝ), MeasurableSet B →
      (∫ x in covariance ⁻¹' B, q x ∂πN n) = ∫ x in covariance ⁻¹' B, f x ∂πN n

/-- The three inequalities in Lemma 2.3 expressed on the original space. -/
def BaseEstimates : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    (∀ F : Field n, positiveSmooth F → ∃ q : Field n, Marginal F q ∧ positiveSmooth q ∧
      round (fun x => √(q x)) ≤ 2 * reduced (fun x => √(F x)) ∧
      entropy q ≤ ENNReal.ofReal (3*(Count n-1)/(3*Count n-5)) * production 0 F ∧
      ENNReal.ofReal (3*(Count n-1)/(3*Count n-5)) * production 0 F ≤ 3 * production 0 F) ∧
    (∀ f : Field n, ContDiff ℝ ∞ f → ∃ q : Field n, Marginal f q ∧
      ENNReal.ofReal (variance (πN n) q) ≤ ENNReal.ofReal (6*Count n/(3*Count n-4)) * reduced f ∧
      ENNReal.ofReal (6*Count n/(3*Count n-4)) * reduced f ≤ 3 * reduced f)

def Cutoff (δ : ℝ) (χ : ℝ → ℝ) : Prop :=
  0 < δ ∧ δ < 1/60 ∧ ContDiff ℝ ∞ χ ∧
  (∀ t ∈ Icc (0:ℝ) 1, χ t ∈ Icc 0 1 ∧ deriv χ t ∈ Icc (-12) 0) ∧
  (∀ t ∈ Icc (0:ℝ) δ, χ t = 1) ∧ (∀ t ∈ Icc (1/10:ℝ) 1, χ t = 0)

def singularMass (f : Field n) (χ : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (χ (collinearity x) * (f x)^2) /
    ENNReal.ofReal (collinearity x) ∂πN n

def Hardy : Prop :=
  ∀ δ χ, Cutoff δ χ → ∀ n : ℕ, 3 ≤ n → ∀ f : Field n, ContDiff ℝ ∞ f →
    singularMass f χ ≤ ENNReal.ofReal (36/Count n)*reduced f +
      ENNReal.ofReal (96/Count n) *
        ∫⁻ x in {v : Gas n | collinearity v ∈ Icc δ (1/10)}, ENNReal.ofReal (f x ^ 2) ∂πN n

def Gap : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ f : Field n, ContDiff ℝ ∞ f →
    ENNReal.ofReal (variance (πN n) f) ≤ 576 * reduced f

def collinearL2 (F : Field n) : ℝ≥0∞ :=
  ∫⁻ x in {v : Gas n | collinearity v < 1/100},
    ENNReal.ofReal ((√(F x)-1)^2) / ENNReal.ofReal (collinearity x) ∂πN n

def Collinear : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ F : Field n, positiveSmooth F →
    collinearL2 F ≤ ENNReal.ofReal ((36+192*576)/4) * production 0 F

end Landau
