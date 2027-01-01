-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Frame
public import Landau.ReducedIntegral

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

variable {n : ℕ}

def avg (K : Gas n → Measure (Gas n)) (f : Field n) : Field n :=
  fun x => ∫ y, f y ∂K x

def avgNN (K : Gas n → Measure (Gas n)) (f : Gas n → ℝ≥0∞) (x : Gas n) :=
  ∫⁻ y, f y ∂K x

/-- A disintegration by the empirical covariance. The regular fibers are written as
three successive normalized projections. -/
structure CovarianceLaw (n : ℕ) where
  K : Gas n → Measure (Gas n)
  prob : ∀ x, IsProbabilityMeasure (K x)
  integrable : ∀ x, ∀ f : Field n, Continuous f → Integrable f (K x)
  support : ∀ᵐ x ∂πN n, ∀ᵐ y ∂K x, y ∈ shell n ∧ collinearity y = collinearity x
  marginal : ∀ f : Field n, ContDiff ℝ ∞ f → Marginal f (avg K f)
  stationary : ∀ f : Gas n → ℝ≥0∞, Measurable f →
    Measurable (avgNN K f) ∧ (∫⁻ x, avgNN K f x ∂πN n) = ∫⁻ x, f x ∂πN n
  spectral : ∀ᵐ x ∂πN n, ∃ C : Spectrum, C.u = collinearity x ∧
    ∀ f : Gas n → ℝ≥0∞, Measurable f →
      (∫⁻ y, f y ∂K x) = three (fun u v w => f (assemble C u v w))

namespace CovarianceLaw

variable (P : CovarianceLaw n)

theorem mean {f : Field n} (hf : ContDiff ℝ ∞ f) :
    (∫ x, avg P.K f x ∂πN n) = ∫ x, f x ∂πN n := by
  simpa using (P.marginal f hf).2.2 univ MeasurableSet.univ

theorem preserve_positive {F : Field n} (hf : positiveSmooth F) :
    positiveSmooth (avg P.K F) := by
  have hc := (P.marginal F hf.1).1
  have hp (x : Gas n) : 0 < avg P.K F x := by
    have := P.prob x
    have hi : Integrable F (P.K x) := by
      exact (P.integrable x F hf.1.continuous)
    apply (integral_pos_iff_support_of_nonneg (fun x => (hf.2.1 x).le) hi).mpr
    have hu : Function.support F = univ :=
      eq_univ_of_forall fun y => (hf.2.1 y).ne'
    rw [hu, measure_univ]
    norm_num
  exact ⟨hc,hp,hc.continuous.measurable,Eventually.of_forall fun x => (hp x).le,
    (P.mean hf.1).trans hf.2.2.mass⟩

end CovarianceLaw

end Landau
