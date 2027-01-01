-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.CovarianceLaw

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
variable {n : ℕ}

namespace CovarianceLaw

/-- Integrate a fiber estimate against the covariance law. The two terms to the
right of the marginal will be a multiple of the energy and a collinear error. -/
theorem compare (P : CovarianceLaw n) (f b e r : Gas n → ℝ≥0∞)
    (hf : Measurable f) (hb : Measurable b) (he : Measurable e)
    (hr : Measurable r) (a c : ℝ)
    (h : ∀ᵐ x ∂πN n, avgNN P.K f x ≤ b x +
      ENNReal.ofReal a * avgNN P.K e x + ENNReal.ofReal c * avgNN P.K r x) :
    (∫⁻ x, f x ∂πN n) ≤ (∫⁻ x, b x ∂πN n) +
      ENNReal.ofReal a * (∫⁻ x, e x ∂πN n) +
      ENNReal.ofReal c * (∫⁻ x, r x ∂πN n) := by
  have htot := lintegral_mono_ae h
  have hme : Measurable (fun x => b x + ENNReal.ofReal a * avgNN P.K e x) :=
    hb.add (measurable_const.mul (P.stationary e he).1)
  rw [(P.stationary f hf).2, lintegral_add_left hme,
    lintegral_add_left hb, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    (P.stationary e he).2, (P.stationary r hr).2] at htot
  exact htot

theorem square_mean (P : CovarianceLaw n) (x : Gas n) (a : ℝ) {f : Field n}
    (hf : Continuous f) :
    avgNN P.K (fun y => ENNReal.ofReal ((f y - a)^2)) x =
      ENNReal.ofReal (variance (P.K x) f) + ENNReal.ofReal ((avg P.K f x - a)^2) := by
  have := P.prob x
  have hm := P.integrable x f hf
  have hi (s : ℝ) : Integrable (fun y => (f y - s)^2) (P.K x) :=
    P.integrable x _ ((hf.sub continuous_const).pow 2)
  have hv : 0 ≤ variance (P.K x) f := integral_nonneg fun _ => sq_nonneg _
  let b := avg P.K f x
  unfold avgNN
  rw [← ofReal_integral_eq_lintegral_ofReal (hi a) (Eventually.of_forall fun _ => sq_nonneg _),
    ← ENNReal.ofReal_add hv (sq_nonneg _)]
  apply congrArg ENNReal.ofReal
  have he (y : Gas n) :
      (f y - a)^2 = (f y - b)^2 + 2*(b-a)*(f y-b) + (b-a)^2 := by ring
  have hlin : Integrable (fun y => 2*(b-a)*(f y-b)) (P.K x) :=
    (hm.sub (integrable_const b)).const_mul _
  have hadd : Integrable (fun y => (f y - b)^2 + 2*(b-a)*(f y-b)) (P.K x) :=
    (hi b).add hlin
  simp_rw [he]
  rw [integral_add hadd (integrable_const _), integral_add (hi b) hlin,
    integral_const_mul, integral_sub hm (integrable_const b), integral_const, integral_const]
  simp [variance,b,avg]

theorem energy (P : CovarianceLaw n) {f : Field n} (hf : ContDiff ℝ ∞ f) :
    ∀ᵐ x ∂πN n, avgNN P.K (fun y => ENNReal.ofReal (reducedAt y (sphereGrad f y))) x =
      ENNReal.ofReal (avg P.K (fun y => reducedAt y (sphereGrad f y)) x) := by
  filter_upwards [P.support] with x hx
  exact (ofReal_integral_eq_lintegral_ofReal (P.integrable x _ (reduced_continuous hf))
    (by filter_upwards [hx] with y hy; exact reduced_nonneg hy.1 _)).symm

end CovarianceLaw

end Landau
