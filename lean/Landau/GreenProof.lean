-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.IsotropicProof
public import Landau.SphReflect
public import Landau.SphSteer
public import Landau.SphSteerMean
public import Landau.SphCurveRegular
public import Landau.SphCurveBase
public import Landau.SphCurveSpeed
public import Landau.SphProject
public import Landau.SphNonnegative
public import Landau.SphPath
public import Landau.SphExtend
public import Landau.SphMean
public import Landau.SphDiag
public import Landau.SphDimension
public import Landau.SphExpand
public import Landau.SphParseval
public import Landau.SphFrameTrace
public import Landau.SphRadial
public import Landau.SphBilinear
public import Landau.SphAccel
public import Landau.SphRiesz
public import Landau.SphProjectSum
public import Landau.SphPairProduct
public import Landau.SphSecond
public import Landau.SphSlope
public import Landau.SphSlopeRegular
public import Landau.SphGradientRegular
public import Landau.SphWeighted
public import Landau.SphLimit
public import Landau.SphDensity
public import Landau.SphLocalIntegral
public import Landau.SphContinuous
public import Landau.SphCollect

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace SphereCalculus
variable {n : ℕ} {x u v : Gas n} {q g : Field n} {b : ℝ → ℝ}
variable {ι : Type} [Fintype ι] {w : ι → Gas n}

private theorem reflection_preserving (hu : ZeroMean u) (h : dot u u ≠ 0) :
    MeasurePreserving (reflect u) (πN n) (πN n) := by
  obtain ⟨U, hU, hm⟩ := reflect_orth hu h
  rw [← hm]
  exact Isotropic.shell_move U hU

/-- Differentiate along the composition of two reflections. -/
theorem skew (n : ℕ) : SkewLaw n := by
  intro u v hu hv f hf
  by_cases h : u = 0
  · subst u
    have h0 : ∀ x, wedge (0 : Gas n) v x = 0 := by
      intro x
      change dot 0 x • v - dot v x • (0 : Gas n) = 0
      simp [dot]
    simp [slope,h0]
  have hpos := dot_pos h
  obtain ⟨z,hz,ho,he⟩ := orthogonal_part hu hv hpos
  have hne := steer_norm hpos ho
  have hp (t : ℝ) : MeasurePreserving (curve u z t) (πN n) (πN n) :=
    (reflection_preserving (steer_zero hu hz t) (hne t)).comp
      (reflection_preserving hu hpos.ne')
  have hspeed (x : Gas n) : HasDerivAt (fun t => curve u z t x) (wedge u v x) 0 := by
    rw [← he]
    exact curve_speed hpos ho x
  exact field_integral (curve_regular hpos hne) hp (curve_base hpos z) hspeed f hf

theorem axes_law (n : ℕ) {e : Fin 3 → V} (he : Orthonormal ℝ e) :
    Law (axes n e) :=
  ⟨axes_mean e,axis_resolution e he axis_pair,axis_dimension e he axis_pair (axes_mean e)⟩

private theorem same_trace (hw : Law w) (hq : ContDiffAt ℝ 2 q x)
    (e : Fin 3 → V) (he : Orthonormal ℝ e) :
    diagSum w (fderiv ℝ (fderiv ℝ q) x) = centeredTrace q x e := by
  rw [law_trace hw (axes_law n he)]
  simp only [diagSum,Fintype.sum_prod_type,axes,centeredTrace,hessian hq]

private theorem paired (hw : Law w) (hx : x ∈ shell n) (q g : Field n) :
    (∑ i, ∑ j, slope (w i) (w j) q x * slope (w i) (w j) g x) =
      2 * (3 * Count n) * dot (sphereGrad q x) (sphereGrad g x) := by
  obtain ⟨hv,hm⟩ := radial_sum hw hx
  simp only [slope,gradient_pair]
  have hp := sum_product (grad q x) (grad g x) hv hm (dot_resolution hw _ _)
    (fun B => sum_square B hv hm)
  rw [hp, mul_assoc 2 (3 * Count n),sphereGrad,sphereGrad,tangent_inner hx]

private theorem squared (hw : Law w) (hx : x ∈ shell n) (q : Field n) :
    (∑ i, ∑ j, slope (w i) (w j) q x * slope (w i) (w j) q x) =
      2 * (3 * Count n) * energy (sphereGrad q x) := by
  rw [paired hw hx]
  simp only [dot,energy,real_inner_self_eq_norm_sq]

private theorem hessian_sum (hw : Law w) (hx : x ∈ shell n)
    (hq : ContDiffAt ℝ 2 q x) (e : Fin 3 → V) (he : Orthonormal ℝ e) :
    (∑ i, ∑ j, secondAlong q x (wedge (w i) (w j) x)) =
      2 * ((3 * Count n) * centeredTrace q x e - secondAlong q x x) := by
  obtain ⟨hv,hm⟩ := radial_sum hw hx
  simp only [hessian hq]
  exact (sum_square (fderiv ℝ (fderiv ℝ q) x) hv hm).trans (by rw [same_trace hw hq e he])

end SphereCalculus

open scoped ContDiff
namespace SphereCalculus
variable {n : ℕ} {x u v : Gas n} {q g : Field n} {b : ℝ → ℝ}
variable {ι : Type} [Fintype ι] {w : ι → Gas n}

private theorem angular_formula (hw : Law w) (hx : x ∈ shell n)
    (hc : Continuous q) (hr : Regular q b x)
    (e : Fin 3 → V) (he : Orthonormal ℝ e) :
    angular w q b x =
      b (q x) * roundLap q x e + deriv b (q x) * energy (sphereGrad q x) := by
  have hterm i j := weighted_change hc hr (w i) (w j) (fun h => slope_differential h _ _)
  unfold angular
  simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [squared hw hx]
  rcases hr with h | h
  · have heq : b =ᶠ[𝓝 (q x)] fun _ => 0 := h
    rw [heq.eq_of_nhds, heq.deriv_eq,deriv_const]
    simp
  have hrad : fderiv ℝ q x x = ∑ i, inner ℝ (x i) (grad q x i) := by
    rw [gradient_pair]
    exact Finset.sum_congr rfl fun _ _ => real_inner_comm ..
  rw [hessian_sum hw hx h.1 e he, sum_accel hw (radial_sum hw hx).1, hrad]
  unfold roundLap
  have hm := count_pos n
  field_simp
  ring

private theorem term_identity (hw : Law w) (hx : x ∈ shell n) (q g : Field n)
    (b : ℝ → ℝ) :
    divergenceTerm (current q b) (angular w q b) g x =
      (∑ i, ∑ j,
        (slope (w i) (w j) (weighted (w i) (w j) q b) x * (g x)^2 +
          2 * g x * weighted (w i) (w j) q b x * slope (w i) (w j) g x)) /
        (2 * (3 * Count n)) := by
  have prod (u v : Gas n) :
      2 * g x * weighted u v q b x * slope u v g x =
      (2 * g x * b (q x)) * (slope u v q x * slope u v g x) := by
    unfold weighted
    ring
  have hc : contraction (current q b) x (sphereGrad g x) =
      b (q x) * dot (sphereGrad q x) (sphereGrad g x) := by
    simp only [contraction,current,Pi.smul_apply,real_inner_smul_left,dot,Finset.mul_sum]
  simp only [divergenceTerm,hc,prod,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum]
  rw [paired hw hx]
  unfold angular
  have hm := count_pos n
  field_simp

end SphereCalculus

open scoped ContDiff
namespace SphereCalculus
variable {n : ℕ} {x u v : Gas n} {q g : Field n} {b : ℝ → ℝ}
variable {ι : Type} [Fintype ι] {w : ι → Gas n}

/-- Integration by parts for a localized gradient on the centered sphere. -/
theorem round_green : RoundGreen := by
  intro n q b hc hr
  let w := axes n (EuclideanSpace.basisFun (Fin 3) ℝ)
  have hw : Law w := axes_law n (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal
  obtain ⟨X,hX,hx⟩ := extend (f := current q b) (fun x h => current_regular hc (hr x h))
  obtain ⟨D,hD,hd⟩ := angular_cont (q := q) (b := b) w
    (fun x h => weighted_regular hc (hr x h))
  refine ⟨X,D,hX.continuous,hD,?_,?_⟩
  · intro g hg
    let f (i j : Ax n) : Field n := fun y =>
      slope (w i) (w j) (weighted (w i) (w j) q b) y * (g y)^2 +
        2 * g y * weighted (w i) (w j) q b y * slope (w i) (w j) g y
    apply integral_zero (f := f)
    · intro i j
      obtain ⟨F,hF,he⟩ := extend (f := weighted (w i) (w j) q b)
        (fun x h => weighted_regular hc (hr x h) _ _)
      exact local_integral _ _ he (slope_integral (skew n) (hw.1 i) (hw.1 j)
        hF hg (step_product hF hg _ _))
    · intro x h
      convert term_identity hw h q g b using 1
      simp only [divergenceTerm,hd x h,contraction,(hx x h).eq_of_nhds]
  · intro x h
    exact ⟨(hx x h).eq_of_nhds,fun e he => (hd x h).trans
      (angular_formula hw h hc (hr x h) e he)⟩

end SphereCalculus

end Landau
