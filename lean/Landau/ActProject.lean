-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ActTangent
public import Landau.ActCoordinates
public import Landau.ReduceProjection

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
variable {n : ℕ}

theorem act_projection {U : ParticleOp n} (hu : labelOrthogonal U) (x v : Gas n) :
    act U (tangentPart x v) = tangentPart (act U x) (act U v) := by
  have he {a b : Gas n} :
      tangentPart a b = (b - fun _ => (Count n)⁻¹ • ∑ i, b i) -
        ((∑ i, inner ℝ (a i) (b i))/(3*Count n)) • a := rfl
  rw [he,he,act_sub,act_sub,act_constant hu,act_smul,act_pairing hu,act_center_sum hu]

theorem act_project_axis {U : ParticleOp n} (hu : labelOrthogonal U)
    (x : Gas n) (e : V) (b : Row n) :
    act U (tangentPart x (fun i => b i • e)) =
      tangentPart (act U x) (fun i => U b i • e) := by
  rw [act_projection hu,act_axis]

theorem tangent_line {g : Field n} (hg : ContDiff ℝ ∞ g) {x v : Gas n} (hv : Tangent x v) :
    deriv (fun t : ℝ => g (x+t • v)) 0 =
      ∑ i, inner ℝ (sphereGrad g x i) (v i) := by
  have hd : HasDerivAt (fun t : ℝ => x+t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have h := (hg.differentiable (by simp) (x + (0:ℝ) • v)).hasFDerivAt.comp_hasDerivAt 0 hd
  have he := h.deriv
  simp only [zero_smul,add_zero,Function.comp_def] at he
  exact he.trans (tangent_derivative g hv)

theorem orbit_formula {P : CovarianceLaw n} (R : OrbitLaw P) {f : Field n}
    (hf : Continuous f) (x : Gas n) :
    avg P.K f x = ∫ U, f (act U x) ∂R.μ := by
  unfold avg
  rw [R.push]
  exact integral_map (act_eval_meas x).aemeasurable hf.aestronglyMeasurable

end Landau
