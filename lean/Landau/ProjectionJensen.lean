-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ActProject
public import Landau.AxisProjection

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
variable {n : ℕ}


theorem orbit_contracts {P : CovarianceLaw n} (R : OrbitLaw P) : RowContraction P := by
  intro f T hf ht x hx e
  let q := T ∘ avg P.K f
  let g := T ∘ f
  obtain ⟨b,hb,hz⟩ := spatial_dual (z := sphereGrad q x) e
  let v := tangentPart x (fun j => b j • e)
  have hv : Tangent x v := project_tangent hx _
  let X := fun (t : ℝ) (U : ParticleOp n) => act U (x+t • v)
  let W := fun U : ParticleOp n => component e (sphereGrad g (act U x))
  have hvel : ∀ᵐ U ∂R.μ, 1 * (deriv (fun t => (T ∘ f) (X t U)) 0)^2 ≤ 1 * W U := by
    filter_upwards [R.orthogonal] with U hU
    unfold X v
    rw [one_mul,one_mul,act_direction hf.2.1 hv hU, act_project_axis hU,
      axis_pair (z := sphereGrad (T ∘ f) (act U x)) (project_tangent (act_shell hU hx) _) e (U b)]
    exact index_component_bound hb hU _
  have := R.prob
  have h := moving_average hf (isCompact_closedBall _ _) (orbit_support R)
    X (act_path x v) zero_le_one zero_le_one hvel
  simp only [ENNReal.ofReal_one,one_mul] at h
  have he : (fun t : ℝ => T (∫ U, f (X t U) ∂R.μ)) = fun t => q (x+t • v) := by
    funext t
    exact congrArg T (orbit_formula R hf.1.continuous _).symm
  have hd : deriv (fun t : ℝ => q (x+t • v)) 0 =
      inner ℝ b (spatialRow (sphereGrad q x) e) := by
    rw [tangent_line ht hv]
    exact axis_pair (project_tangent hx _) e b
  rw [he,hd,hz] at h
  unfold avgNN
  rw [R.push,lintegral_map (component_measurable e hf.2.1) (act_eval_meas x)]
  exact h

end Landau
