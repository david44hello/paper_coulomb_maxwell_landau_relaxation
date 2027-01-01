-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.OrthogonalAction
public import Landau.OrbitalGradient

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

variable {n : ℕ}

/-- A covariance average realized by applying one random orthogonal operator
on labels, with a law independent of the starting configuration. -/
structure OrbitLaw (P : CovarianceLaw n) where
  μ : Measure (ParticleOp n)
  prob : IsProbabilityMeasure μ
  orthogonal : ∀ᵐ U ∂μ, labelOrthogonal U
  push : ∀ x, P.K x = μ.map (fun U => act U x)

theorem orbit_support {P : CovarianceLaw n} (R : OrbitLaw P) :
    ∀ᵐ U ∂R.μ, U ∈ Metric.closedBall (0 : ParticleOp n) 1 := by
  filter_upwards [R.orthogonal] with U hU
  rw [Metric.mem_closedBall,dist_zero_right]
  apply U.opNorm_le_bound zero_le_one
  intro b
  rw [hU.1,one_mul]

def componentEnergy (e : V) (f : Field n) (x : Gas n) :=
  ENNReal.ofReal (component e (sphereGrad f x))

theorem component_measurable (e : V) {f : Field n} (hf : ContDiff ℝ ∞ f) :
    Measurable (componentEnergy e f) := by
  have hc : Continuous (fun z : Gas n => component e z) := by
    unfold component
    fun_prop
  exact (hc.comp (sphereGrad_continuous hf)).measurable.ennreal_ofReal

def RowContraction (P : CovarianceLaw n) : Prop :=
  ∀ (f : Field n) (T : ℝ → ℝ), Transform f T → ContDiff ℝ ∞ (T ∘ avg P.K f) →
    ∀ x ∈ shell n, ∀ e : V, componentEnergy e (T ∘ avg P.K f) x ≤
      avgNN P.K (componentEnergy e (T ∘ f)) x

theorem spatial_dual {z : Gas n} (e : V) :
    ∃ b : Row n, ‖b‖ ≤ 1 ∧ inner ℝ b (spatialRow z e) ^ 2 = component e z := by
  let v := spatialRow z e
  rw [spatial_component]
  by_cases hv : v = 0
  · exact ⟨0,by simp,by simp [show spatialRow z e = 0 from hv]⟩
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  refine ⟨‖v‖⁻¹ • v,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀ hn]
  · change inner ℝ (‖v‖⁻¹ • v) v ^ 2 = ‖v‖ ^ 2
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
    field_simp

end Landau
