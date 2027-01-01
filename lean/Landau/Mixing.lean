-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ProjectionProof

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

variable {n : ℕ}

theorem finite_probability {α : Type} [MeasurableSpace α] (μ : Measure α)
    (hp : IsProbabilityMeasure μ) : SFinite μ := by infer_instance

/-- A compactly supported, right-invariant random orthogonal change of particle labels. -/
structure Mixing (n : ℕ) where
  μ : Measure (ParticleOp n)
  prob : IsProbabilityMeasure μ
  support : ∀ᵐ U ∂μ, labelOrthogonal U
  right : ∀ A : ParticleOp n, labelOrthogonal A →
    MeasurePreserving (fun U => U.comp A) μ μ

def Mixing.kernel (R : Mixing n) (x : Gas n) : Measure (Gas n) :=
  R.μ.map (fun U => act U x)

/-- A spectral frame for almost every centered configuration, including
normalization and ordering of the three principal axes. -/
def SpectralFrames (n : ℕ) : Prop :=
  ∀ᵐ x ∂πN n, ∃ (C : Spectrum) (u v w : Row n),
    u ∈ rowSphere [] ∧ v ∈ rowSphere [u] ∧ w ∈ rowSphere [u,v] ∧
    x = assemble C u v w

def TransitiveLabels (n : ℕ) : Prop :=
  ∀ x ∈ shell n, ∀ y ∈ shell n, covariance x = covariance y →
    ∃ U : ParticleOp n, labelOrthogonal U ∧ act U x = y

theorem act_compose (U A : ParticleOp n) (x : Gas n) :
    act (U.comp A) x = act U (act A x) := by
  funext i
  ext k
  change U (A (rowMatrix x k)) i = U (rowMatrix (act A x) k) i
  rw [act_row]

theorem kernel_same (R : Mixing n) (A : ParticleOp n) (ha : labelOrthogonal A) (x : Gas n) :
    R.kernel (act A x) = R.kernel x := by
  have hr := R.right A ha
  calc
    _ = R.μ.map ((fun U : ParticleOp n => act U x) ∘ fun U : ParticleOp n => U.comp A) := by
      unfold Mixing.kernel
      simp only [Function.comp_def,act_compose]
    _ = _ := by rw [← Measure.map_map (act_eval_meas x) hr.measurable,hr.map_eq]; rfl

end Landau
