-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Shell

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

private lemma continuous_memLp_ball {E : Type*} [NormedAddCommGroup E]
    {u : V → E} (hu : Continuous u) (R : ℝ) :
    MemLp u 2 (volume.restrict (Metric.ball (0 : V) R)) := by
  have hc := isCompact_closedBall (0 : V) R
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hu.continuousOn
  letI : IsFiniteMeasure (volume.restrict (Metric.ball (0 : V) R)) :=
    ⟨by
      rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      exact lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
        hc.measure_lt_top⟩
  refine MemLp.of_bound hu.aestronglyMeasurable C ?_
  have hb : MeasurableSet (Metric.ball (0 : V) R) :=
    Metric.isOpen_ball.measurableSet
  filter_upwards [ae_restrict_mem (μ := volume) hb] with x hx
  exact hC x (Metric.ball_subset_closedBall hx)

private lemma integrable_of_compact_factor {E : Type*} [Zero E]
    {u : V → E} {w : V → ℝ} (hu : HasCompactSupport u)
    (hw : Continuous w) (hz : ∀ x, u x = 0 → w x = 0) :
    Integrable w := by
  apply hw.integrable_of_hasCompactSupport
  change IsCompact (closure (Function.support u)) at hu
  change IsCompact (closure (Function.support w))
  refine hu.of_isClosed_subset isClosed_closure (closure_mono ?_)
  intro x hx he
  exact hx (hz x he)

private lemma continuous_coordinate_gradient {u : V → ℝ}
    (hu : ContDiff ℝ ∞ u) :
    Continuous (fun x => WithLp.toLp 2 fun j : Fin 3 =>
      fderiv ℝ u x (EuclideanSpace.single j 1) : V → V) := by
  let A : (V →L[ℝ] ℝ) →ₗ[ℝ] V :=
    { toFun := fun L => WithLp.toLp 2 fun j : Fin 3 =>
        L (EuclideanSpace.single j 1)
      map_add' := by
        intros
        rfl
      map_smul' := by
        intros
        rfl }
  exact A.continuous_of_finiteDimensional.comp
    (hu.continuous_fderiv (by simp))

private lemma smooth_root_integration_by_parts {u φ : V → ℝ}
    (hu : ContDiff ℝ ∞ u) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (e : V) :
    (∫ x, u x * fderiv ℝ φ x e) =
      -(∫ x, fderiv ℝ u x e * φ x) := by
  have hdu : Differentiable ℝ u := hu.differentiable (by simp)
  have hdφ : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hcu : Continuous (fun x => fderiv ℝ u x e) :=
    (hu.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcφ : Continuous (fun x => fderiv ℝ φ x e) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcs : HasCompactSupport (fderiv ℝ φ) := by
    apply HasCompactSupport.fderiv
    exact hc
  have h₀ : Integrable (fun x => u x * φ x) := by
    refine integrable_of_compact_factor hc
      (hu.continuous.mul hφ.continuous) ?_
    intro x hx
    simp [hx]
  have h₁ : Integrable (fun x => u x * fderiv ℝ φ x e) := by
    refine integrable_of_compact_factor hcs
      (hu.continuous.mul hcφ) ?_
    intro x hx
    simp [hx]
  have h₂ : Integrable (fun x => fderiv ℝ u x e * φ x) := by
    refine integrable_of_compact_factor hc
      (hcu.mul hφ.continuous) ?_
    intro x hx
    simp [hx]
  have hdu' : ∀ x ∈ tsupport φ, DifferentiableAt ℝ u x :=
    fun x _ => hdu x
  have hdφ' : ∀ x ∈ tsupport u, DifferentiableAt ℝ φ x :=
    fun x _ => hdφ x
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  all_goals assumption

theorem root_when_smooth {f : V → ℝ} (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v) :
    WeakRoot f (fun x => WithLp.toLp 2 fun j : Fin 3 =>
      fderiv ℝ (fun v => √(f v)) x (EuclideanSpace.single j 1)) := by
  have hs : ContDiff ℝ ∞ (fun v => √(f v)) :=
    hf.sqrt (fun v => (hp v).ne')
  refine ⟨continuous_memLp_ball hs.continuous,
    continuous_memLp_ball (continuous_coordinate_gradient hs), ?_⟩
  intro φ hφ hc j
  change (∫ v, √(f v) * fderiv ℝ φ v (EuclideanSpace.single j 1)) =
    -(∫ v, φ v * fderiv ℝ (fun y => √(f y)) v (EuclideanSpace.single j 1))
  simpa only [mul_comm] using
    smooth_root_integration_by_parts hs hφ hc (EuclideanSpace.single j 1)

end Landau
