-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Mixing

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

/-- The mixing law lives on the closed unit ball of operators. -/
private lemma ks_ball {n : ℕ} (R : Mixing n) :
    ∀ᵐ U ∂R.μ, U ∈ Metric.closedBall (0 : ParticleOp n) 1 := by
  filter_upwards [R.support] with U hU
  rw [mem_closedBall_zero_iff]
  refine ContinuousLinearMap.opNorm_le_bound U zero_le_one (fun z => ?_)
  rw [one_mul]
  exact (hU.1 z).le

/-- Restricting the mixing law to the unit ball changes nothing. -/
private lemma ks_restrict {n : ℕ} (R : Mixing n) :
    R.μ.restrict (Metric.closedBall (0 : ParticleOp n) 1) = R.μ :=
  Measure.restrict_eq_self_of_ae_mem (ks_ball R)

/-- The action is continuous in the operator. -/
private lemma ks_act_continuous {n : ℕ} (x : Gas n) :
    Continuous (fun U : ParticleOp n => act U x) := by
  have hpair : Continuous (fun U : ParticleOp n => (U, x)) :=
    continuous_id.prodMk continuous_const
  exact (act_smooth n).continuous.comp hpair

theorem kernel_smooth {n : ℕ} (R : Mixing n) {f : Field n} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (avg R.kernel f) := by
  haveI : IsProbabilityMeasure R.μ := R.prob
  have heq : avg R.kernel f =
      fun x => ∫ U in Metric.closedBall (0 : ParticleOp n) 1, f (act U x) ∂R.μ := by
    funext x
    have hmap : (∫ y, f y ∂(R.μ.map (fun U => act U x))) = ∫ U, f (act U x) ∂R.μ :=
      integral_map (act_eval_meas x).aemeasurable hf.continuous.aestronglyMeasurable
    have hball : (∫ U in Metric.closedBall (0 : ParticleOp n) 1, f (act U x) ∂R.μ) =
        ∫ U, f (act U x) ∂R.μ := by
      rw [ks_restrict R]
    exact hmap.trans hball.symm
  have hswap : ContDiff ℝ ∞ (fun p : Gas n × ParticleOp n => (p.2, p.1)) :=
    contDiff_snd.prodMk contDiff_fst
  have hact : ContDiff ℝ ∞ (fun p : Gas n × ParticleOp n => act p.2 p.1) :=
    (act_smooth n).comp hswap
  have hjoint : ContDiff ℝ ∞ (fun p : Gas n × ParticleOp n => f (act p.2 p.1)) :=
    hf.comp hact
  rw [heq]
  exact ContDiff.parametric_integral (μ := R.μ)
    (f := fun (x : Gas n) (U : ParticleOp n) => f (act U x))
    (isCompact_closedBall (0 : ParticleOp n) 1) Set.Subset.rfl (measure_ne_top _ _) hjoint

theorem kernel_integrable {n : ℕ} (R : Mixing n) (x : Gas n) (f : Field n) (hf : Continuous f) :
    Integrable f (R.kernel x) := by
  haveI : IsProbabilityMeasure R.μ := R.prob
  have hcont : Continuous (f ∘ fun U : ParticleOp n => act U x) :=
    hf.comp (ks_act_continuous x)
  have hon : IntegrableOn (f ∘ fun U : ParticleOp n => act U x)
      (Metric.closedBall (0 : ParticleOp n) 1) R.μ :=
    hcont.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ParticleOp n) 1)
  have hint : Integrable (f ∘ fun U : ParticleOp n => act U x)
      (R.μ.restrict (Metric.closedBall (0 : ParticleOp n) 1)) := hon
  rw [ks_restrict R] at hint
  change Integrable f (R.μ.map (fun U => act U x))
  exact (integrable_map_measure hf.aestronglyMeasurable
    (act_eval_meas x).aemeasurable).2 hint

end Landau
