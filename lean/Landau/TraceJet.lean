-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SmoothApprox

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace TraceL2
variable {n : ℕ}

theorem jet_mem {u : Field n} {G : Gas n → Gas n} (h : WeakGas u G) (R : ℝ) :
    MemLp (fun x => (u x,G x)) 2 ((flatVol n).restrict (Metric.ball 0 R)) := by
  classical
  let μ := (flatVol n).restrict (Metric.ball 0 R)
  have hcoord (i : Idx n) : AEMeasurable (fun x => G x i) μ :=
    (h.2.1 i R).aestronglyMeasurable.aemeasurable
  have hG : AEMeasurable G μ := by
    let F : Gas n → Gas n :=
      fun x i => (hcoord i).mk (fun y => G y i) x
    have hF : Measurable F := by
      apply measurable_pi_lambda
      intro i
      exact (hcoord i).measurable_mk
    refine ⟨F, hF, ?_⟩
    have heq : ∀ᵐ x ∂μ, ∀ i, G x i = F x i :=
      ae_all_iff.mpr fun i => (hcoord i).ae_eq_mk
    filter_upwards [heq] with x hx
    exact funext hx
  have hm : AEStronglyMeasurable (fun x => (u x, G x)) μ :=
    ((h.1 R).aestronglyMeasurable.aemeasurable.prodMk hG).aestronglyMeasurable
  have hsum (s : Finset (Idx n)) :
      MemLp (fun x => ‖u x‖ + ∑ i ∈ s, ‖G x i‖) 2 μ := by
    induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty, add_zero]
        exact (h.1 R).norm
    | @insert i s hi ih =>
        have heq :
            (fun x => ‖u x‖ + ∑ j ∈ insert i s, ‖G x j‖) =
              (fun x => ‖u x‖ + ∑ j ∈ s, ‖G x j‖) +
                (fun x => ‖G x i‖) := by
          funext x
          rw [Finset.sum_insert hi, Pi.add_apply]
          ac_rfl
        rw [heq]
        exact ih.add (h.2.1 i R).norm
  have hle : ∀ᵐ x ∂μ, ‖(u x, G x)‖ ≤ ‖‖u x‖ + ∑ i, ‖G x i‖‖ := by
    refine Filter.Eventually.of_forall fun x => ?_
    have hs : 0 ≤ ∑ i, ‖G x i‖ :=
      Finset.sum_nonneg fun i _ => norm_nonneg _
    have hx : ‖G x‖ ≤ ∑ i, ‖G x i‖ := by
      rw [pi_norm_le_iff_of_nonneg hs]
      intro i
      exact Finset.single_le_sum (fun j _ => norm_nonneg (G x j))
        (Finset.mem_univ i)
    rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg (u x)) hs), Prod.norm_def]
    exact max_le (le_add_of_nonneg_right hs)
      (hx.trans (le_add_of_nonneg_left (norm_nonneg _)))
  first
  | exact (hsum Finset.univ).of_le hm hle
  | exact (hsum Finset.univ).mono hm hle
  | exact memLp_iff.mpr ⟨hm, (eLpNorm_mono_ae hle).trans_lt
      (hsum Finset.univ).eLpNorm_lt_top⟩

private lemma continuous_grad {v : Field n} (hv : ContDiff ℝ ∞ v) :
    Continuous (grad v) := by
  let L : (Gas n →L[ℝ] ℝ) →ₗ[ℝ] Gas n :=
    { toFun := fun A i => WithLp.toLp 2 fun k =>
        A (Pi.single i (EuclideanSpace.single k 1))
      map_add' := by
        intro A B
        rfl
      map_smul' := by
        intro c A
        rfl }
  have hd : Continuous (fderiv ℝ v) :=
    hv.continuous_fderiv (by simp)
  exact L.continuous_of_finiteDimensional.comp hd

theorem smooth_jet_mem {v : Field n} (hv : ContDiff ℝ ∞ v) (R : ℝ) :
    MemLp (jetAt v) 2 ((flatVol n).restrict (Metric.ball 0 R)) := by
  have hj : Continuous (jetAt v) :=
    hv.continuous.prodMk (continuous_grad hv)
  have hc := isCompact_closedBall (0 : Gas n) R
  haveI : IsLocallyFiniteMeasure (flatVol n) := by
    unfold flatVol
    infer_instance
  haveI : IsFiniteMeasure ((flatVol n).restrict (Metric.ball 0 R)) := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
      hc.measure_lt_top
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hj.continuousOn
  refine MemLp.of_bound hj.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  exact hC x (Metric.ball_subset_closedBall hx)

end TraceL2

end Landau
