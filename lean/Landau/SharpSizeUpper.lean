-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SharpDefs
public import Landau.ClusterBase
public import Landau.ClusterBall

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Sharp

variable {n : ℕ} {γ L N R T : ℝ} {F u : Field n} {ψ : ℝ → ℝ}
open Cluster

private lemma band_volume_upper {C : ℝ} (hC : 0 < C)
    (hb : ∀ z : V, ∀ d : ℝ, 0 < d →
      volume.real (Metric.ball z d) ≤ C * d^3)
    (hN : 100 ≤ N) :
    volume (band N) < ⊤ ∧ volume.real (band N) ≤ C * (8 * N^2) := by
  have hN0 : 0 < N := by linarith
  have hr : 0 < 2 * √N := by positivity
  have hs : (√N)^2 = N := Real.sq_sqrt hN0.le
  have hsub : band N ⊆ Metric.ball (0 : V) (2 * √N) := by
    intro v hv
    change 2 * N ≤ ‖v‖^2 ∧ ‖v‖^2 < 2 * N + 5 at hv
    rw [Metric.mem_ball, dist_zero_right]
    by_contra! h
    have hsq := pow_le_pow_left₀ hr.le h 2
    nlinarith only [hsq, hs, hv.2, hN]
  have hfin : volume (Metric.ball (0 : V) (2 * √N)) < ⊤ := by
    exact (measure_mono Metric.ball_subset_closedBall).trans_lt
      (isCompact_closedBall (0 : V) (2 * √N)).measure_lt_top
  have hroot : √N ≤ N := by
    nlinarith only [hs, hN, sq_nonneg (√N - 1)]
  have hcube : (2 * √N)^3 ≤ 8 * N^2 := by
    calc
      (2 * √N)^3 = 8 * (√N)^2 * √N := by ring
      _ = 8 * N * √N := by rw [hs]
      _ ≤ 8 * N * N :=
        mul_le_mul_of_nonneg_left hroot (by positivity)
      _ = 8 * N^2 := by ring
  refine ⟨(measure_mono hsub).trans_lt hfin, ?_⟩
  calc
    volume.real (band N) ≤ volume.real (Metric.ball (0 : V) (2 * √N)) :=
      ENNReal.toReal_mono hfin.ne (measure_mono hsub)
    _ ≤ C * (2 * √N)^3 := hb 0 _ hr
    _ ≤ C * (8 * N^2) := mul_le_mul_of_nonneg_left hcube hC.le

theorem small_area (proj : Peel.ProjectionLaw) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 100 ≤ Count n →
    (∫ v in band (Count n), bulkDensity n v) ≤ C * exp (-(Count n)/2) * (Count n)^2 := by
  obtain ⟨C, hC, hb⟩ := ball_measure
  have hbase : 0 < baseConstant := by
    have hp : 0 < bulkBase (Count 4) := by
      unfold bulkBase
      exact Real.exp_pos _
    exact hp.trans_le (base_bound proj (n := 4) (by norm_num))
  refine ⟨8 * C * baseConstant, by positivity, ?_⟩
  intro n hN
  have hn : 4 ≤ n := by
    have hnat : 100 ≤ n + 2 := by
      unfold Count at hN
      exact_mod_cast hN
    omega
  obtain ⟨hfin, hvol⟩ := band_volume_upper hC hb hN
  have hm : MeasurableSet (band (Count n)) := by
    change MeasurableSet ((fun v : V => ‖v‖^2) ⁻¹'
      Ico (2 * Count n) (2 * Count n + 5))
    exact measurableSet_Ico.preimage (by fun_prop)
  haveI : IsFiniteMeasure (volume.restrict (band (Count n))) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact hfin
  have hpoint : ∀ v ∈ band (Count n),
      bulkDensity n v ≤ baseConstant * exp (-(Count n)/2) := by
    intro v hv
    change 2 * Count n ≤ ‖v‖^2 ∧ ‖v‖^2 < 2 * Count n + 5 at hv
    have he : exp (-‖v‖^2 / 4) ≤ exp (-(Count n)/2) := by
      apply Real.exp_le_exp.mpr
      linarith only [hv.1]
    exact (bulk_upper hn v).trans
      (mul_le_mul (base_bound proj hn) he (Real.exp_pos _).le hbase.le)
  calc
    (∫ v in band (Count n), bulkDensity n v) ≤
        ∫ _v in band (Count n), baseConstant * exp (-(Count n)/2) := by
      refine integral_mono_ae (bulk_mass proj hn).1.integrableOn
        (integrable_const _) ?_
      filter_upwards [ae_restrict_mem hm] with v hv
      exact hpoint v hv
    _ = volume.real (band (Count n)) *
        (baseConstant * exp (-(Count n)/2)) := by
      rw [setIntegral_const, smul_eq_mul]
    _ ≤ C * (8 * (Count n)^2) *
        (baseConstant * exp (-(Count n)/2)) :=
      mul_le_mul_of_nonneg_right hvol (by positivity)
    _ = 8 * C * baseConstant * exp (-(Count n)/2) * (Count n)^2 := by
      ring

end Sharp

end Landau
