-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SharpBandVolume
public import Landau.SharpRootCompare
public import Landau.SharpDensityRatio

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Sharp

variable {n : ℕ} {γ L N R T : ℝ} {F u : Field n} {ψ : ℝ → ℝ}
open Cluster

private lemma unit_ball_volume_pos :
    0 < volume.real (Metric.ball (0 : V) 1) := by
  have hp : 0 < volume (Metric.ball (0 : V) 1) :=
    Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hf : volume (Metric.ball (0 : V) 1) < ⊤ :=
    lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
      (isCompact_closedBall (0 : V) 1).measure_lt_top
  exact ENNReal.toReal_pos hp.ne' hf.ne

private lemma band_core_volume (hn : 100 ≤ N) :
    0 < volume.real (core N) ∧
    volume.real (band N) ≤ 20 * volume.real (core N) := by
  obtain ⟨_, _, hb⟩ :=
    annulus_measure (b := 2*N) (d := 2*N+5) (by linarith) (by linarith)
  obtain ⟨_, _, hc⟩ :=
    annulus_measure (b := 2*N+1) (d := 2*N+3) (by linarith) (by linarith)
  obtain ⟨hpos, hratio⟩ := shell_volume_ratio hn
  constructor
  · rw [core, hc]
    exact mul_pos unit_ball_volume_pos hpos
  · rw [band, core, hb, hc, mul_left_comm (20 : ℝ)]
    exact mul_le_mul_of_nonneg_left hratio unit_ball_volume_pos.le

private lemma band_integral_upper (proj : Peel.ProjectionLaw) (hn : 100 ≤ Count n) :
    (∫ v in band (Count n), bulkDensity n v) ≤
      volume.real (band (Count n)) * densAt n (2*Count n) := by
  have hn4 : 4 ≤ n := by
    have hcount : 100 ≤ n + 2 := by
      unfold Count at hn
      exact_mod_cast hn
    omega
  obtain ⟨hbm, hbf, _⟩ :=
    annulus_measure (b := 2*Count n) (d := 2*Count n+5)
      (by linarith) (by linarith)
  change MeasurableSet (band (Count n)) at hbm
  change volume (band (Count n)) ≠ ⊤ at hbf
  have hi : IntegrableOn (bulkDensity n) (band (Count n)) volume :=
    (bulk_mass proj hn4).1.integrableOn
  have hj : IntegrableOn (fun _ : V => densAt n (2*Count n))
      (band (Count n)) volume :=
    integrableOn_const hbf
  calc
    (∫ v in band (Count n), bulkDensity n v) ≤
        ∫ _v in band (Count n), densAt n (2*Count n) := by
          exact setIntegral_mono_on hi hj hbm (fun v hv => (band_density hn hv).2)
    _ = volume.real (band (Count n)) * densAt n (2*Count n) := by
          rw [setIntegral_const, smul_eq_mul]

theorem area_ratio (proj : Peel.ProjectionLaw) (hn : 100 ≤ Count n) :
    0 < volume.real (core (Count n)) * (exp (-20) * densAt n (2*Count n)) ∧
    (∫ v in band (Count n), bulkDensity n v) ≤
      20 * exp 20 * (volume.real (core (Count n)) * (exp (-20) * densAt n (2*Count n))) := by
  obtain ⟨hc, hvol⟩ := band_core_volume hn
  have hd : 0 < densAt n (2*Count n) := by
    unfold densAt
    exact Real.exp_pos _
  constructor
  · exact mul_pos hc (mul_pos (Real.exp_pos _) hd)
  · calc
      (∫ v in band (Count n), bulkDensity n v) ≤
          volume.real (band (Count n)) * densAt n (2*Count n) :=
            band_integral_upper proj hn
      _ ≤ 20 * volume.real (core (Count n)) * densAt n (2*Count n) :=
            mul_le_mul_of_nonneg_right hvol hd.le
      _ = 20 * volume.real (core (Count n)) * densAt n (2*Count n) *
          (exp 20 * exp (-20)) := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ = 20 * exp 20 *
          (volume.real (core (Count n)) * (exp (-20) * densAt n (2*Count n))) := by
            ring

end Sharp

end Landau
