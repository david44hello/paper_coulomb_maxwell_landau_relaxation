-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterLaw

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Cluster

variable {n m : ℕ} {R δ a α k ε Z : ℝ} {A : Finset (Idx n)} {u : Field n}

open Peel
variable {f : V → ℝ} {r : Frame A m} {ν : Measure (Data A)}

def baseConstant : ℝ := (exp (-2) * volume.real (Metric.ball (0:V) 1))⁻¹

theorem base_bound (proj : ProjectionLaw) (hn : 4 ≤ n) :
    bulkBase (Count n) ≤ baseConstant := by
  let U := Metric.ball (0:V) 1
  have hp : 0 < volume.real U :=
    ENNReal.toReal_pos (Metric.measure_ball_pos _ _ (by norm_num : (0:ℝ) < 1)).ne'
      (measure_ball_lt_top ..).ne
  have hfin : volume U ≠ ⊤ := (measure_ball_lt_top ..).ne
  have h := bulk_mass proj hn
  have hi : IntegrableOn (fun _ : V => bulkBase (Count n) * exp (-2)) U volume :=
    integrableOn_const hfin
  have hle : (∫ _ in U, bulkBase (Count n) * exp (-2)) ≤ ∫ v, bulkDensity n v := by
    rw [← integral_indicator (show MeasurableSet U from measurableSet_ball)]
    apply integral_mono ((integrable_indicator_iff (show MeasurableSet U from measurableSet_ball)).mpr hi) h.1
    intro v
    by_cases hv : v ∈ U
    · rw [Set.indicator_of_mem hv]
      exact bulk_lower hn (by simpa [U] using hv : ‖v‖ < 1).le
    rw [Set.indicator_of_notMem hv]
    unfold bulkDensity
    split <;> positivity
  rw [h.2,setIntegral_const,smul_eq_mul] at hle
  unfold baseConstant
  rw [← one_div,le_div_iff₀ (by change 0 < exp (-2)*volume.real U; positivity)]
  change bulkBase (Count n) * (exp (-2) * volume.real U) ≤ 1
  linarith only [hle]

end Cluster

end Landau
