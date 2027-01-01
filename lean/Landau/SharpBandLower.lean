-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SharpBandVolume
public import Landau.SharpDensityRatio
public import Landau.SharpCutData
public import Landau.NormalDensity

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Sharp

variable {n : ℕ} {γ L N R T : ℝ} {F u : Field n} {ψ : ℝ → ℝ}
open Cluster

private lemma core_subset_band (N : ℝ) : core N ⊆ band N := by
  intro v hv
  change 2 * N + 1 ≤ ‖v‖ ^ 2 ∧ ‖v‖ ^ 2 < 2 * N + 3 at hv
  change 2 * N ≤ ‖v‖ ^ 2 ∧ ‖v‖ ^ 2 < 2 * N + 5
  constructor <;> linarith [hv.1, hv.2]

private lemma bulk_nonneg (n : ℕ) (v : V) : 0 ≤ bulkDensity n v := by
  unfold bulkDensity
  split
  · exact (Real.exp_pos _).le
  · exact le_rfl

private lemma bump_sq_boxed (hc : MarkCut 1 ψ) (N : ℝ) :
    Peel.Boxed (fun v : V => bump ψ N v ^ 2) 1 := by
  obtain ⟨_, hs, hr, _, _, _⟩ := cut_bounds hc N
  refine ⟨(hs.continuous.pow 2).measurable, ?_⟩
  intro v
  refine ⟨sq_nonneg _, ?_⟩
  have hv := hr v
  rw [sq]
  exact (mul_le_of_le_one_right hv.1 hv.2).trans hv.2

private lemma bulk_mul_boxed_integrable (proj : Peel.ProjectionLaw)
    (hn : 4 ≤ n) {g : V → ℝ} (hg : Peel.Boxed g 1) :
    Integrable (fun v => bulkDensity n v * g v) volume := by
  have hb := (bulk_mass proj hn).1
  refine hb.mono' ?_ ?_
  · exact (hb.aemeasurable.mul hg.meas.aemeasurable).aestronglyMeasurable
  · refine Eventually.of_forall fun v => ?_
    have h0 := bulk_nonneg n v
    have hv := hg.bound v
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 hv.1)]
    exact mul_le_of_le_one_right h0 hv.2

theorem norm_lower (proj : Peel.ProjectionLaw) (hn : 100 ≤ Count n) (hc : MarkCut 1 ψ) :
    volume.real (core (Count n)) * (exp (-20) * densAt n (2*Count n)) ≤ normMass (cap ψ n) := by
  have hn4 : 4 ≤ n := by
    have hnat : 100 ≤ n + 2 := by
      unfold Count at hn
      exact_mod_cast hn
    omega
  let g : V → ℝ := fun v => bump ψ (Count n) v ^ 2
  let c : ℝ := exp (-20) * densAt n (2 * Count n)
  have hg : Peel.Boxed g 1 := bump_sq_boxed hc (Count n)
  have hi : Integrable (fun x : Gas n => g (x 0)) (πN n) := by
    letI : IsProbabilityMeasure (πN n) := gas_probability n
    exact (hg.precomp (u := fun x : Gas n => x 0)
      (measurable_pi_apply (0 : Idx n))).integrable
  have hproj : normMass (cap ψ n) = ∫ v : V, bulkDensity n v * g v :=
    singleton_projection proj hn4 0 g hg.meas hi
  have hint := bulk_mul_boxed_integrable proj hn4 hg
  have hcore := annulus_measure (b := 2 * Count n + 1) (d := 2 * Count n + 3)
    (by linarith) (by linarith)
  have hm : MeasurableSet (core (Count n)) := hcore.1
  have hf : volume (core (Count n)) ≠ ⊤ := hcore.2.1
  have hind : Integrable ((core (Count n)).indicator (fun _ : V => c)) volume :=
    (integrable_indicator_iff hm).2 (integrableOn_const hf)
  have hone := (cut_bounds hc (Count n)).2.2.2.1
  rw [hproj]
  calc
    _ = ∫ v : V, (core (Count n)).indicator (fun _ => c) v := by
      rw [integral_indicator hm, setIntegral_const, smul_eq_mul]
    _ ≤ ∫ v : V, bulkDensity n v * g v := by
      refine integral_mono hind hint ?_
      intro v
      change (core (Count n)).indicator (fun _ : V => c) v ≤ bulkDensity n v * g v
      by_cases hv : v ∈ core (Count n)
      · have hvb : v ∈ band (Count n) := core_subset_band (Count n) hv
        have hgv : g v = 1 := by
          simp only [g, hone v hv, one_pow]
        rw [Set.indicator_of_mem hv, hgv, mul_one]
        exact (band_density hn hvb).1
      · rw [Set.indicator_of_notMem hv]
        exact mul_nonneg (bulk_nonneg n v) (hg.bound v).1

end Sharp

end Landau
