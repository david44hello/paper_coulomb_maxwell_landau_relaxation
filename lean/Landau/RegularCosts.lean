-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Closed
public import Landau.ReducedIntegral

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

private lemma rc_energy_continuous {n : ℕ} {f : Field n} (hf : ContDiff ℝ ∞ f) :
    Continuous (fun x : Gas n => energy (sphereGrad f x)) := by
  have hs : Continuous (sphereGrad f) := sphereGrad_continuous hf
  have hi : ∀ i : Idx n, Continuous (fun x : Gas n => ‖sphereGrad f x i‖ ^ 2) :=
    fun i => ((continuous_apply i).comp hs).norm.pow 2
  change Continuous (fun x : Gas n => ∑ i, ‖sphereGrad f x i‖ ^ 2)
  first
    | exact continuous_finsetSum _ (fun i _ => hi i)
    | fun_prop

private lemma rc_energy_finite {n : ℕ} {f : Field n} (hf : ContDiff ℝ ∞ f) :
    (∫⁻ x, ENNReal.ofReal (energy (sphereGrad f x)) ∂πN n) ≠ ⊤ := by
  have hint : Integrable (fun x : Gas n => energy (sphereGrad f x)) (πN n) :=
    memLp_one_iff_integrable.mp (shell_bounded (rc_energy_continuous hf) 1)
  have hnn : 0 ≤ᵐ[πN n] (fun x : Gas n => energy (sphereGrad f x)) := by
    refine Filter.Eventually.of_forall (fun x => ?_)
    change (0 : ℝ) ≤ ∑ i, ‖sphereGrad f x i‖ ^ 2
    exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
  exact ((hasFiniteIntegral_iff_ofReal hnn).mp hint.2).ne

private lemma rc_ofReal_tendsto :
    Tendsto (fun δ : ℝ => ENNReal.ofReal δ) (𝓝[>] (0:ℝ)) (𝓝 (0 : ℝ≥0∞)) := by
  have h : Tendsto (fun δ : ℝ => ENNReal.ofReal δ) (𝓝 (0:ℝ))
      (𝓝 (ENNReal.ofReal 0)) := ENNReal.continuous_ofReal.tendsto 0
  rw [ENNReal.ofReal_zero] at h
  exact h.mono_left nhdsWithin_le_nhds

private lemma rc_add_small (a b : ℝ≥0∞) (hb : b ≠ ⊤) :
    Tendsto (fun δ : ℝ => a + ENNReal.ofReal δ * b) (𝓝[>] (0:ℝ)) (𝓝 a) := by
  have h1 : Tendsto (fun δ : ℝ => ENNReal.ofReal δ * b) (𝓝[>] (0:ℝ))
      (𝓝 (0 * b)) := ENNReal.Tendsto.mul_const rc_ofReal_tendsto (Or.inr hb)
  have h2 : Tendsto (fun δ : ℝ => a + ENNReal.ofReal δ * b) (𝓝[>] (0:ℝ))
      (𝓝 (a + 0 * b)) := Filter.Tendsto.add tendsto_const_nhds h1
  rw [zero_mul, add_zero] at h2
  exact h2

theorem smooth_elliptic_limit {n : ℕ} {γ ε : ℝ}
    {f : Field n} (hf : ContDiff ℝ ∞ f) :
    Tendsto (fun δ => ellipticCore γ ε δ f) (𝓝[>] (0:ℝ)) (𝓝 (regularForm γ ε f)) := by
  have hg : InGraph f (rotation f) := smooth_in_graph hf
  have hr : regularForm γ ε f =
      ENNReal.ofReal (Count n / 4) * regularCost γ ε (rotation f) :=
    regular_unique hg (fun _ hg' => unique_rotation hg hg') γ ε
  rw [hr]
  unfold ellipticCore
  exact rc_add_small _ _ (rc_energy_finite hf)

end Landau
