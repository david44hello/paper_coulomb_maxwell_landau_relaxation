-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterBulkMoment
public import Landau.ClusterMomentUniform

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

theorem uniform_affine_power (proj : ProjectionLaw) (hk : 5 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 4 ≤ n → ∀ i : Idx n, ∀ v : V, ∀ T : ℝ,
      ‖v‖ ≤ 1 → T ∈ Icc (1/2:ℝ) 2 →
      (∫ y : Gas n, ‖v+√T • y i‖^(2*k) ∂πN n) ≤ C := by
  obtain ⟨C, hC, hAffine⟩ := affine_power hk
  obtain ⟨D, hD, hUniform⟩ := uniform_power proj hk
  refine ⟨C * (1 + D), by positivity, ?_⟩
  intro n hn i v T hv hT
  haveI : IsProbabilityMeasure (πN n) := gas_probability n
  have hpow : ∀ g : Gas n → V, Continuous g →
      Integrable (fun y => ‖g y‖^(2*k)) (πN n) := by
    intro g hg
    apply memLp_one_iff_integrable.mp
    apply shell_bounded
    exact hg.norm.rpow_const (fun _ => Or.inr (by linarith))
  have hi : Integrable (fun y : Gas n => ‖y i‖^(2*k)) (πN n) :=
    hpow (fun y => y i) (continuous_apply i)
  have ha : Integrable (fun y : Gas n => ‖v+√T • y i‖^(2*k)) (πN n) :=
    hpow (fun y => v + √T • y i) (by fun_prop)
  have h1 : Integrable (fun _ : Gas n => (1 : ℝ)) (πN n) :=
    integrable_const _
  calc
    (∫ y : Gas n, ‖v+√T • y i‖^(2*k) ∂πN n)
        ≤ ∫ y : Gas n, C * (1 + ‖y i‖^(2*k)) ∂πN n := by
          apply integral_mono ha ((h1.add hi).const_mul C)
          intro y
          exact hAffine v T hv hT (y i)
    _ = C * (1 + (∫ y : Gas n, ‖y i‖^(2*k) ∂πN n)) := by
          rw [integral_const_mul, integral_add h1 hi]
          simp
    _ ≤ C * (1 + D) :=
          mul_le_mul_of_nonneg_left
            (add_le_add_right (hUniform n hn i) 1) hC.le

end Cluster

end Landau
