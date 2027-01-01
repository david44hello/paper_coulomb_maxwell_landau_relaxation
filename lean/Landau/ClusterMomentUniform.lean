-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterBase
public import Landau.ClusterGaussianInt
public import Landau.NormalDensity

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

theorem uniform_power (proj : ProjectionLaw) (hk : 5 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 4 ≤ n → ∀ i : Idx n,
      (∫ y : Gas n, ‖y i‖^(2*k) ∂πN n) ≤ C := by
  let g : V → ℝ := fun v => ‖v‖^(2*k)
  let G : V → ℝ := fun v => baseConstant * (exp (-‖v‖^2 / 4) * g v)
  let M : ℝ := ∫ v : V, G v
  have hG : Integrable G volume := (gaussian_power hk).const_mul baseConstant
  have hg : Continuous g := by
    unfold g
    exact continuous_norm.rpow_const (fun _ => Or.inr (by linarith))
  have hpos : 0 < 1 + |M| := by positivity
  refine ⟨1 + |M|, hpos, ?_⟩
  intro n hn i
  have hcoord : Continuous (fun y : Gas n => y i) := continuous_apply i
  have hc : Continuous (fun y : Gas n => g (y i)) := hg.comp hcoord
  have hi : Integrable (fun y : Gas n => g (y i)) (πN n) :=
    memLp_one_iff_integrable.mp (shell_bounded (n := n) hc 1)
  have heq : (∫ y : Gas n, ‖y i‖^(2*k) ∂πN n) =
      ∫ v : V, bulkDensity n v * g v :=
    singleton_projection proj hn i g hg.measurable hi
  rw [heq]
  by_cases hb : Integrable (fun v : V => bulkDensity n v * g v) volume
  · have hle : ∀ v : V, bulkDensity n v * g v ≤ G v := by
      intro v
      have hd : bulkDensity n v ≤ baseConstant * exp (-‖v‖^2 / 4) :=
        (bulk_upper hn v).trans
          (mul_le_mul_of_nonneg_right (base_bound proj hn) (exp_pos _).le)
      have hgv : 0 ≤ g v := Real.rpow_nonneg (norm_nonneg v) _
      calc
        bulkDensity n v * g v ≤
            (baseConstant * exp (-‖v‖^2 / 4)) * g v :=
          mul_le_mul_of_nonneg_right hd hgv
        _ = G v := mul_assoc _ _ _
    have hbound : (∫ v : V, bulkDensity n v * g v) ≤ M :=
      integral_mono hb hG hle
    exact hbound.trans ((le_abs_self M).trans (le_add_of_nonneg_left zero_le_one))
  · rw [integral_undef hb]
    exact hpos.le

end Cluster

end Landau
