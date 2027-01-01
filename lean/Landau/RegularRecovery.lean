-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.WeightedNormLimit
public import Landau.Closed

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
variable {n : ℕ}

theorem regular_cost_convergence {ε : ℝ} (hε : 0 < ε) (γ : ℝ)
    {g : Flux n} (u : ℕ → Field n) (hs : ∀ k, ContDiff ℝ ∞ (u k))
    (hm : ∀ i j, MemLp (g i j) 2 (πN n))
    (hu : ∀ i j, Tendsto (fun k => eLpNorm (rotation (u k) i j - g i j) 2 (πN n))
      atTop (𝓝 0)) :
    Tendsto (fun k => regularCost γ ε (rotation (u k))) atTop (𝓝 (regularCost γ ε g)) := by
  unfold regularCost
  apply ENNReal.Tendsto.const_mul <;> try (simp; done)
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j _
  let w : Field n := fun x => √((‖x i - x j‖^2 + ε)^(γ/2))
  have hc : Continuous (fun x : Gas n => ‖x i - x j‖^2 + ε) := by fun_prop
  have hw : Continuous w := (hc.rpow_const (fun x => Or.inl (by positivity))).sqrt
  have he (x : Gas n) :
      ENNReal.ofReal (w x ^ 2) = (ENNReal.ofReal (‖x i-x j‖^2 + ε))^(γ/2) := by
    unfold w
    rw [Real.sq_sqrt (by positivity),ENNReal.ofReal_rpow_of_pos (by positivity)]
  have h := weighted_norm_square_tendsto w hw (fun k => rotation (u k) i j) (g i j)
    (fun k => shell_bounded (rotation_cont (hs k) i j) 2) (hm i j) (hu i j)
  simp_rw [he] at h
  exact h

theorem regular_recovery {ε : ℝ} (hε : 0 < ε) (γ : ℝ)
    {f : Field n} {g : Flux n} (hg : InGraph f g) :
    ∃ u : ℕ → Field n, (∀ k, ContDiff ℝ ∞ (u k)) ∧
      Tendsto (fun k => eLpNorm (u k - f) 2 (πN n)) atTop (𝓝 0) ∧
      Tendsto (fun k => regularForm γ ε (u k)) atTop (𝓝 (regularForm γ ε f)) := by
  have he := regular_unique hg (fun _ hg' => unique_rotation hg hg') γ ε
  obtain ⟨_,hm,u,hs,ht,hu⟩ := hg
  refine ⟨u,hs,ht,?_⟩
  have he' (k) : regularForm γ ε (u k) =
      ENNReal.ofReal (Count n / 4) * regularCost γ ε (rotation (u k)) :=
    regular_unique (smooth_in_graph (hs k))
      (fun _ hg' => unique_rotation (smooth_in_graph (hs k)) hg') γ ε
  simp_rw [he',he]
  exact ENNReal.Tendsto.const_mul (regular_cost_convergence hε γ u hs hm hu) (by simp)

end Landau
