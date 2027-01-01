-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterConfined
public import Landau.ClusterAffineMoment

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

theorem outside_power (proj : ProjectionLaw) (hk : 5 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n m : ℕ} {A : Finset (Idx n)} {r : Frame A m}
    {ν : Measure (Data A)} {R δ a : ℝ} {f : V → ℝ},
    Polar r ν → Regime R δ a → Group R A → Profile R δ a f →
    ∀ j ∉ A, shellTest (packet A f) (fun x => ‖x j‖^(2*k)) ≤
      C * normMass (packet A f) := by
  obtain ⟨C,hC,hb⟩ := uniform_affine_power proj hk
  refine ⟨C,hC,?_⟩
  intro n m A r ν R δ a f hp h hA hf j hj
  have hg : Continuous (fun x : Gas n => ‖x j‖^(2*k)) :=
    (continuous_apply j).norm.rpow_const (fun _ => Or.inr (by linarith))
  unfold shellTest normMass
  simp_rw [data_joint]
  apply compare_local hp (joint_local hf hA) hg
  intro y hy
  have hm := (group_counts h.large hA r).2.2.2.1
  obtain ⟨hT,hu⟩ := (confined_reference h hA r hy).2.2
  simp only [avg,fill,dite_eq_right hj]
  exact hb m hm (r.back j) _ _ hu hT

theorem outside_singular (proj : ProjectionLaw) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n m : ℕ} {A : Finset (Idx n)} {r : Frame A m}
    {ν : Measure (Data A)} {R δ a α ε : ℝ} {f : V → ℝ},
    Polar r ν → Regime R δ a → Group R A → Profile R δ a f →
    0 < α → α ≤ 1 → 0 < ε → ∀ i ∈ A, ∀ j ∉ A,
    shellTest (packet A f) (fun x => singular α ε (x i) (x j)) ≤
      C * normMass (packet A f) := by
  obtain ⟨C,hC,hb⟩ := mixed_singular_bound proj
  refine ⟨C,hC,?_⟩
  intro n m A r ν R δ a α ε f hp h hA hf ha ha' he i hi j hj
  unfold shellTest normMass
  simp_rw [data_joint]
  exact hb hp h hA (joint_local hf hA) ha ha' he i hi j hj

end Cluster

end Landau
