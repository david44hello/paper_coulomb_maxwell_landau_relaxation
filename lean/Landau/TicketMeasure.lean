-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.PeelRewards

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Peel

variable {n : ℕ} {B K L γ : ℝ} {f : Gas n → ℝ} {v : Gas n} {A : Finset (Idx n)}

variable {k : ℕ} {r : Frame A k}
variable {ν : Measure (Data A)}
variable {u : Field n} {ψ : ℝ → ℝ}

private lemma ticket_coord_sq_continuous (j : Idx n) :
    Continuous (fun x : Gas n => ‖x j‖ ^ 2) := by
  fun_prop

theorem ticket_measure (hc : MarkCut L ψ) (S : Finset (Idx n)) (i : Idx n)
    (J : Finset (Idx n)) : Measurable (fun x => ticket ψ S i x J) := by
  have hcoin (j : Idx n) :
      Continuous (fun x : Gas n => fixedCoin ψ S i x j) := by
    unfold fixedCoin
    by_cases hji : j = i
    · simp only [if_pos hji]
      exact continuous_const
    simp only [if_neg hji]
    by_cases hjs : j ∈ S
    · simp only [if_pos hjs]
      exact continuous_const
    simp only [if_neg hjs]
    exact (hc.smooth.continuous.comp (ticket_coord_sq_continuous j)).pow 2
  have hfactor (j : Idx n) :
      Continuous (fun x : Gas n =>
        if j ∈ J then 1 - fixedCoin ψ S i x j else fixedCoin ψ S i x j) := by
    by_cases hj : j ∈ J
    · simp only [if_pos hj]
      exact continuous_const.sub (hcoin j)
    · simp only [if_neg hj]
      exact hcoin j
  have hprod (T : Finset (Idx n)) :
      Continuous (fun x : Gas n =>
        ∏ j ∈ T, if j ∈ J then 1 - fixedCoin ψ S i x j else fixedCoin ψ S i x j) := by
    induction T using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      exact continuous_const
    | @insert j T hj ih =>
      simp only [Finset.prod_insert hj]
      exact (hfactor j).mul ih
  exact (hprod Finset.univ).measurable

theorem special_measure (L : ℝ) (S : Finset (Idx n)) (i : Idx n) :
    MeasurableSet (special L S i) := by
  have hm (j : Idx n) : Measurable (fun x : Gas n => ‖x j‖ ^ 2) :=
    (ticket_coord_sq_continuous j).measurable
  have heq : special L S i =
      {x : Gas n | L < ‖x i‖ ^ 2} ∩
        ⋂ j ∈ S, ⋂ (_h : j ≠ i), {x : Gas n | ‖x j‖ ^ 2 ≤ L / 4} := by
    ext x
    simp only [special, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_iInter]
  rw [heq]
  refine MeasurableSet.inter (measurableSet_lt measurable_const (hm i)) ?_
  refine MeasurableSet.iInter fun j => ?_
  refine MeasurableSet.iInter fun _ => ?_
  refine MeasurableSet.iInter fun _ => ?_
  exact measurableSet_le (hm j) measurable_const

end Peel

end Landau
