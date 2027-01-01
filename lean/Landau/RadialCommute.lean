-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Turn

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open ProbabilityTheory

private theorem sum_pushPair {n : ℕ} (i j : Idx n) (v : V) :
    ∑ l, pushPair i j v l = 0 := by
  have hs (a : Idx n) : (∑ l, (Pi.single a v : Gas n) l) = v := by
    simp [Pi.single_apply]
  simp only [pushPair, Pi.sub_apply, Finset.sum_sub_distrib, hs, sub_self]

private theorem center_turn {n : ℕ} (i j : Idx n) (k : Fin 3) (t : ℝ)
    (x : Gas n) :
    center (turn i j k t x) = turn i j k t (center x) := by
  have hs : (∑ l, turn i j k t x l) = ∑ l, x l := by
    simp only [turn, Pi.add_apply, Finset.sum_add_distrib, sum_pushPair, add_zero]
  have hd : center x i - center x j = x i - x j := by
    unfold center
    abel
  funext l
  change turn i j k t x l - (Count n)⁻¹ • (∑ a, turn i j k t x a) =
    turn i j k t (center x) l
  rw [hs]
  simp only [turn, Pi.add_apply, hd]
  unfold center
  abel

theorem turn_radial {n : ℕ} (i j : Idx n) (k : Fin 3) (t : ℝ)
    (hsm : ∀ (a : ℝ) x, turn i j k t (a • x) = a • turn i j k t x)
    (he : ∀ x, energy (turn i j k t x) = energy x) (x : Gas n) :
    gasRadial (turn i j k t x) = turn i j k t (gasRadial x) := by
  change (√(3 * Count n) / √(energy (center (turn i j k t x)))) •
    center (turn i j k t x) =
    turn i j k t ((√(3 * Count n) / √(energy (center x))) • center x)
  rw [center_turn, he, hsm]

theorem invariant_map {n : ℕ} (T : Gas n → Gas n)
    (hc : ∀ x, gasRadial (T x) = T (gasRadial x))
    (hm : MeasurePreserving T (Measure.pi (fun _ : Idx n => stdGaussian V))
      (Measure.pi (fun _ : Idx n => stdGaussian V))) :
    MeasurePreserving T (πN n) (πN n) := by
  have hr : Measurable (gasRadial (n := n)) := by
    unfold gasRadial energy center
    apply Measurable.of_eval
    intro i
    fun_prop
  have hcomp : T ∘ (gasRadial (n := n)) = gasRadial ∘ T := by
    funext x
    exact (hc x).symm
  refine ⟨hm.measurable, ?_⟩
  unfold πN
  rw [Measure.map_map hm.measurable hr, hcomp,
    ← Measure.map_map hr hm.measurable, hm.map_eq]

end Landau
