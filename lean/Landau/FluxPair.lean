-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BlockDiss

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

private lemma flux_single_pairing {n : ℕ} (p : Gas n) (c : ℝ)
    (i : Idx n) (v : V) :
    (∑ m, inner ℝ (p m) (c • (Pi.single i v : Gas n) m)) =
      inner ℝ (p i) (c • v) := by
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp
  · intro m _ hm
    simp [Pi.single_eq_of_ne hm]

private lemma flux_push_pairing {n : ℕ} (p : Gas n) (c : ℝ)
    (i j : Idx n) (v : V) :
    (∑ m, inner ℝ (p m) (c • pushPair i j v m)) =
      inner ℝ (p i - p j) (c • v) := by
  simp only [pushPair, Pi.sub_apply, smul_sub, inner_sub_right,
    Finset.sum_sub_distrib, flux_single_pairing, inner_sub_left]

private lemma flux_axis_pairing (k : Fin 3) (c : ℝ) (v w : V) :
    inner ℝ w (c • cross (axis k) v) = cross (c • v) w k := by
  have h₀ (a b : V) :
      cross a b 0 = a 1 * b 2 - a 2 * b 1 := rfl
  have h₁ (a b : V) :
      cross a b 1 = a 2 * b 0 - a 0 * b 2 := rfl
  have h₂ (a b : V) :
      cross a b 2 = a 0 * b 1 - a 1 * b 0 := rfl
  have hsmul (r : ℝ) (a : V) (l : Fin 3) :
      (r • a) l = r * a l := rfl
  have haxis (a b : Fin 3) :
      axis a b = if b = a then (1 : ℝ) else 0 := by
    change (Pi.single a (1 : ℝ) : Fin 3 → ℝ) b = _
    by_cases h : b = a
    · subst b
      simp
    · simp [Pi.single_eq_of_ne h, h]
  change (∑ a : Fin 3, inner ℝ (w a) ((c • cross (axis k) v : V) a)) = _
  rw [Fin.sum_univ_three]
  fin_cases k <;>
    simp [Real.inner_apply, hsmul, h₀, h₁, h₂, haxis] <;>
    ring

theorem flux_pairing {n : ℕ} (x p : Gas n) (T : ℝ) (i j : Idx n) (k : Fin 3) :
    (∑ m, inner ℝ (p m) (√T • pairDirection i j k x m)) =
      cross (√T • (x i-x j)) (p i-p j) k := by
  unfold pairDirection
  rw [flux_push_pairing]
  exact flux_axis_pairing k (√T) (x i - x j) (p i - p j)

end Landau
