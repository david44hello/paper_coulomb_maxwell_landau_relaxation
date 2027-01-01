-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.PrincipalAxesDefs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace PrincipalAxes

variable {n : ℕ} {x : Gas n} {z e : V} {a : ℝ}

private def particle3 (a b c : ℝ) : V :=
  WithLp.toLp 2 ![a, b, c]

private def fourParticles (k : ℕ) (u v w t : V) : Gas (k + 2) :=
  fun i =>
    match i.val with
    | 0 => u
    | 1 => v
    | 2 => w
    | 3 => t
    | _ => 0

private lemma fourParticles_sum (k : ℕ) (u v w t : V)
    (f : V → V) (hf : f 0 = 0) :
    (∑ i, f (fourParticles k u v w t i)) =
      f u + (f v + (f w + f t)) := by
  change (∑ i : Fin (k + 4), f (fourParticles k u v w t i)) = _
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ]
  change f u + (f v + (f w + (f t + ∑ _i : Fin k, f 0))) = _
  simp [hf]

private lemma particle3_inner (z : V) (a b c : ℝ) :
    inner ℝ z (particle3 a b c) =
      a * z 0 + b * z 1 + c * z 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_succ, Real.inner_apply,
    particle3] <;> ring

theorem example_gram (hn : 2 ≤ n) :
    ∃ x : Gas n, (∑ i, x i) = 0 ∧ ∀ z : V, ∀ j : Fin 3,
      gram x z j = (![4,16,36] : Fin 3 → ℝ) j * z j := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 2 := ⟨n - 2, by omega⟩
  refine ⟨fourParticles k (particle3 1 2 3) (particle3 1 (-2) (-3))
    (particle3 (-1) 2 (-3)) (particle3 (-1) (-2) 3), ?_, ?_⟩
  · refine (fourParticles_sum k _ _ _ _ (fun v => v) rfl).trans ?_
    ext j
    fin_cases j <;> norm_num [particle3] <;> ring
  · intro z j
    unfold gram
    rw [fourParticles_sum k _ _ _ _ (fun v => inner ℝ z v • v)
      (by simp)]
    simp only [particle3_inner]
    fin_cases j <;> simp [particle3] <;> ring

end PrincipalAxes

end Landau
