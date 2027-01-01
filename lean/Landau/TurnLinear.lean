-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Turn

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private lemma spin_apply_aux (k : Fin 3) (t : ℝ) (v : V) (l : Fin 3) :
    spin k t v l = cos t * v l + sin t * cross (axis k) v l +
      ((1 - cos t) * v k) * axis k l := by
  rfl

private lemma cross_coord_zero (u v : V) :
    cross u v 0 = u 1 * v 2 - u 2 * v 1 := by
  rfl

private lemma cross_coord_one (u v : V) :
    cross u v 1 = u 2 * v 0 - u 0 * v 2 := by
  rfl

private lemma cross_coord_two (u v : V) :
    cross u v 2 = u 0 * v 1 - u 1 * v 0 := by
  rfl

private lemma axis_apply_aux (k l : Fin 3) :
    axis k l = (Pi.single k (1 : ℝ) : Fin 3 → ℝ) l := by
  rfl

theorem spin_norm (k : Fin 3) (t : ℝ) (v : V) :
    ‖spin k t v‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_three, Fin.sum_univ_three]
  fin_cases k <;>
    norm_num [spin_apply_aux, cross_coord_zero, cross_coord_one,
      cross_coord_two, axis_apply_aux, Pi.single_apply, Real.norm_eq_abs]
  · linear_combination (v 1 ^ 2 + v 2 ^ 2) * Real.sin_sq_add_cos_sq t
  · linear_combination (v 0 ^ 2 + v 2 ^ 2) * Real.sin_sq_add_cos_sq t
  · linear_combination (v 0 ^ 2 + v 1 ^ 2) * Real.sin_sq_add_cos_sq t

private lemma cross_add_right_aux (u v w : V) :
    cross u (v + w) = cross u v + cross u w := by
  change WithLp.toLp 2 (u.ofLp ⨯₃ (v.ofLp + w.ofLp)) =
    WithLp.toLp 2 ((u.ofLp ⨯₃ v.ofLp) + (u.ofLp ⨯₃ w.ofLp))
  rw [map_add]

private lemma cross_smul_right_aux (u v : V) (a : ℝ) :
    cross u (a • v) = a • cross u v := by
  change WithLp.toLp 2 (u.ofLp ⨯₃ (a • v.ofLp)) =
    WithLp.toLp 2 (a • (u.ofLp ⨯₃ v.ofLp))
  rw [map_smul]

private lemma spin_add_aux (k : Fin 3) (t : ℝ) (v w : V) :
    spin k t (v + w) = spin k t v + spin k t w := by
  unfold spin
  rw [cross_add_right_aux, show (v + w) k = v k + w k from rfl,
    mul_add, add_smul, smul_add, smul_add]
  abel

private lemma spin_smul_aux (k : Fin 3) (t a : ℝ) (v : V) :
    spin k t (a • v) = a • spin k t v := by
  unfold spin
  rw [cross_smul_right_aux, show (a • v) k = a * v k from rfl]
  module

private lemma pushPair_add_aux {n : ℕ} (i j : Idx n) (u v : V) :
    pushPair i j (u + v) = pushPair i j u + pushPair i j v := by
  have hs (l : Idx n) :
      (Pi.single l (u + v) : Gas n) = Pi.single l u + Pi.single l v := by
    funext m
    by_cases hm : m = l <;> simp [Pi.single_apply, hm]
  unfold pushPair
  rw [hs i, hs j]
  abel

private lemma pushPair_smul_aux {n : ℕ} (i j : Idx n) (a : ℝ) (v : V) :
    pushPair i j (a • v) = a • pushPair i j v := by
  have hs (l : Idx n) :
      (Pi.single l (a • v) : Gas n) = a • Pi.single l v := by
    funext m
    by_cases hm : m = l <;> simp [Pi.single_apply, hm]
  unfold pushPair
  rw [hs i, hs j, smul_sub]

theorem turn_linear {n : ℕ} (i j : Idx n) (k : Fin 3) (t : ℝ) :
    (∀ x y, turn i j k t (x+y) = turn i j k t x + turn i j k t y) ∧
    (∀ (a : ℝ) x, turn i j k t (a • x) = a • turn i j k t x) := by
  constructor
  · intro x y
    simp only [turn, Pi.add_apply]
    rw [add_sub_add_comm (x i) (y i) (x j) (y j), spin_add_aux,
      add_sub_add_comm, smul_add, pushPair_add_aux]
    abel
  · intro a x
    simp only [turn, Pi.smul_apply]
    rw [← smul_sub, spin_smul_aux, ← smul_sub,
      smul_comm (1/2 : ℝ) a, pushPair_smul_aux, smul_add]

end Landau
