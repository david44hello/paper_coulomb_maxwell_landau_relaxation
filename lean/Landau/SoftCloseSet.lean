-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SoftCut
public import Landau.Invariant

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Soft

variable {n : ℕ} {k α σ Λ ε γ : ℝ} {φ : ℝ → ℝ}

theorem measurable_close (σ Λ : ℝ) (i j : Idx n) :
    MeasurableSet (closeSet σ Λ i j) := by
  have hd : Continuous (fun x : Gas n => ‖x i - x j‖ ^ 2) := by
    fun_prop
  have hs : Continuous (fun x : Gas n => size (x i) (x j)) := by
    unfold size weight
    fun_prop
  have hp : Measurable (fun x : Gas n => size (x i) (x j) ^ (-σ)) :=
    hs.measurable.pow (measurable_const : Measurable (fun _ : Gas n => -σ))
  have h₁ : Measurable (fun x : Gas n => size (x i) (x j) / 16) :=
    (hs.div_const 16).measurable
  have h₂ : Measurable (fun x : Gas n => Λ ^ 2 * size (x i) (x j) ^ (-σ)) :=
    measurable_const.mul hp
  exact (measurableSet_lt hd.measurable h₁).inter
    (measurableSet_lt hd.measurable h₂)

private lemma turn_relative (i j : Idx n) (a : Fin 3) (t : ℝ)
    (x : Gas n) (hij : i ≠ j) :
    turn i j a t x i - turn i j a t x j = spin a (2*t) (x i - x j) := by
  let z := spin a (2*t) (x i - x j)
  let d := (1/2 : ℝ) • (z - (x i - x j))
  have hd : d + d = z - (x i - x j) := by
    dsimp only [d]
    rw [← add_smul, show (1/2 : ℝ) + 1/2 = 1 by norm_num, one_smul]
  calc
    _ = (x i + d) - (x j - d) := by
      simp [turn, pushPair, Pi.single_apply, hij, Ne.symm hij, d, z,
        sub_eq_add_neg]
    _ = (x i - x j) + (d + d) := by abel
    _ = z := by
      rw [hd]
      abel

private lemma turn_pair_energy (i j : Idx n) (a : Fin 3) (t : ℝ)
    (x : Gas n) (hij : i ≠ j) :
    ‖turn i j a t x i‖ ^ 2 + ‖turn i j a t x j‖ ^ 2 =
      ‖x i‖ ^ 2 + ‖x j‖ ^ 2 := by
  have he := turn_energy i j a (2*t) x (spin_norm a (2*t))
  rw [show 2*t/2 = t by ring] at he
  let f : Idx n → ℝ := fun l => ‖turn i j a t x l‖ ^ 2 - ‖x l‖ ^ 2
  have hzero : (∑ l ∈ ({i, j} : Finset (Idx n)), f l) = 0 := by
    calc
      _ = ∑ l, f l := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro l _ hl
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
        simp [f, turn, pushPair, Pi.single_apply, hl.1, hl.2,
          Ne.symm hl.1, Ne.symm hl.2]
      _ = 0 := by
        dsimp only [f]
        rw [Finset.sum_sub_distrib]
        exact sub_eq_zero.mpr he
  rw [Finset.sum_insert (by simp [hij] : i ∉ ({j} : Finset (Idx n))),
    Finset.sum_singleton] at hzero
  dsimp only [f] at hzero
  linarith only [hzero]

theorem close_preserved (σ Λ : ℝ) (i j : Idx n) (a : Fin 3) (t : ℝ) :
    turn i j a t ⁻¹' closeSet σ Λ i j = closeSet σ Λ i j := by
  apply Set.ext
  intro x
  change near σ Λ (turn i j a t x i) (turn i j a t x j) ↔
    near σ Λ (x i) (x j)
  by_cases hij : i = j
  · subst j
    simp [turn, pushPair]
  · have hd : ‖turn i j a t x i - turn i j a t x j‖ ^ 2 =
        ‖x i - x j‖ ^ 2 := by
      rw [turn_relative i j a t x hij, spin_norm]
    have hs : size (turn i j a t x i) (turn i j a t x j) =
        size (x i) (x j) := by
      unfold size weight
      linarith only [turn_pair_energy i j a t x hij]
    unfold near
    rw [hd, hs]

end Soft

end Landau
