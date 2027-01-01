-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Turn

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private lemma pair_norm_identity (u v : V) :
    ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  rw [norm_add_sq_real, norm_sub_sq_real]
  ring

theorem turn_energy {n : ℕ} (i j : Idx n) (k : Fin 3) (t : ℝ) (x : Gas n)
    (hs : ∀ v : V, ‖spin k t v‖^2 = ‖v‖^2) :
    energy (turn i j k (t/2) x) = energy x := by
  by_cases hij : i = j
  · subst j
    simp [turn, pushPair]
  let d : V := (1 / 2 : ℝ) • (spin k t (x i - x j) - (x i - x j))
  let y : Gas n := turn i j k (t / 2) x
  have hy : y = x + pushPair i j d := by
    dsimp only [y, turn, d]
    rw [show 2 * (t / 2) = t by ring]
  have hi : y i = x i + d := by
    rw [hy]
    simp [pushPair, hij, Ne.symm hij]
  have hj : y j = x j - d := by
    rw [hy]
    simp [pushPair, hij, Ne.symm hij, sub_eq_add_neg]
  have hsum : y i + y j = x i + x j := by
    rw [hi, hj]
    abel
  have hd : d + d = spin k t (x i - x j) - (x i - x j) := by
    rw [← two_smul ℝ d]
    dsimp only [d]
    rw [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
  have hdiff : y i - y j = spin k t (x i - x j) := by
    calc
      y i - y j = (x i - x j) + (d + d) := by
        rw [hi, hj]
        abel
      _ = spin k t (x i - x j) := by
        rw [hd]
        abel
  have hpair : ‖y i‖ ^ 2 + ‖y j‖ ^ 2 = ‖x i‖ ^ 2 + ‖x j‖ ^ 2 := by
    have hp := pair_norm_identity (y i) (y j)
    rw [hsum, hdiff, hs] at hp
    linarith only [hp, pair_norm_identity (x i) (x j)]
  let s : Finset (Idx n) := {i, j}
  change (∑ a, ‖y a‖ ^ 2) = ∑ a, ‖x a‖ ^ 2
  rw [← Finset.sum_add_sum_compl s (fun a => ‖y a‖ ^ 2),
      ← Finset.sum_add_sum_compl s (fun a => ‖x a‖ ^ 2)]
  apply congrArg₂ (· + ·)
  · simpa [s, hij] using hpair
  · refine Finset.sum_congr rfl ?_
    intro a ha
    have hne : a ≠ i ∧ a ≠ j := by
      simpa [s] using ha
    rw [hy]
    simp [pushPair, hne.1, hne.2, Ne.symm hne.1, Ne.symm hne.2]

theorem isometry_of_linear_energy {n : ℕ} (T : Gas n → Gas n)
    (hadd : ∀ x y, T (x+y) = T x + T y)
    (hsm : ∀ (a : ℝ) x, T (a • x) = a • T x)
    (he : ∀ x, energy (T x) = energy x) :
    ∃ I : Flat n ≃ₗᵢ[ℝ] Flat n, ∀ x, I (WithLp.toLp 2 x) = WithLp.toLp 2 (T x) := by
  let L : Flat n →ₗ[ℝ] Flat n :=
    { toFun := fun x => WithLp.toLp 2 (T x.ofLp)
      map_add' := by
        intro x y
        change WithLp.toLp 2 (T (x.ofLp + y.ofLp)) =
          WithLp.toLp 2 (T x.ofLp + T y.ofLp)
        rw [hadd]
      map_smul' := by
        intro a x
        change WithLp.toLp 2 (T (a • x.ofLp)) =
          WithLp.toLp 2 (a • T x.ofLp)
        rw [hsm] }
  have hnorm (x : Flat n) : ‖x‖ ^ 2 = energy x.ofLp := by
    exact PiLp.norm_sq_eq_of_L2 (fun _ : Idx n => V) x
  have hL (x : Flat n) : ‖L x‖ = ‖x‖ := by
    have hsq : ‖L x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [hnorm, hnorm]
      exact he x.ofLp
    nlinarith [norm_nonneg (L x), norm_nonneg x]
  let A : Flat n →ₗᵢ[ℝ] Flat n :=
    { toLinearMap := L
      norm_map' := hL }
  have hinj : Function.Injective L := A.injective
  have hsurj : Function.Surjective L := by
    rw [← LinearMap.injective_iff_surjective]
    exact hinj
  refine ⟨LinearIsometryEquiv.ofSurjective A hsurj, ?_⟩
  intro x
  rfl

end Landau
