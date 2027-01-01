-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.PeelTerms
public import Landau.MarkSupport
public import Landau.MarkPos
public import Landau.MarkPower
public import Landau.BallDiameter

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

private lemma mask_sum_le_univ {ι : Type} [Fintype ι] (s : Finset ι)
    {a b : ι → ℝ} (hb : ∀ i, 0 ≤ b i)
    (hab : ∀ i ∈ s, a i ≤ b i) :
    (∑ i ∈ s, a i) ≤ ∑ i, b i := by
  calc
    (∑ i ∈ s, a i) ≤ ∑ i ∈ s, b i := Finset.sum_le_sum hab
    _ ≤ ∑ i, b i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
        (fun i _ _ => hb i)

theorem mask_main (hc : MarkCut L ψ) (hl : 48 ≤ L)
    (hg : γ ≤ 0) (hγ : -4 ≤ γ) (u : Field n) (A : Finset (Idx n)) (x : Gas n) :
    maskWeight (fun s => ψ s ^ 2) A x *
      (∑ i ∈ Aᶜ, ∑ j ∈ Aᶜ, ‖rotation u i j x‖ ^ 2) ≤
    maskWeight (fun s => ψ s ^ 2) A x * (81 * L ^ (|γ|/2) * fullCharge γ (rotation u) x) := by
  by_cases hw : maskWeight (fun s => ψ s ^ 2) A x = 0
  · simp only [hw, zero_mul, le_refl]
  have hL : 0 ≤ L := le_trans (by norm_num) hl
  have hs := (mark_support hc x A hw).2.1
  have hslow (i : Idx n) (hi : i ∈ Aᶜ) : ‖x i‖ ^ 2 ≤ 2 * L :=
    (hs i (Finset.mem_compl.mp hi)).le
  have hnonneg (i j : Idx n) :
      0 ≤ 81 * L ^ (|γ|/2) * pairCharge γ (rotation u) x i j := by
    unfold pairCharge
    positivity
  apply mul_le_mul_of_nonneg_left _ (mark_prob hc x A).1
  simp only [fullCharge, Finset.mul_sum]
  apply mask_sum_le_univ Aᶜ
  · intro i
    exact Finset.sum_nonneg (fun j _ => hnonneg i j)
  intro i hi
  apply mask_sum_le_univ Aᶜ (hnonneg i)
  intro j hj
  have hp := slow_power hγ hg hl (sq_nonneg ‖x i - x j‖)
    (slow_pair (hslow i hi) (hslow j hj))
  simpa only [pairCharge, one_mul, mul_assoc] using
    mul_le_mul_of_nonneg_right hp (sq_nonneg ‖rotation u i j x‖)

end Peel

end Landau
