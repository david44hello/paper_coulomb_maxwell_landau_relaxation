-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Signature

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private theorem coin_sum_prod {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : ι → Bool → ℝ) :
    (∑ s : ι → Bool, ∏ i, f i (s i)) =
      ∏ i, (f i false + f i true) := by
  calc
    _ = ∏ i, ∑ b : Bool, f i b := by
      rw [Fintype.prod_sum]
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      have hB : (Finset.univ : Finset Bool) = {false, true} := by
        ext b
        cases b <;> simp
      rw [hB]
      simp

private theorem coin_log_prod {ι : Type} [Fintype ι]
    (a : ι → ℝ) :
    (∏ i, a i) * log (∏ i, a i) =
      ∑ i, (∏ j, a j) * log (a i) := by
  rw [← Finset.mul_sum]
  by_cases hz : (∏ i, a i) = 0
  · simp [hz]
  · have hlog : log (∏ i, a i) = ∑ i, log (a i) := by
      apply Real.log_prod
      exact Finset.prod_ne_zero_iff.mp hz
    rw [hlog]

private theorem coin_marginal {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : ι → Bool → ℝ) (hf : ∀ i, f i false + f i true = 1)
    (i : ι) (g : Bool → ℝ) :
    (∑ s : ι → Bool, (∏ j, f j (s j)) * g (s i)) =
      f i false * g false + f i true * g true := by
  let a : ι → Bool → ℝ := fun j b =>
    f j b * (if j = i then g b else 1)
  calc
    _ = ∑ s : ι → Bool, ∏ j, a j (s j) := by
      apply Finset.sum_congr rfl
      intro s _
      dsimp only [a]
      rw [Finset.prod_mul_distrib]
      simp [Finset.prod_ite_eq']
    _ = ∏ j, (a j false + a j true) := coin_sum_prod a
    _ = _ := by
      rw [Finset.prod_eq_single i]
      · simp [a]
      · intro j _ hji
        simp [a, hji, hf]
      · simp

theorem coin_entropy {ι : Type} [Fintype ι] [DecidableEq ι] (p : ι → ℝ)
    (hp : ∀ i, p i ∈ Icc (0:ℝ) 1) :
    let K := fun s : ι → Bool => ∏ i, if s i then p i else 1 - p i
    (∑ s, K s) = 1 ∧
    (∑ s, -(K s * log (K s))) = ∑ i, (-(p i * log (p i)) - (1-p i)*log (1-p i)) := by
  let f : ι → Bool → ℝ := fun i b => if b then p i else 1 - p i
  let K : (ι → Bool) → ℝ := fun s => ∏ i, f i (s i)
  have hf : ∀ i, f i false + f i true = 1 := by
    intro i
    simp [f]
  constructor
  · calc
      (∑ s, K s) = ∏ i, (f i false + f i true) := coin_sum_prod f
      _ = 1 := by simp [hf]
  · calc
      (∑ s, -(K s * log (K s))) = -(∑ s, K s * log (K s)) := by
        rw [Finset.sum_neg_distrib]
      _ = -(∑ s : ι → Bool, ∑ i, K s * log (f i (s i))) := by
        congr 1
        apply Finset.sum_congr rfl
        intro s _
        exact coin_log_prod (fun i => f i (s i))
      _ = ∑ i, (-(p i * log (p i)) - (1-p i)*log (1-p i)) := by
        rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i _
        have hi : (∑ s : ι → Bool, K s * log (f i (s i))) =
            f i false * log (f i false) + f i true * log (f i true) :=
          coin_marginal f hf i (fun b => log (f i b))
        rw [hi]
        change -((1 - p i) * log (1 - p i) + p i * log (p i)) = _
        ring

end Landau
