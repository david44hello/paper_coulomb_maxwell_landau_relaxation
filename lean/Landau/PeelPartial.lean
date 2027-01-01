-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.PeelTerms
public import Landau.MarkCoins
public import Landau.MarkDecompose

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

private theorem indexed_coin_total {ι : Type} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (hp : ∀ j, p j ∈ Icc (0 : ℝ) 1) :
    (∑ A : Finset ι, ∏ j, if j ∈ A then 1 - p j else p j) = 1 := by
  let e : Finset ι ≃ (ι → Bool) :=
    { toFun := fun A j => if j ∈ A then false else true
      invFun := fun s => Finset.univ.filter (fun j => s j = false)
      left_inv := by
        intro A
        ext j
        by_cases hj : j ∈ A <;> simp [hj]
      right_inv := by
        intro s
        funext j
        cases hj : s j <;> simp [hj] }
  calc
    (∑ A : Finset ι, ∏ j, if j ∈ A then 1 - p j else p j) =
        ∑ s : ι → Bool, ∏ j, if s j then p j else 1 - p j := by
      refine Fintype.sum_equiv e _ _ ?_
      intro A
      refine Finset.prod_congr rfl ?_
      intro j _
      by_cases hj : j ∈ A <;> simp [e, hj]
    _ = 1 := (coin_entropy p hp).1

theorem partial_total (hc : MarkCut L ψ) (i : Idx n) (x : Gas n) :
    (∑ A : Finset (Idx n), if i ∈ A then 0 else partialWeight ψ A i x) = 1 := by
  let p : Idx n → ℝ := fun j => if j = i then 1 else ψ (‖x j‖^2)^2
  have hp : ∀ j, p j ∈ Icc (0 : ℝ) 1 := by
    intro j
    by_cases hji : j = i
    · simp [p, hji]
    · have hb := hc.between (‖x j‖^2)
      simp only [p, if_neg hji, Set.mem_Icc]
      refine ⟨sq_nonneg _, ?_⟩
      simpa only [pow_two, one_mul] using
        mul_le_mul hb.2 hb.2 hb.1 (zero_le_one : (0 : ℝ) ≤ 1)
  refine Eq.trans ?_ (indexed_coin_total p hp)
  refine Finset.sum_congr rfl ?_
  intro A _
  let w : Idx n → ℝ := fun j => if j ∈ A then 1 - p j else p j
  change (if i ∈ A then 0 else partialWeight ψ A i x) = ∏ j, w j
  by_cases hi : i ∈ A
  · rw [if_pos hi]
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [w, hi, p])
  · rw [if_neg hi]
    have hf : (∏ j ∈ A, w j) = fastWeight ψ A x := by
      unfold fastWeight
      refine Finset.prod_congr rfl ?_
      intro j hj
      have hji : j ≠ i := by
        intro h
        exact hi (h ▸ hj)
      simp [w, hj, p, hji]
    have hs : (∏ j ∈ Aᶜ, w j) =
        (∏ j ∈ Aᶜ.erase i, ψ (‖x j‖^2)) ^ 2 := by
      have hi' : i ∈ Aᶜ := Finset.mem_compl.mpr hi
      have wi : w i = 1 := by simp [w, hi, p]
      rw [← Finset.prod_erase_mul Aᶜ w hi', wi, mul_one, pow_two,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl ?_
      intro j hj
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      have hjA : j ∉ A := Finset.mem_compl.mp (Finset.mem_erase.mp hj).2
      simp [w, hjA, p, hji, pow_two]
    unfold partialWeight
    rw [← hf, ← hs]
    exact Finset.prod_mul_prod_compl A w

end Peel

end Landau
