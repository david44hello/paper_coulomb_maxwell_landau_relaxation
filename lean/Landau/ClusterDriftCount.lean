-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterDefs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Cluster

variable {n m : ℕ} {R δ a α k ε Z : ℝ} {A : Finset (Idx n)} {u : Field n}

theorem lower_tiers {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V)
    (Q : Idx n → Idx n → ℝ) (A : Finset (Idx n)) (ha : 2 ≤ A.card)
    (h0 : ∀ i, Q i i = 0) (h1 : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → U ≤ Q i j)
    (h2 : ∀ i ∈ A, ∀ j ∉ A, -V ≤ Q i j)
    (h3 : ∀ i ∉ A, ∀ j ∈ A, -V ≤ Q i j)
    (h4 : ∀ i ∉ A, ∀ j ∉ A, 0 ≤ Q i j) :
    (A.card : ℝ)^2/2 * U - 2*A.card*Count n*V ≤ ∑ i, ∑ j, Q i j := by
  have sum_bound (s : Finset (Idx n)) (f : Idx n → ℝ) (b : ℝ)
      (hf : ∀ i ∈ s, b ≤ f i) :
      (s.card : ℝ) * b ≤ ∑ i ∈ s, f i := by
    calc
      (s.card : ℝ) * b = ∑ _i ∈ s, b := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ s, f i := Finset.sum_le_sum hf
  have hcard : (2 : ℝ) ≤ (A.card : ℝ) := by
    exact_mod_cast ha
  have hcompl : ((Aᶜ).card : ℝ) ≤ Count n := by
    have hc : (Aᶜ).card ≤ n + 2 := by
      simpa [Idx] using (Finset.card_le_univ (Aᶜ))
    unfold Count
    exact_mod_cast hc
  have hsame (i : Idx n) (hi : i ∈ A) :
      (A.card : ℝ) / 2 * U ≤ ∑ j ∈ A, Q i j := by
    have hhalf : (A.card : ℝ) / 2 ≤ ((A.erase i).card : ℝ) := by
      rw [Finset.card_erase_of_mem hi,
        Nat.cast_sub (show 1 ≤ A.card by omega), Nat.cast_one]
      linarith only [hcard]
    calc
      (A.card : ℝ) / 2 * U ≤ ((A.erase i).card : ℝ) * U :=
        mul_le_mul_of_nonneg_right hhalf hU
      _ ≤ ∑ j ∈ A.erase i, Q i j := by
        apply sum_bound
        intro j hj
        obtain ⟨hne, hjA⟩ := Finset.mem_erase.mp hj
        exact h1 i hi j hjA (Ne.symm hne)
      _ = ∑ j ∈ A, Q i j := by
        simpa only [h0 i, add_zero] using
          (Finset.sum_erase_add A (Q i) hi)
  have hin (i : Idx n) (hi : i ∈ A) :
      (A.card : ℝ) / 2 * U + ((Aᶜ).card : ℝ) * (-V) ≤ ∑ j, Q i j := by
    rw [← Finset.sum_add_sum_compl A (Q i)]
    refine add_le_add (hsame i hi) ?_
    apply sum_bound
    intro j hj
    exact h2 i hi j (Finset.mem_compl.mp hj)
  have hout (i : Idx n) (hi : i ∈ Aᶜ) :
      (A.card : ℝ) * (-V) ≤ ∑ j, Q i j := by
    have hi' : i ∉ A := Finset.mem_compl.mp hi
    rw [← Finset.sum_add_sum_compl A (Q i)]
    have hcross := sum_bound A (Q i) (-V) (h3 i hi')
    have hrest : 0 ≤ ∑ j ∈ Aᶜ, Q i j := by
      apply Finset.sum_nonneg
      intro j hj
      exact h4 i hi' j (Finset.mem_compl.mp hj)
    simpa only [add_zero] using add_le_add hcross hrest
  have hcost :
      2 * (A.card : ℝ) * ((Aᶜ).card : ℝ) * V ≤
        2 * (A.card : ℝ) * Count n * V :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcompl (by positivity)) hV
  rw [← Finset.sum_add_sum_compl A (fun i => ∑ j, Q i j)]
  calc
    (A.card : ℝ)^2/2 * U - 2*A.card*Count n*V
        ≤ (A.card : ℝ)^2/2 * U - 2*A.card*((Aᶜ).card : ℝ)*V :=
      sub_le_sub (le_refl _) hcost
    _ = (A.card : ℝ) *
          ((A.card : ℝ) / 2 * U + ((Aᶜ).card : ℝ) * (-V)) +
          ((Aᶜ).card : ℝ) * ((A.card : ℝ) * (-V)) := by
      ring
    _ ≤ (∑ i ∈ A, ∑ j, Q i j) + ∑ i ∈ Aᶜ, ∑ j, Q i j :=
      add_le_add
        (sum_bound A (fun i => ∑ j, Q i j) _ hin)
        (sum_bound Aᶜ (fun i => ∑ j, Q i j) _ hout)

end Cluster

end Landau
